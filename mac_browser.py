"""Tunneled loopback CDP proxy for routing remote Hermes browsing through an awake paired Mac.

Architecture:
- The paired Mac runs Chromium locally bound ONLY to 127.0.0.1:<ephemeral> (never exposed on
  LAN/WAN). Dedicated mode isolates each Hermes bot profile in its own user-data-dir and
  Chromium instance; opt-in real-profile mode shares the Mac's consented browser snapshot across
  profiles behind a shared endpoint fence.
- Hermie Mac connects to `plugin.hermie-device.mac_browser` over the existing authenticated
  GatewayClient WebSocket (long-polling `pull` for downlink events and `push`ing uplink CDP
  frames).
- On the Hermes server, a pure-stdlib asyncio RFC 6455 loopback server listens ONLY on
  127.0.0.1:0. Every `(host_id, instance_id, profile_slot)` gets a unique 128-bit random path
  token (`/devtools/browser/hermie-mac-<32hex>`). Retiring a host, browser instance, or mode
  immediately invalidates that token so stale supervisors or checkouts can never land on a
  different Mac or browser instance.
- A background TTL watchdog purges silent Macs automatically, closes active tunnel sockets,
  unbinds `live_cdp_override`, stops stale harness daemons and orphaned CDP supervisors, and
  lets Hermes fall back cleanly to the server's Bot Browser (`latest-desktop`).
"""
from __future__ import annotations

import asyncio
import base64
from collections import deque
import contextlib
from dataclasses import dataclass, field
import hashlib
import hmac
import json
import os
from pathlib import Path
import re
import secrets
import struct
import sys
import tempfile
import threading
import time
import types
import unicodedata
from typing import Any, Callable, Optional
from urllib.parse import urlsplit
from uuid import uuid4

TUNNEL_PATH_PREFIX = "/devtools/browser/hermie-mac-"
_WS_GUID = "258EAFA5-E914-47DA-95CA-C5AB0DC85B11"

_UUID_RE = re.compile(r"[0-9a-fA-F]{8}-(?:[0-9a-fA-F]{4}-){3}[0-9a-fA-F]{12}\Z")
_TARGET_ID_RE = re.compile(r"[A-Za-z0-9._:-]{1,128}\Z")
_PROFILE_KEY_RE = re.compile(r"[a-z0-9_-]{1,64}\Z")
_SLOT_INSTANCE_RE = re.compile(r"[A-Za-z0-9._:-]{1,64}\Z")
_VALID_MODES = frozenset({"dedicated", "real_profile"})
_WALLET_OFFLINE_ACTIONS = frozenset({"list", "settle"})

MAC_BROWSER_TTL = 18.0
UNHEALTHY_BACKOFF_S = 30.0
MAX_MAC_BROWSER_HOSTS = 16
MAX_PULL_WAIT_MS = 10_000
DEFAULT_PULL_WAIT_MS = 8_000
MAX_DOWNLINK_QUEUE = 256
MAX_DOWNLINK_BYTES = 16 * 1024 * 1024
MAX_CONNS_PER_HOST = 32
MAX_WRITER_QUEUE = 128
CHUNK_SIZE_BYTES = 512 * 1024
MAX_EVENT_BYTES = 768 * 1024
MAX_MESSAGE_BYTES = 32 * 1024 * 1024
MAX_PUSH_EVENTS = 64
ENSURE_BROWSER_TIMEOUT = 20.0
OPEN_WS_TIMEOUT = 10.0
_HEADER_MAX_BYTES = 16_384
_CONFIG_FILENAME = "hermie-mac-browser.json"

# Process-wide shared coordination state across separately loaded per-profile plugin modules
# (stored in sys.modules so profiles registered before `_default_authority()` exists still share it).
_SHARED_STATE_KEY = "_hermie_device_shared_state"


def _shared_state():
    state = sys.modules.get(_SHARED_STATE_KEY)
    if state is None:
        state = types.ModuleType(_SHARED_STATE_KEY)
        state.route_lock = threading.Lock()
        state.active_urls = set()  # set[str]
        state.url_to_process = {}  # dict[str, tuple[str, str, str]] -> (host_id, slot, slot_instance_id)
        state.process_to_url = {}  # dict[tuple[str, str, str], str]
        state.known_processes_by_host = {}  # dict[str, set[tuple[str, str]]] -> host_id -> {(slot, slot_inst)}
        state.confirmed_dead_processes = set()  # set[tuple[str, str, str]]
        state.admission_lock = threading.RLock()
        state.views_lock = threading.Lock()
        state.active_views = []
        state.fences_lock = threading.Lock()
        state.wallet_fences = []
        state = sys.modules.setdefault(_SHARED_STATE_KEY, state)
    return state


def _route_process_key(route: "_TunnelRoute") -> Optional[tuple[str, str, str]]:
    if not route.host_id or not route.profile_key or not route.slot_instance_id:
        return None
    return (route.host_id, route.profile_key, route.slot_instance_id)


def _record_issued_route(route: "_TunnelRoute") -> None:
    """Record token/URL ownership before publication (without touching `process_to_url` until committed,
    so retiring a losing redundant route never erases a winning live route's process lookup)."""
    st = _shared_state()
    proc_key = _route_process_key(route)
    with st.route_lock:
        st.active_urls.add(route.url)
        if proc_key is not None:
            if len(st.url_to_process) >= 1024:
                for old_url in list(st.url_to_process):
                    if old_url not in st.active_urls:
                        st.url_to_process.pop(old_url, None)
                        if len(st.url_to_process) < 512:
                            break
            st.url_to_process[route.url] = proc_key
            st.known_processes_by_host.setdefault(route.host_id, set()).add((route.profile_key, route.slot_instance_id))


def _commit_active_route(route: "_TunnelRoute") -> None:
    """Publish `route.url` as the active live URL for its Chromium process once committed to `_active_routes`."""
    st = _shared_state()
    proc_key = _route_process_key(route)
    if proc_key is None:
        return
    with st.route_lock:
        if route.url in st.active_urls:
            st.process_to_url[proc_key] = route.url
            st.known_processes_by_host.setdefault(route.host_id, set()).add((route.profile_key, route.slot_instance_id))
            st.confirmed_dead_processes.discard(proc_key)


def _record_retired_routes(routes: list["_TunnelRoute"], *, process_confirmed_dead: bool = False) -> None:
    if not routes:
        return
    st = _shared_state()
    with st.route_lock:
        for r in routes:
            st.active_urls.discard(r.url)
            proc_key = _route_process_key(r)
            if proc_key is not None:
                if st.process_to_url.get(proc_key) == r.url:
                    st.process_to_url.pop(proc_key, None)
                if process_confirmed_dead:
                    if len(st.confirmed_dead_processes) >= 1024:
                        st.confirmed_dead_processes.clear()
                    st.confirmed_dead_processes.add(proc_key)
                    known = st.known_processes_by_host.get(r.host_id)
                    if known is not None:
                        known.discard((r.profile_key, r.slot_instance_id))


def _mark_process_confirmed_dead(host_id: str, slot: str, slot_instance_id: str) -> None:
    if not host_id or not slot or not slot_instance_id:
        return
    st = _shared_state()
    proc_key = (host_id, slot, slot_instance_id)
    with st.route_lock:
        if len(st.confirmed_dead_processes) >= 1024:
            st.confirmed_dead_processes.clear()
        st.confirmed_dead_processes.add(proc_key)
        st.process_to_url.pop(proc_key, None)
        known = st.known_processes_by_host.get(host_id)
        if known is not None:
            known.discard((slot, slot_instance_id))


def _mark_host_all_processes_dead(host_id: str) -> None:
    """Mark every known Chromium process for `host_id` confirmed dead (works even after a prior
    `offline(browser_stopped=False)` already removed `self.hosts[host_id]`)."""
    if not host_id:
        return
    st = _shared_state()
    with st.route_lock:
        known = st.known_processes_by_host.pop(host_id, set())
        for slot, slot_inst in known:
            proc_key = (host_id, slot, slot_inst)
            if len(st.confirmed_dead_processes) >= 1024:
                st.confirmed_dead_processes.clear()
            st.confirmed_dead_processes.add(proc_key)
            st.process_to_url.pop(proc_key, None)


def _reconcile_host_live_slots(host_id: str, live_slots: dict[str, str]) -> None:
    """Reconcile previously known Chromium processes for `host_id` against a fresh `pull` `slots` map:
    any known process missing from `live_slots` is positively confirmed exited/replaced."""
    if not host_id:
        return
    live_pairs = {(k, v) for k, v in live_slots.items() if k and v}
    st = _shared_state()
    with st.route_lock:
        prev = st.known_processes_by_host.get(host_id, set())
        for slot, slot_inst in prev - live_pairs:
            proc_key = (host_id, slot, slot_inst)
            if len(st.confirmed_dead_processes) >= 1024:
                st.confirmed_dead_processes.clear()
            st.confirmed_dead_processes.add(proc_key)
            st.process_to_url.pop(proc_key, None)
        if live_pairs:
            st.known_processes_by_host[host_id] = set(live_pairs)
            for slot, slot_inst in live_pairs:
                st.confirmed_dead_processes.discard((host_id, slot, slot_inst))
        else:
            st.known_processes_by_host.pop(host_id, None)


def same_browser_process(ep1: str, ep2: str) -> bool:
    """True when `ep1` and `ep2` refer to the same browser endpoint OR to two Hermie Mac tunnel
    URLs backed by the exact same `(host_id, slot, slot_instance_id)` Chromium process."""
    if not ep1 or not ep2:
        return False
    if ep1 == ep2:
        return True
    if not (is_tunnel_cdp_url(ep1) and is_tunnel_cdp_url(ep2)):
        return False
    st = _shared_state()
    with st.route_lock:
        p1 = st.url_to_process.get(ep1)
        p2 = st.url_to_process.get(ep2)
    return p1 is not None and p1 == p2


def current_url_for_tunnel_process(url: str) -> str:
    """Return the currently active tunnel URL for the Chromium process that previously served `url`,
    or `""` if that process is currently offline or dead."""
    if not is_tunnel_cdp_url(url):
        return ""
    st = _shared_state()
    with st.route_lock:
        proc_key = st.url_to_process.get(url)
        if proc_key is None:
            return ""
        live_url = st.process_to_url.get(proc_key, "")
        return live_url if live_url in st.active_urls else ""


def is_confirmed_dead_tunnel_url(url: str) -> bool:
    """True ONLY when `url` is a Hermie Mac tunnel URL whose backing Chromium process has been
    positively confirmed exited/stopped (NEVER on a mere transient network drop or TTL expiry)."""
    if not is_tunnel_cdp_url(url):
        return False
    st = _shared_state()
    with st.route_lock:
        proc_key = st.url_to_process.get(url)
        if proc_key is None:
            return False
        return proc_key in st.confirmed_dead_processes


# Per-profile-home lock serializing `prepare_for_tool` against concurrent tool calls and unbinds.
_HOME_LOCKS_GUARD = threading.Lock()
_HOME_LOCKS: dict[str, threading.Lock] = {}


def _home_lock(home_key: str) -> threading.Lock:
    with _HOME_LOCKS_GUARD:
        lock = _HOME_LOCKS.get(home_key)
        if lock is None:
            lock = threading.Lock()
            _HOME_LOCKS[home_key] = lock
        return lock


def _valid_uuid(value: Any) -> bool:
    return isinstance(value, str) and _UUID_RE.fullmatch(value) is not None


def _valid_label(value: Any, *, max_bytes: int = 120, allow_empty: bool = False) -> bool:
    if not isinstance(value, str):
        return False
    stripped = value.strip()
    if not stripped:
        return allow_empty
    if len(stripped.encode("utf-8")) > max_bytes:
        return False
    return not any(unicodedata.category(c) in {"Cc", "Cf", "Cs", "Zl", "Zp"} for c in stripped)


def opaque_profile_key(home_key: str) -> str:
    """Stable opaque 16-hex identifier for a Hermes profile home (never exposes host paths to Mac)."""
    return hashlib.sha256(f"hermie-browser-profile:{home_key}".encode("utf-8")).hexdigest()[:16]


def is_tunnel_cdp_url(url: str) -> bool:
    """True when `url` is a loopback Hermie Mac browser tunnel WebSocket URL."""
    if not isinstance(url, str) or not url:
        return False
    try:
        parts = urlsplit(url)
    except ValueError:
        return False
    return (
        parts.scheme in ("ws", "wss")
        and parts.hostname in ("127.0.0.1", "localhost", "::1")
        and parts.port is not None
        and parts.username is None
        and parts.path.startswith(TUNNEL_PATH_PREFIX)
        and len(parts.path) == len(TUNNEL_PATH_PREFIX) + 32
    )


def is_active_tunnel_url(url: str) -> bool:
    """True only while `url` is currently served by an active, non-retired Mac browser route."""
    if not is_tunnel_cdp_url(url):
        return False
    try:
        from . import _find_mac_browser_hub
        hub = _find_mac_browser_hub()
        if hub is not None and hub.has_active_route(url):
            return True
    except Exception:
        pass
    st = _shared_state()
    with st.route_lock:
        return url in st.active_urls


def is_retired_tunnel_url(url: str) -> bool:
    """True when `url` is a Hermie Mac tunnel URL whose route has been retired/disconnected."""
    return is_tunnel_cdp_url(url) and not is_active_tunnel_url(url)


def _is_loopback_host_header(host: str) -> bool:
    raw = (host or "").strip().lower()
    if not raw:
        return False
    try:
        parts = urlsplit(f"http://{raw}")
    except ValueError:
        return False
    return parts.hostname in ("127.0.0.1", "localhost", "::1") and parts.username is None


def _split_chunks(text: str, max_bytes: int = CHUNK_SIZE_BYTES) -> list[str]:
    """Split a UTF-8 string into valid UTF-8 chunks <= `max_bytes` bytes each."""
    encoded = text.encode("utf-8")
    if len(encoded) <= max_bytes:
        return [text]
    chunks: list[str] = []
    pos = 0
    total = len(encoded)
    while pos < total:
        end = min(total, pos + max_bytes)
        while end > pos and end < total and (encoded[end] & 0xC0) == 0x80:
            end -= 1
        if end == pos:
            end = min(total, pos + max_bytes)
        chunks.append(encoded[pos:end].decode("utf-8"))
        pos = end
    return chunks


def _estimate_event_bytes(event: dict[str, Any]) -> int:
    total = 64
    for v in event.values():
        if isinstance(v, str):
            total += len(v.encode("utf-8", "ignore"))
    return total


# ---------------------------------------------------------------------------
# Pure-stdlib RFC 6455 framing helpers (loopback only, zero external deps)
# ---------------------------------------------------------------------------

def _unmask_fast(payload: bytes, mask_key: bytes) -> bytes:
    """Fast RFC 6455 masking using big-integer XOR (orders of magnitude faster than per-byte loops)."""
    n = len(payload)
    if not n:
        return b""
    repeated = (mask_key * ((n + 3) // 4))[:n]
    return (int.from_bytes(payload, "big") ^ int.from_bytes(repeated, "big")).to_bytes(n, "big")


def _ws_encode_frame(opcode: int, payload: bytes) -> bytes:
    """Encode an unmasked server-to-client RFC 6455 WebSocket frame."""
    header = bytearray([0x80 | (opcode & 0x0F)])
    length = len(payload)
    if length < 126:
        header.append(length)
    elif length < 65536:
        header.append(126)
        header.extend(struct.pack("!H", length))
    else:
        header.append(127)
        header.extend(struct.pack("!Q", length))
    return bytes(header) + payload


async def _ws_read_frame(reader: asyncio.StreamReader, *, max_bytes: int = MAX_MESSAGE_BYTES) -> tuple[bool, int, bytes]:
    """Read one RFC 6455 frame from `reader`; returns `(fin, opcode, payload)`."""
    first_two = await reader.readexactly(2)
    b1, b2 = first_two[0], first_two[1]
    fin = bool(b1 & 0x80)
    opcode = b1 & 0x0F
    masked = bool(b2 & 0x80)
    length = b2 & 0x7F
    if length == 126:
        length = struct.unpack("!H", await reader.readexactly(2))[0]
    elif length == 127:
        length = struct.unpack("!Q", await reader.readexactly(8))[0]
    if length > max_bytes:
        raise ValueError("WebSocket frame exceeds limit")
    mask_key = await reader.readexactly(4) if masked else b""
    payload = await reader.readexactly(length) if length else b""
    if masked and payload:
        payload = _unmask_fast(payload, mask_key)
    return fin, opcode, payload


async def _ws_read_message(
    reader: asyncio.StreamReader,
    send_frame: Callable[[bytes], bool],
    *,
    max_bytes: int = MAX_MESSAGE_BYTES,
) -> Optional[str]:
    """Read a complete WebSocket text message, transparently answering pings; returns None on close."""
    fragments: list[bytes] = []
    total = 0
    msg_opcode: Optional[int] = None
    while True:
        try:
            fin, opcode, payload = await _ws_read_frame(reader, max_bytes=max_bytes)
        except (asyncio.IncompleteReadError, ConnectionError, OSError):
            return None
        if opcode == 0x8:  # Close
            send_frame(_ws_encode_frame(0x8, b"\x03\xe8"))
            return None
        if opcode == 0x9:  # Ping
            send_frame(_ws_encode_frame(0xA, payload[:125]))
            continue
        if opcode == 0xA:  # Pong
            continue
        if opcode in (0x1, 0x2):
            if msg_opcode is not None:
                raise ValueError("Unexpected new data frame during fragmentation")
            msg_opcode = opcode
        elif opcode == 0x0:
            if msg_opcode is None:
                raise ValueError("Unexpected continuation frame")
        else:
            raise ValueError(f"Unsupported opcode {opcode}")
        total += len(payload)
        if total > max_bytes:
            raise ValueError("WebSocket message exceeds limit")
        fragments.append(payload)
        if fin:
            raw = b"".join(fragments)
            return raw.decode("utf-8")


async def _read_http_request(reader: asyncio.StreamReader) -> tuple[str, str, dict[str, str]]:
    """Read HTTP/1.1 request line + headers up to `_HEADER_MAX_BYTES`."""
    raw = await asyncio.wait_for(reader.readuntil(b"\r\n\r\n"), timeout=5.0)
    if len(raw) > _HEADER_MAX_BYTES:
        raise ValueError("Headers too large")
    lines = raw.decode("latin-1").split("\r\n")
    request_line = lines[0].split(" ")
    if len(request_line) != 3:
        raise ValueError("Malformed request line")
    method, target, _version = request_line
    headers: dict[str, str] = {}
    for line in lines[1:]:
        if not line or ":" not in line:
            continue
        k, v = line.split(":", 1)
        headers[k.strip().lower()] = v.strip()
    return method, target, headers


def _http_error(status: int, reason: str) -> bytes:
    return (
        f"HTTP/1.1 {status} {reason}\r\n"
        "Content-Length: 0\r\n"
        "Connection: close\r\n\r\n"
    ).encode("ascii")


# ---------------------------------------------------------------------------
# Virtual WS tunnel state, per-instance routes, & Mac browser hub
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class _TunnelRoute:
    token: str
    host_id: str
    instance_id: int
    profile_key: str
    mode: str
    url: str
    slot_instance_id: str = ""


@dataclass
class _VirtualConn:
    conn_id: str
    route_token: str
    host_id: str
    opened_event: asyncio.Event
    send_queue: asyncio.Queue
    opened_ok: bool = False
    open_error: str = ""
    handshake_done: bool = False
    closed: bool = False
    writer: Optional[asyncio.StreamWriter] = None
    writer_task: Optional[asyncio.Task] = None
    pre_handshake_frames: list[bytes] = field(default_factory=list)
    chunk_buf: list[str] = field(default_factory=list)
    chunk_bytes: int = 0


@dataclass
class _PendingEnsure:
    req_id: str
    host_id: str
    profile_key: str
    done: threading.Event
    ok: bool = False
    error: str = ""
    browser_name: str = ""
    mode: str = "dedicated"
    slot_instance_id: str = ""


@dataclass
class _MacBrowserHost:
    host_id: str
    name: str
    mode: str
    browser_name: str
    running: bool
    available: bool
    last_seen: float
    wake: threading.Condition
    instance_id: int = 1
    last_error: str = ""
    unhealthy_until: float = 0.0
    ready_profiles: set[str] = field(default_factory=set)
    slot_instances: dict[str, str] = field(default_factory=dict)
    tracks_slots: bool = False
    downlink: deque = field(default_factory=deque)
    downlink_bytes: int = 0


class _LoopbackTunnelServer:
    """Dedicated daemon-thread asyncio server on 127.0.0.1:0 accepting local CDP WebSockets."""

    def __init__(self, hub: "MacBrowserHub"):
        self._hub = hub
        self._lock = threading.Lock()
        self._boot_event: Optional[threading.Event] = None
        self._boot_error: Optional[BaseException] = None
        self._loop: Optional[asyncio.AbstractEventLoop] = None
        self._thread: Optional[threading.Thread] = None
        self._server: Optional[asyncio.AbstractServer] = None
        self._port: int = 0
        self._routes: dict[str, _TunnelRoute] = {}  # token -> _TunnelRoute
        self._conns: dict[str, _VirtualConn] = {}
        self._closed = False

    def start(self) -> int:
        """Start the loopback server once (concurrent callers wait on the same startup event)."""
        with self._lock:
            if self._closed:
                raise RuntimeError("Tunnel closed")
            if self._port > 0 and self._loop is not None:
                return self._port
            if self._boot_event is None:
                boot_event = threading.Event()
                self._boot_event = boot_event
                self._boot_error = None
                loop = asyncio.new_event_loop()

                async def _boot():
                    srv = await asyncio.start_server(self._handle_client, host="127.0.0.1", port=0)
                    sock = srv.sockets[0]
                    with self._lock:
                        self._server = srv
                        self._port = int(sock.getsockname()[1])
                        self._loop = loop

                def _run():
                    asyncio.set_event_loop(loop)
                    try:
                        loop.run_until_complete(_boot())
                    except BaseException as exc:
                        with self._lock:
                            self._boot_error = exc
                            self._boot_event = None
                            self._loop = None
                            self._thread = None
                            self._port = 0
                        boot_event.set()
                        loop.close()
                        return
                    boot_event.set()
                    try:
                        loop.run_forever()
                    finally:
                        with contextlib.suppress(Exception):
                            if self._server is not None:
                                self._server.close()
                                loop.run_until_complete(self._server.wait_closed())
                        pending = [t for t in asyncio.all_tasks(loop) if not t.done()]
                        for task in pending:
                            task.cancel()
                        if pending:
                            with contextlib.suppress(Exception):
                                loop.run_until_complete(asyncio.gather(*pending, return_exceptions=True))
                        loop.close()

                self._thread = threading.Thread(target=_run, name="hermie-mac-browser-tunnel", daemon=True)
                self._thread.start()
            else:
                boot_event = self._boot_event

        if not boot_event.wait(5.0):
            raise RuntimeError("Timed out starting loopback CDP tunnel")
        with self._lock:
            if self._boot_error is not None:
                raise RuntimeError(f"Could not bind loopback CDP tunnel: {self._boot_error}") from self._boot_error
            if self._port <= 0 or self._closed:
                raise RuntimeError("Loopback CDP tunnel unavailable")
            return self._port

    def issue_route(
        self,
        *,
        host_id: str,
        instance_id: int,
        profile_key: str,
        mode: str,
        slot_instance_id: str = "",
    ) -> _TunnelRoute:
        port = self.start()
        token = secrets.token_hex(16)
        url = f"ws://127.0.0.1:{port}{TUNNEL_PATH_PREFIX}{token}"
        route = _TunnelRoute(
            token=token,
            host_id=host_id,
            instance_id=instance_id,
            profile_key=profile_key,
            mode=mode,
            url=url,
            slot_instance_id=slot_instance_id,
        )
        with self._lock:
            if self._closed:
                raise RuntimeError("Tunnel closed")
            self._routes[token] = route
        _record_issued_route(route)
        return route

    def retire_routes(
        self,
        *,
        host_id: Optional[str] = None,
        token: Optional[str] = None,
        process_confirmed_dead: bool = False,
    ) -> list[str]:
        """Retire matching route tokens, close their live sockets, and return the retired URLs."""
        retired_tokens: list[str] = []
        retired_routes: list[_TunnelRoute] = []
        with self._lock:
            for tok, route in list(self._routes.items()):
                if token is not None and tok != token:
                    continue
                if host_id is not None and route.host_id != host_id:
                    continue
                self._routes.pop(tok, None)
                retired_tokens.append(tok)
                retired_routes.append(route)
            loop = self._loop
        if retired_routes:
            _record_retired_routes(retired_routes, process_confirmed_dead=process_confirmed_dead)
        if retired_tokens and loop is not None and not loop.is_closed():
            with contextlib.suppress(Exception):
                asyncio.run_coroutine_threadsafe(
                    self._close_conns_for_tokens_async(set(retired_tokens)), loop
                )
        return [r.url for r in retired_routes]

    def close(self) -> None:
        with self._lock:
            if self._closed:
                return
            self._closed = True
            routes = list(self._routes.values())
            self._routes.clear()
            loop, thread = self._loop, self._thread
            self._loop = None
            self._thread = None
            self._boot_event = None
            self._port = 0
        if routes:
            _record_retired_routes(routes, process_confirmed_dead=False)
        if loop is None:
            return
        with contextlib.suppress(Exception):
            asyncio.run_coroutine_threadsafe(self._close_all_conns_async(), loop).result(3.0)
        with contextlib.suppress(Exception):
            loop.call_soon_threadsafe(loop.stop)
        if thread is not None and thread is not threading.current_thread():
            thread.join(3.0)

    def deliver_uplink(self, host_id: str, event: dict[str, Any]) -> None:
        with self._lock:
            loop = self._loop
        if loop is None or loop.is_closed():
            return
        with contextlib.suppress(Exception):
            loop.call_soon_threadsafe(self._dispatch_uplink_on_loop, host_id, event)

    async def _close_all_conns_async(self) -> None:
        for conn_id in list(self._conns):
            self._terminate_conn_on_loop(conn_id)

    async def _close_conns_for_tokens_async(self, tokens: set[str]) -> None:
        for conn_id, conn in list(self._conns.items()):
            if conn.route_token in tokens:
                self._terminate_conn_on_loop(conn_id)

    def _enqueue_frame_on_loop(self, conn: _VirtualConn, frame: bytes) -> bool:
        if conn.closed:
            return False
        if not conn.handshake_done:
            if len(conn.pre_handshake_frames) >= MAX_WRITER_QUEUE:
                self._terminate_conn_on_loop(conn.conn_id, error="pre-handshake overflow")
                return False
            conn.pre_handshake_frames.append(frame)
            return True
        try:
            conn.send_queue.put_nowait(frame)
            return True
        except asyncio.QueueFull:
            self._terminate_conn_on_loop(conn.conn_id, error="writer backpressure overflow")
            return False

    def _terminate_conn_on_loop(self, conn_id: str, *, error: str = "Mac browser disconnected") -> None:
        conn = self._conns.pop(conn_id, None)
        if conn is None:
            return
        conn.closed = True
        conn.pre_handshake_frames.clear()
        if not conn.opened_event.is_set():
            conn.opened_ok = False
            conn.open_error = error
            conn.opened_event.set()
        if conn.writer_task is not None:
            conn.writer_task.cancel()
            conn.writer_task = None
        writer = conn.writer
        conn.writer = None
        if writer is not None:
            if conn.handshake_done:
                with contextlib.suppress(Exception):
                    writer.write(_ws_encode_frame(0x8, b"\x03\xf3"))
            with contextlib.suppress(Exception):
                writer.close()

    def _dispatch_uplink_on_loop(self, host_id: str, event: dict[str, Any]) -> None:
        etype = event.get("type")
        conn_id = event.get("conn_id")
        if not isinstance(conn_id, str):
            return
        conn = self._conns.get(conn_id)
        if conn is None or conn.host_id != host_id or conn.closed:
            return
        if etype == "ws_opened":
            conn.opened_ok = event.get("ok") is True
            conn.open_error = str(event.get("error") or "")
            conn.opened_event.set()
            if not conn.opened_ok:
                self._terminate_conn_on_loop(conn_id, error=conn.open_error or "open failed")
            return
        if etype == "ws_closed":
            self._terminate_conn_on_loop(conn_id, error=str(event.get("reason") or "closed"))
            return
        if etype == "ws_msg":
            data = event.get("data")
            if isinstance(data, str):
                self._enqueue_frame_on_loop(conn, _ws_encode_frame(0x1, data.encode("utf-8")))
            return
        if etype == "ws_chunk":
            data = event.get("data")
            more = event.get("more")
            if not isinstance(data, str) or type(more) is not bool:
                self._terminate_conn_on_loop(conn_id, error="malformed chunk")
                return
            encoded_len = len(data.encode("utf-8"))
            if conn.chunk_bytes + encoded_len > MAX_MESSAGE_BYTES:
                self._terminate_conn_on_loop(conn_id, error="message too large")
                return
            conn.chunk_buf.append(data)
            conn.chunk_bytes += encoded_len
            if not more:
                full = "".join(conn.chunk_buf)
                conn.chunk_buf.clear()
                conn.chunk_bytes = 0
                self._enqueue_frame_on_loop(conn, _ws_encode_frame(0x1, full.encode("utf-8")))

    def _lookup_route(self, raw_target: str) -> Optional[tuple[_TunnelRoute, str, str]]:
        """Validate path and constant-time secret token; returns `(route, kind, target_id)` or None."""
        path = urlsplit(raw_target).path
        with self._lock:
            routes = list(self._routes.items())
        if path.startswith(TUNNEL_PATH_PREFIX):
            supplied = path[len(TUNNEL_PATH_PREFIX):]
            for tok, route in routes:
                if len(supplied) == len(tok) and hmac.compare_digest(supplied, tok):
                    return route, "browser", ""
            return None
        page_prefix = "/devtools/page/hermie-mac-"
        if path.startswith(page_prefix):
            rest = path[len(page_prefix):]
            if "/" not in rest:
                return None
            supplied, target_id = rest.split("/", 1)
            if not _TARGET_ID_RE.fullmatch(target_id):
                return None
            for tok, route in routes:
                if len(supplied) == len(tok) and hmac.compare_digest(supplied, tok):
                    return route, "page", target_id
        return None

    async def _writer_loop(self, conn: _VirtualConn, writer: asyncio.StreamWriter) -> None:
        try:
            while not conn.closed:
                frame = await conn.send_queue.get()
                if frame is None or conn.closed:
                    break
                writer.write(frame)
                await writer.drain()
        except Exception:
            self._terminate_conn_on_loop(conn.conn_id, error="writer error")

    async def _handle_client(self, reader: asyncio.StreamReader, writer: asyncio.StreamWriter) -> None:
        conn_id: Optional[str] = None
        host_id: Optional[str] = None
        try:
            method, target, headers = await _read_http_request(reader)
            if method != "GET" or not _is_loopback_host_header(headers.get("host", "")):
                writer.write(_http_error(403, "Forbidden"))
                await writer.drain()
                return
            matched = self._lookup_route(target)
            if matched is None:
                writer.write(_http_error(403, "Forbidden"))
                await writer.drain()
                return
            ws_key = headers.get("sec-websocket-key", "")
            if headers.get("upgrade", "").lower() != "websocket" or not ws_key:
                writer.write(_http_error(400, "Bad Request"))
                await writer.drain()
                return

            route, kind, target_id = matched
            host_id = route.host_id
            if not self._hub.is_route_live(
                route.host_id,
                route.instance_id,
                profile_key=route.profile_key,
                slot_instance_id=route.slot_instance_id,
            ):
                writer.write(_http_error(503, "Service Unavailable"))
                await writer.drain()
                return
            active_for_host = sum(1 for c in self._conns.values() if c.host_id == host_id)
            if active_for_host >= MAX_CONNS_PER_HOST:
                writer.write(_http_error(503, "Too Many Connections"))
                await writer.drain()
                return

            conn_id = str(uuid4()).upper()
            conn = _VirtualConn(
                conn_id=conn_id,
                route_token=route.token,
                host_id=host_id,
                opened_event=asyncio.Event(),
                send_queue=asyncio.Queue(maxsize=MAX_WRITER_QUEUE),
            )
            self._conns[conn_id] = conn

            open_ev: dict[str, Any] = {
                "type": "open_ws",
                "conn_id": conn_id,
                "kind": kind,
                "target_id": target_id,
                "profile_key": route.profile_key,
            }
            if route.slot_instance_id:
                open_ev["slot_instance_id"] = route.slot_instance_id
            if not self._hub.enqueue_downlink(host_id, open_ev):
                self._conns.pop(conn_id, None)
                writer.write(_http_error(503, "Service Unavailable"))
                await writer.drain()
                return

            try:
                await asyncio.wait_for(conn.opened_event.wait(), timeout=OPEN_WS_TIMEOUT)
            except asyncio.TimeoutError:
                self._conns.pop(conn_id, None)
                self._hub.enqueue_downlink(host_id, {"type": "close_ws", "conn_id": conn_id})
                writer.write(_http_error(504, "Gateway Timeout"))
                await writer.drain()
                return

            if not conn.opened_ok or conn.closed:
                self._conns.pop(conn_id, None)
                writer.write(_http_error(502, "Bad Gateway"))
                await writer.drain()
                return

            accept = base64.b64encode(hashlib.sha1((ws_key + _WS_GUID).encode("ascii")).digest()).decode("ascii")
            writer.write(
                (
                    "HTTP/1.1 101 Switching Protocols\r\n"
                    "Upgrade: websocket\r\n"
                    "Connection: Upgrade\r\n"
                    f"Sec-WebSocket-Accept: {accept}\r\n\r\n"
                ).encode("ascii")
            )
            await writer.drain()

            # Attach writer & drain any frames buffered right after `ws_opened` ONLY after 101 is flushed.
            if conn.closed:
                return
            conn.writer = writer
            conn.handshake_done = True
            for early in conn.pre_handshake_frames:
                try:
                    conn.send_queue.put_nowait(early)
                except asyncio.QueueFull:
                    self._terminate_conn_on_loop(conn_id, error="overflow")
                    return
            conn.pre_handshake_frames.clear()
            conn.writer_task = asyncio.ensure_future(self._writer_loop(conn, writer))

            while not conn.closed:
                message = await _ws_read_message(
                    reader,
                    lambda frame: self._enqueue_frame_on_loop(conn, frame),
                    max_bytes=MAX_MESSAGE_BYTES,
                )
                if message is None or conn.closed:
                    break
                chunks = _split_chunks(message, CHUNK_SIZE_BYTES)
                if len(chunks) == 1:
                    if not self._hub.enqueue_downlink(host_id, {
                        "type": "ws_send",
                        "conn_id": conn_id,
                        "data": chunks[0],
                    }):
                        break
                else:
                    ok = True
                    for idx, chunk in enumerate(chunks):
                        if not self._hub.enqueue_downlink(host_id, {
                            "type": "ws_chunk",
                            "conn_id": conn_id,
                            "data": chunk,
                            "more": idx < len(chunks) - 1,
                        }):
                            ok = False
                            break
                    if not ok:
                        break
        except Exception:
            pass
        finally:
            if conn_id is not None:
                removed = self._conns.pop(conn_id, None)
                if removed is not None:
                    removed.closed = True
                    if removed.writer_task is not None:
                        removed.writer_task.cancel()
                        removed.writer_task = None
                    removed.writer = None
                if host_id is not None:
                    self._hub.enqueue_downlink(host_id, {"type": "close_ws", "conn_id": conn_id})
            with contextlib.suppress(Exception):
                writer.close()


class MacBrowserHub:
    """Gateway-wide registry of awake paired Macs willing to host tunneled CDP sessions."""

    def __init__(
        self,
        owner_home: Path,
        *,
        clock: Callable[[], float] = time.monotonic,
        ttl: float = MAC_BROWSER_TTL,
        reap_interval: float = 1.0,
        on_unbind_home: Optional[Callable[[str, str], None]] = None,
    ):
        self.owner_home = Path(owner_home)
        self._clock = clock
        self._ttl = ttl
        self._reap_interval = max(0.05, float(reap_interval))
        self._on_unbind_home = on_unbind_home or _default_unbind_home
        # Single RLock shared by every `host.wake = Condition(self.lock)` so lock-order inversion is impossible.
        self.lock = threading.RLock()
        self.closed = False
        self.enabled = self._load_enabled()
        self.hosts: dict[str, _MacBrowserHost] = {}
        self.selected_host_id: Optional[str] = None
        self.pending_ensures: dict[str, _PendingEnsure] = {}
        # Active route per (host_id, profile_slot) -> _TunnelRoute
        self._active_routes: dict[tuple[str, str], _TunnelRoute] = {}
        # Bound Hermes profile home -> (host_id, instance_id, tunnel_url)
        self.bound_homes: dict[str, tuple[str, int, str]] = {}
        self._tunnel: Optional[_LoopbackTunnelServer] = None
        self._watchdog_stop = threading.Event()
        self._watchdog: Optional[threading.Thread] = None

    # -- watchdog -----------------------------------------------------------

    def _ensure_watchdog_locked(self) -> None:
        if self._watchdog is not None or self.closed:
            return
        self._watchdog = threading.Thread(
            target=self._watchdog_loop, name="hermie-mac-browser-watchdog", daemon=True
        )
        self._watchdog.start()

    def _watchdog_loop(self) -> None:
        while not self._watchdog_stop.wait(self._reap_interval):
            try:
                self.reap_stale_hosts()
            except Exception:
                pass

    def reap_stale_hosts(self) -> list[str]:
        now = self._clock()
        with self.lock:
            if self.closed:
                return []
            dropped, retired_routes = self._purge_locked(now)
        if retired_routes:
            self._after_routes_retired(retired_routes, process_confirmed_dead=False)
        return dropped

    # -- persistence --------------------------------------------------------

    def _config_path(self) -> Path:
        return self.owner_home / _CONFIG_FILENAME

    def _load_enabled(self) -> bool:
        try:
            data = json.loads(self._config_path().read_text(encoding="utf-8"))
            return isinstance(data, dict) and data.get("enabled") is True
        except Exception:
            return False

    def _save_enabled(self, enabled: bool) -> bool:
        path = self._config_path()
        try:
            path.parent.mkdir(parents=True, exist_ok=True)
            fd, tmp = tempfile.mkstemp(prefix=".hermie-mac-browser-", dir=str(path.parent))
            try:
                os.chmod(fd, 0o600)
                with os.fdopen(fd, "w", encoding="utf-8") as fh:
                    json.dump({"enabled": bool(enabled)}, fh, separators=(",", ":"))
                os.replace(tmp, path)
            except Exception:
                with contextlib.suppress(OSError):
                    os.unlink(tmp)
                raise
            return True
        except Exception:
            return False

    # -- host tracking & cleanup --------------------------------------------

    def _purge_locked(self, now: float) -> tuple[list[str], list[_TunnelRoute]]:
        stale = [hid for hid, host in self.hosts.items() if (now - host.last_seen) > self._ttl]
        retired: list[_TunnelRoute] = []
        for hid in stale:
            host = self.hosts.pop(hid)
            host.wake.notify_all()
            self._fail_ensures_for_host_locked(hid, "Mac went offline")
            retired.extend(self._clear_routes_for_host_locked(hid))
        if self.selected_host_id in stale:
            self.selected_host_id = None
        return stale, retired

    def _clear_routes_for_host_locked(self, host_id: str) -> list[_TunnelRoute]:
        removed: list[_TunnelRoute] = []
        for key in [k for k in self._active_routes if k[0] == host_id]:
            route = self._active_routes.pop(key, None)
            if route is not None:
                removed.append(route)
        return removed

    def _fail_ensures_for_host_locked(self, host_id: str, error: str) -> None:
        for req_id in [rid for rid, p in self.pending_ensures.items() if p.host_id == host_id]:
            pending = self.pending_ensures.pop(req_id)
            pending.ok = False
            pending.error = error
            pending.done.set()

    def _is_host_healthy_locked(self, host: _MacBrowserHost, now: float) -> bool:
        return host.available and host.unhealthy_until <= now

    def _choose_host_locked(self, now: float) -> Optional[_MacBrowserHost]:
        healthy = [h for h in self.hosts.values() if self._is_host_healthy_locked(h, now)]
        if not healthy:
            return None
        if self.selected_host_id:
            sticky = self.hosts.get(self.selected_host_id)
            if sticky is not None and self._is_host_healthy_locked(sticky, now):
                return sticky
        ordered = sorted(healthy, key=lambda h: (h.running, h.last_seen), reverse=True)
        self.selected_host_id = ordered[0].host_id
        return ordered[0]

    def _unbind_homes(self, *, host_ids: Optional[set[str]] = None, tunnel_urls: Optional[set[str]] = None) -> None:
        with self.lock:
            to_unbind: list[tuple[str, str]] = []
            for home_key, (hid, _inst, tunnel_url) in list(self.bound_homes.items()):
                match_host = host_ids is None and tunnel_urls is None
                if host_ids is not None and hid in host_ids:
                    match_host = True
                if tunnel_urls is not None and tunnel_url in tunnel_urls:
                    match_host = True
                if match_host:
                    self.bound_homes.pop(home_key, None)
                    to_unbind.append((home_key, tunnel_url))
        for home_key, tunnel_url in to_unbind:
            with contextlib.suppress(Exception):
                self._on_unbind_home(home_key, tunnel_url)

    def _after_routes_retired(self, routes: list[_TunnelRoute], *, process_confirmed_dead: bool = False) -> None:
        if not routes:
            return
        with self.lock:
            tunnel = self._tunnel
        retired_urls: set[str] = set()
        for route in routes:
            retired_urls.add(route.url)
            if tunnel is not None:
                tunnel.retire_routes(token=route.token, process_confirmed_dead=process_confirmed_dead)
            else:
                _record_retired_routes([route], process_confirmed_dead=process_confirmed_dead)
        if retired_urls:
            self._unbind_homes(tunnel_urls=retired_urls)

    def close(self) -> None:
        self._watchdog_stop.set()
        with self.lock:
            self.closed = True
            hosts = list(self.hosts.values())
            self.hosts.clear()
            self._active_routes.clear()
            self.selected_host_id = None
            for pending in list(self.pending_ensures.values()):
                pending.ok = False
                pending.error = "closed"
                pending.done.set()
            self.pending_ensures.clear()
            for host in hosts:
                host.wake.notify_all()
            tunnel, self._tunnel = self._tunnel, None
            watchdog, self._watchdog = self._watchdog, None
        if watchdog is not None and watchdog is not threading.current_thread():
            watchdog.join(2.0)
        if tunnel is not None:
            tunnel.close()
        self._unbind_homes(host_ids=None)

    # -- public hub API -----------------------------------------------------

    def is_route_live(
        self,
        host_id: str,
        instance_id: int,
        *,
        profile_key: str = "",
        slot_instance_id: str = "",
    ) -> bool:
        now = self._clock()
        with self.lock:
            if self.closed or not self.enabled:
                return False
            host = self.hosts.get(host_id)
            if host is None or host.instance_id != instance_id or (now - host.last_seen) > self._ttl:
                return False
            if profile_key and slot_instance_id and (host.tracks_slots or host.slot_instances):
                return host.slot_instances.get(profile_key) == slot_instance_id
            return True

    def has_active_route(self, url: str) -> bool:
        with self.lock:
            if self.closed or not self.enabled:
                return False
            return any(r.url == url for r in self._active_routes.values())

    def enqueue_downlink(self, host_id: str, event: dict[str, Any]) -> bool:
        ev_bytes = _estimate_event_bytes(event)
        with self.lock:
            if self.closed:
                return False
            host = self.hosts.get(host_id)
            if host is None:
                return False
            if (len(host.downlink) >= MAX_DOWNLINK_QUEUE
                    or (host.downlink and host.downlink_bytes + ev_bytes > MAX_DOWNLINK_BYTES)):
                return False
            host.downlink.append(event)
            host.downlink_bytes += ev_bytes
            host.wake.notify_all()
        return True

    def set_enabled(self, enabled: bool) -> dict[str, Any]:
        with self.lock:
            if self.closed:
                return {"ok": False}
            if not self._save_enabled(enabled):
                return {"ok": False}
            self.enabled = bool(enabled)
            hosts = list(self.hosts.values())
            tunnel = self._tunnel
            if not self.enabled:
                self._active_routes.clear()
                for pending in list(self.pending_ensures.values()):
                    pending.ok = False
                    pending.error = "disabled"
                    pending.done.set()
                self.pending_ensures.clear()
            for host in hosts:
                if not enabled:
                    host.downlink.clear()
                    host.downlink_bytes = 0
                    host.downlink.append({"type": "stop_browser"})
                    host.downlink_bytes = _estimate_event_bytes({"type": "stop_browser"})
                    host.ready_profiles.clear()
                    host.slot_instances.clear()
                host.wake.notify_all()
        if not enabled:
            if tunnel is not None:
                tunnel.retire_routes()
            self._unbind_homes(host_ids=None)
        return self.status()

    def status(self) -> dict[str, Any]:
        now = self._clock()
        with self.lock:
            if self.closed:
                return {"ok": False}
            _dropped, retired_dropped = self._purge_locked(now)
            ordered = sorted(self.hosts.values(), key=lambda h: h.last_seen, reverse=True)
            chosen = self._choose_host_locked(now) if self.enabled else None
            active = bool(self.enabled and chosen is not None)
            macs = [
                {
                    "id": hashlib.sha256(f"mac-browser:{h.host_id}".encode("utf-8")).hexdigest()[:16],
                    "name": h.name,
                    "mode": h.mode,
                    "browser_name": h.browser_name,
                    "running": h.running,
                    "available": self._is_host_healthy_locked(h, now),
                    "last_error": h.last_error,
                }
                for h in ordered
            ]
            active_mac = chosen.name if active and chosen is not None else None
            active_mode = chosen.mode if active and chosen is not None else None
            active_running = bool(chosen.running) if active and chosen is not None else False
            last_error = next((h.last_error for h in ordered if h.last_error), "") if not active else ""
            enabled = self.enabled
        if retired_dropped:
            self._after_routes_retired(retired_dropped, process_confirmed_dead=False)
        return {
            "ok": True,
            "enabled": enabled,
            "active": active,
            "active_mac": active_mac,
            "active_mode": active_mode,
            "active_running": active_running,
            "last_error": last_error,
            "macs": macs,
        }

    def pull(
        self,
        host_id: str,
        name: str,
        mode: str,
        browser_name: str,
        running: bool,
        wait_ms: int,
        *,
        available: Optional[bool] = None,
        slots: Optional[dict[str, str]] = None,
    ) -> dict[str, Any]:
        now = self._clock()
        wait_s = max(0.0, min(MAX_PULL_WAIT_MS, wait_ms) / 1000.0)
        is_available = bool(browser_name) if available is None else bool(available)
        retired_host_routes: list[_TunnelRoute] = []
        retired_slot_routes: list[_TunnelRoute] = []
        confirmed_dead_slots: list[tuple[str, str, str]] = []
        with self.lock:
            if self.closed:
                return {"ok": False}
            self._ensure_watchdog_locked()
            _dropped, retired_dropped = self._purge_locked(now)
            host = self.hosts.get(host_id)
            if host is None:
                if len(self.hosts) >= MAX_MAC_BROWSER_HOSTS:
                    return {"ok": False}
                host = _MacBrowserHost(
                    host_id=host_id,
                    name=name,
                    mode=mode,
                    browser_name=browser_name,
                    running=running,
                    available=is_available,
                    last_seen=now,
                    wake=threading.Condition(self.lock),
                    last_error="" if is_available else "No supported Chromium browser installed on this Mac.",
                    slot_instances=dict(slots) if slots is not None else {},
                    tracks_slots=(slots is not None),
                )
                self.hosts[host_id] = host
            else:
                mode_changed = host.mode != mode
                stopped_running = host.running and not running
                host.name = name
                host.mode = mode
                host.browser_name = browser_name
                host.running = running
                host.available = is_available
                host.last_seen = now
                if slots is not None:
                    host.tracks_slots = True
                if not is_available:
                    host.last_error = "No supported Chromium browser installed on this Mac."
                elif host.unhealthy_until <= now:
                    host.last_error = ""
                if mode_changed or (not host.tracks_slots and stopped_running):
                    for s_key, s_inst in host.slot_instances.items():
                        confirmed_dead_slots.append((host_id, s_key, s_inst))
                    host.instance_id += 1
                    host.ready_profiles.clear()
                    host.slot_instances.clear()
                    retired_host_routes = self._clear_routes_for_host_locked(host_id)
                elif slots is not None:
                    # Retire any route whose per-slot Chromium process exited or was replaced,
                    # and mark those disappeared slot_instance_ids confirmed dead!
                    for s_key, prev_inst in list(host.slot_instances.items()):
                        if slots.get(s_key) != prev_inst:
                            confirmed_dead_slots.append((host_id, s_key, prev_inst))
                    for (hid, slot_key), route in list(self._active_routes.items()):
                        if hid != host_id:
                            continue
                        live_inst = slots.get(slot_key)
                        if live_inst is None or (route.slot_instance_id and live_inst != route.slot_instance_id):
                            self._active_routes.pop((hid, slot_key), None)
                            retired_slot_routes.append(route)
                    host.slot_instances = dict(slots)
                    host.ready_profiles = {s for s in host.ready_profiles if s in slots}
            wake = host.wake
        if retired_dropped:
            self._after_routes_retired(retired_dropped, process_confirmed_dead=False)
        for hid, s_key, s_inst in confirmed_dead_slots:
            _mark_process_confirmed_dead(hid, s_key, s_inst)
        if slots is not None:
            _reconcile_host_live_slots(host_id, slots)
        elif retired_host_routes:
            _mark_host_all_processes_dead(host_id)
        if retired_host_routes:
            self._after_routes_retired(retired_host_routes, process_confirmed_dead=True)
        if retired_slot_routes:
            self._after_routes_retired(retired_slot_routes, process_confirmed_dead=True)

        deadline = self._clock() + wait_s
        with wake:
            while True:
                if self.closed or self.hosts.get(host_id) is not host:
                    return {"ok": True, "enabled": False, "events": []}
                host.last_seen = self._clock()
                if host.downlink:
                    events = list(host.downlink)
                    host.downlink.clear()
                    host.downlink_bytes = 0
                    return {"ok": True, "enabled": self.enabled, "events": events}
                enabled = self.enabled
                remaining = deadline - self._clock()
                if remaining <= 0:
                    return {"ok": True, "enabled": enabled, "events": []}
                wake.wait(timeout=min(remaining, 0.25))

    def push(self, host_id: str, events: list[dict[str, Any]]) -> dict[str, Any]:
        now = self._clock()
        with self.lock:
            if self.closed:
                return {"ok": False}
            _dropped, retired_dropped = self._purge_locked(now)
            host = self.hosts.get(host_id)
            if host is None:
                return {"ok": False}
            host.last_seen = now
            tunnel = self._tunnel
        if retired_dropped:
            self._after_routes_retired(retired_dropped, process_confirmed_dead=False)

        for event in events:
            etype = event.get("type")
            if etype == "browser_ready":
                req_id = event.get("req_id")
                ok = event.get("ok") is True
                bname = str(event.get("browser_name") or "").strip()
                bmode = str(event.get("mode") or "").strip()
                err = str(event.get("error") or "")
                slot_inst = str(event.get("slot_instance_id") or "").strip()
                retired_replaced: list[_TunnelRoute] = []
                with self.lock:
                    live = self.hosts.get(host_id)
                    pending = self.pending_ensures.pop(req_id, None) if isinstance(req_id, str) else None
                    if live is not None:
                        if ok:
                            live.running = True
                            live.last_error = ""
                            live.unhealthy_until = 0.0
                            if bname and _valid_label(bname):
                                live.browser_name = bname
                                live.available = True
                            if bmode in _VALID_MODES:
                                live.mode = bmode
                            if pending is not None and pending.host_id == host_id:
                                resolved_slot_inst = slot_inst or f"gen-{live.instance_id}"
                                old_route = self._active_routes.get((host_id, pending.profile_key))
                                if old_route is not None and old_route.slot_instance_id != resolved_slot_inst:
                                    self._active_routes.pop((host_id, pending.profile_key), None)
                                    retired_replaced.append(old_route)
                                live.ready_profiles.add(pending.profile_key)
                                live.slot_instances[pending.profile_key] = resolved_slot_inst
                                pending.slot_instance_id = resolved_slot_inst
                        else:
                            live.last_error = err or "Could not start browser on Mac."
                            live.unhealthy_until = self._clock() + UNHEALTHY_BACKOFF_S
                    if pending is not None and pending.host_id == host_id:
                        pending.ok = ok
                        pending.error = err
                        pending.browser_name = bname
                        pending.mode = bmode if bmode in _VALID_MODES else pending.mode
                        pending.done.set()
                if retired_replaced:
                    self._after_routes_retired(retired_replaced, process_confirmed_dead=True)
            elif etype in ("ws_opened", "ws_msg", "ws_chunk", "ws_closed"):
                if tunnel is not None:
                    tunnel.deliver_uplink(host_id, event)
        return {"ok": True}

    def offline(self, host_id: str, *, browser_stopped: bool = False) -> dict[str, Any]:
        retired_routes: list[_TunnelRoute] = []
        stopped_slots: list[tuple[str, str, str]] = []
        with self.lock:
            host = self.hosts.pop(host_id, None)
            if host is not None:
                if browser_stopped:
                    for s_key, s_inst in host.slot_instances.items():
                        stopped_slots.append((host_id, s_key, s_inst))
                self._fail_ensures_for_host_locked(host_id, "Mac went offline")
                retired_routes = self._clear_routes_for_host_locked(host_id)
                host.wake.notify_all()
            if self.selected_host_id == host_id:
                self.selected_host_id = None
        for hid, s_key, s_inst in stopped_slots:
            _mark_process_confirmed_dead(hid, s_key, s_inst)
        if browser_stopped:
            # Always clear all known processes for this host even if a prior `offline(False)` already popped it.
            _mark_host_all_processes_dead(host_id)
        if retired_routes:
            self._after_routes_retired(retired_routes, process_confirmed_dead=browser_stopped)
        return {"ok": True}

    # -- routing & fallback -------------------------------------------------

    def _ensure_tunnel(self) -> _LoopbackTunnelServer:
        with self.lock:
            if self.closed:
                raise RuntimeError("closed")
            if self._tunnel is None:
                self._tunnel = _LoopbackTunnelServer(self)
            tunnel = self._tunnel
        tunnel.start()
        return tunnel

    def ensure_ready_tunnel(
        self,
        *,
        profile_key: str = "default",
        timeout: float = ENSURE_BROWSER_TIMEOUT,
        is_interrupted: Optional[Callable[[], bool]] = None,
    ) -> Optional[_TunnelRoute]:
        """Ensure a healthy awake Mac has Chromium ready for `profile_key` and return its route."""
        deadline = self._clock() + timeout
        attempted_hosts: set[str] = set()

        while True:
            now = self._clock()
            if now >= deadline or (is_interrupted is not None and is_interrupted()):
                return None
            with self.lock:
                if self.closed or not self.enabled:
                    return None
                _dropped, retired_dropped = self._purge_locked(now)
                candidates = [
                    h for h in self.hosts.values()
                    if self._is_host_healthy_locked(h, now) and h.host_id not in attempted_hosts
                ]
                chosen = None
                if self.selected_host_id:
                    chosen = next((h for h in candidates if h.host_id == self.selected_host_id), None)
                if chosen is None and candidates:
                    candidates.sort(key=lambda h: (h.running, h.last_seen), reverse=True)
                    chosen = candidates[0]
                    self.selected_host_id = chosen.host_id
                if chosen is None:
                    chosen_id = None
                    other_candidates = 0
                else:
                    chosen_id = chosen.host_id
                    chosen_inst = chosen.instance_id
                    chosen_mode = chosen.mode
                    other_candidates = max(0, len(candidates) - 1)
                    # Dedicated mode isolates each Hermes bot profile; real_profile shares the consented snapshot.
                    slot = "shared" if chosen_mode == "real_profile" else profile_key
                    expected_slot_inst = chosen.slot_instances.get(slot, "")
                    if chosen.tracks_slots:
                        already_ready = bool(expected_slot_inst)
                    else:
                        already_ready = chosen.running and (slot in chosen.ready_profiles or not chosen.ready_profiles)
                    existing_route = self._active_routes.get((chosen_id, slot))
                    if existing_route is not None and (
                        existing_route.instance_id != chosen_inst
                        or (expected_slot_inst and existing_route.slot_instance_id != expected_slot_inst)
                    ):
                        self._active_routes.pop((chosen_id, slot), None)
                        existing_route = None
            if retired_dropped:
                self._after_routes_retired(retired_dropped, process_confirmed_dead=False)
            if chosen_id is None:
                return None

            tunnel = self._ensure_tunnel()
            if not already_ready:
                req_id = str(uuid4()).upper()
                pending = _PendingEnsure(
                    req_id=req_id, host_id=chosen_id, profile_key=slot, done=threading.Event()
                )
                with self.lock:
                    if self.closed or not self.enabled or chosen_id not in self.hosts:
                        return None
                    self.pending_ensures[req_id] = pending
                if not self.enqueue_downlink(chosen_id, {
                    "type": "ensure_browser",
                    "req_id": req_id,
                    "profile_key": slot,
                }):
                    with self.lock:
                        self.pending_ensures.pop(req_id, None)
                    attempted_hosts.add(chosen_id)
                    continue

                remaining_total = max(0.0, deadline - self._clock())
                per_host_budget = (
                    min(remaining_total, max(0.5, timeout / 2.0))
                    if other_candidates > 0 else remaining_total
                )
                host_deadline = min(deadline, self._clock() + per_host_budget)
                timed_out = False
                while not pending.done.is_set():
                    if is_interrupted is not None and is_interrupted():
                        with self.lock:
                            self.pending_ensures.pop(req_id, None)
                        return None
                    remaining = host_deadline - self._clock()
                    if remaining <= 0:
                        timed_out = True
                        with self.lock:
                            self.pending_ensures.pop(req_id, None)
                            live = self.hosts.get(chosen_id)
                            if live is not None:
                                live.last_error = "Timed out waiting for browser on Mac."
                                live.unhealthy_until = self._clock() + UNHEALTHY_BACKOFF_S
                            if self.selected_host_id == chosen_id:
                                self.selected_host_id = None
                        break
                    pending.done.wait(timeout=min(remaining, 0.25))

                if timed_out or not pending.ok:
                    attempted_hosts.add(chosen_id)
                    continue
                expected_slot_inst = pending.slot_instance_id or expected_slot_inst

            # Issue or reuse a route bound to this exact (host_id, instance_id, slot, slot_instance_id).
            with self.lock:
                live = self.hosts.get(chosen_id)
                if self.closed or not self.enabled or live is None or live.instance_id != chosen_inst:
                    attempted_hosts.add(chosen_id)
                    continue
                if live.tracks_slots and slot not in live.slot_instances:
                    attempted_hosts.add(chosen_id)
                    continue
                resolved_slot_inst = live.slot_instances.get(slot) or expected_slot_inst or f"gen-{chosen_inst}"
                route = self._active_routes.get((chosen_id, slot))
                if (
                    route is not None
                    and route.instance_id == chosen_inst
                    and route.slot_instance_id == resolved_slot_inst
                ):
                    return route
            new_route = tunnel.issue_route(
                host_id=chosen_id,
                instance_id=chosen_inst,
                profile_key=slot,
                mode=chosen_mode,
                slot_instance_id=resolved_slot_inst,
            )
            with self.lock:
                live = self.hosts.get(chosen_id)
                if self.closed or not self.enabled or live is None or live.instance_id != chosen_inst:
                    tunnel.retire_routes(token=new_route.token)
                    return None
                if (live.tracks_slots or live.slot_instances) and live.slot_instances.get(slot) != resolved_slot_inst:
                    tunnel.retire_routes(token=new_route.token)
                    attempted_hosts.add(chosen_id)
                    continue
                existing = self._active_routes.get((chosen_id, slot))
                if (
                    existing is not None
                    and existing.instance_id == chosen_inst
                    and existing.slot_instance_id == resolved_slot_inst
                ):
                    tunnel.retire_routes(token=new_route.token)
                    return existing
                self._active_routes[(chosen_id, slot)] = new_route
                _commit_active_route(new_route)
                return new_route

    def register_bound_home(self, home_key: str, route: _TunnelRoute) -> None:
        with self.lock:
            if not self.closed:
                self.bound_homes[home_key] = (route.host_id, route.instance_id, route.url)

    def forget_bound_home(self, home_key: str) -> None:
        with self.lock:
            self.bound_homes.pop(home_key, None)


# ---------------------------------------------------------------------------
# Hermes profile binding & pre_tool_call hook integration
# ---------------------------------------------------------------------------

def _stop_supervisors_for_cdp(old_cdp_url: str) -> None:
    """Stop any orphaned CDP supervisors still attached to `old_cdp_url` so BrowserWatch and
    hermie_wallet never resolve a dead Mac endpoint."""
    if not old_cdp_url:
        return
    try:
        from browser.supervisor import SUPERVISOR_REGISTRY
    except Exception:
        return
    task_ids: list[str] = []
    registry_lock = getattr(SUPERVISOR_REGISTRY, "_lock", None)
    # Pinned Hermes stores supervisors in `_by_task`; check `_supervisors` as a fallback.
    entries = getattr(SUPERVISOR_REGISTRY, "_by_task", None)
    if not isinstance(entries, dict):
        entries = getattr(SUPERVISOR_REGISTRY, "_supervisors", None)
    if isinstance(entries, dict):
        if registry_lock is not None:
            with registry_lock:
                task_ids = [tid for tid, sup in list(entries.items()) if getattr(sup, "cdp_url", "") == old_cdp_url]
        else:
            task_ids = [tid for tid, sup in list(entries.items()) if getattr(sup, "cdp_url", "") == old_cdp_url]
    for tid in task_ids:
        with contextlib.suppress(Exception):
            SUPERVISOR_REGISTRY.stop(tid)


def _stop_stale_profile_sessions(home_key: str, old_cdp_url: str) -> None:
    _stop_supervisors_for_cdp(old_cdp_url)
    with contextlib.suppress(Exception):
        from tools.browser_use_cli import stop_harness_daemons
        stop_harness_daemons(home_key)
    with contextlib.suppress(Exception):
        from browser import session as bs, session_lifecycle as sl
        with bs._cleanup_lock:
            stale_keys = [
                k for k, info in bs._active_sessions.items()
                if info.get("home_key") == home_key and info.get("cdp_url") == old_cdp_url
            ]
        for key in stale_keys:
            sl.cleanup_single_session(key)


def _default_unbind_home(home_key: str, expected_tunnel_url: str) -> None:
    """Clear `live_cdp_override` for `home_key` ONLY if it still points at our tunnel URL,
    and tear down stale harness daemons, sessions, and orphaned supervisors."""
    try:
        from browser import session_cdp
        from hermes_constants import reset_hermes_home_override, set_hermes_home_override
    except Exception:
        return
    with _home_lock(home_key):
        token = set_hermes_home_override(home_key)
        try:
            current = session_cdp.live_cdp_override()
            if current == expected_tunnel_url or (expected_tunnel_url == "" and is_tunnel_cdp_url(current)):
                session_cdp.set_live_cdp_override(None)
                _stop_stale_profile_sessions(home_key, current)
        except Exception:
            pass
        finally:
            reset_hermes_home_override(token)


def _has_config_or_env_override() -> bool:
    """True when `BROWSER_CDP_URL`, `browser.cdp_url`, or a remote `cloud_provider` is configured."""
    try:
        from browser.session_cdp import env_cdp_url
        from browser.session_cloud import browser_cfg
    except Exception:
        return False
    if env_cdp_url():
        return True
    if browser_cfg("cdp_url", "", lambda v: str(v or "").strip()):
        return True
    cloud = browser_cfg("cloud_provider", "", lambda v: str(v or "").strip().lower())
    if cloud and cloud != "local":
        return True
    return False


def prepare_for_tool(
    hub: Optional[MacBrowserHub],
    tool_name: str,
    args: Any = None,
    *,
    is_interrupted: Optional[Callable[[], bool]] = None,
) -> Optional[str]:
    """Route `browser_*` and browser-touching `hermie_wallet` calls through an awake paired Mac
    when enabled, or clear any stale tunnel override so Hermes falls back cleanly to the server.

    Returns the bound Mac tunnel URL (or non-tunnel override marker) when a Mac or explicit override
    route is active, or `None` when no Mac/override route is bound (e.g. Mac offline or disabled)."""
    if not isinstance(tool_name, str):
        return None
    is_browser = tool_name.startswith("browser_")
    wallet_action = args.get("action") if isinstance(args, dict) else None
    is_wallet_browser = tool_name == "hermie_wallet" and wallet_action not in _WALLET_OFFLINE_ACTIONS
    if not is_browser and not is_wallet_browser:
        return None

    try:
        from browser.session_cdp import live_cdp_override, set_live_cdp_override
        from hermes_constants import hermes_home_key
    except Exception:
        return None

    home_key = hermes_home_key()
    profile_key = opaque_profile_key(home_key)
    lock = _home_lock(home_key)

    with lock:
        current_live = live_cdp_override()
        # Manual `/browser connect` always wins.
        if current_live and not is_tunnel_cdp_url(current_live):
            return current_live
        # If an env/config CDP or remote cloud provider appeared while our tunnel was bound,
        # remove our tunnel override first so Hermes honors the user's explicit config!
        if _has_config_or_env_override():
            if current_live and is_tunnel_cdp_url(current_live):
                set_live_cdp_override(None)
                _stop_stale_profile_sessions(home_key, current_live)
            if hub is not None:
                hub.forget_bound_home(home_key)
            return "config"

    route: Optional[_TunnelRoute] = None
    if hub is not None and not hub.closed and hub.enabled:
        route = hub.ensure_ready_tunnel(profile_key=profile_key, is_interrupted=is_interrupted)

    # Re-validate override ownership and route liveness under the per-home lock before publishing.
    with lock:
        now_live = live_cdp_override()
        if now_live and not is_tunnel_cdp_url(now_live):
            return now_live
        if _has_config_or_env_override():
            if now_live and is_tunnel_cdp_url(now_live):
                set_live_cdp_override(None)
                _stop_stale_profile_sessions(home_key, now_live)
            if hub is not None:
                hub.forget_bound_home(home_key)
            return "config"

        if (route is not None and hub is not None and not hub.closed and hub.enabled
                and hub.is_route_live(route.host_id, route.instance_id)
                and hub.has_active_route(route.url)):
            if now_live != route.url:
                set_live_cdp_override(route.url)
                if now_live:
                    _stop_stale_profile_sessions(home_key, now_live)
                else:
                    with contextlib.suppress(Exception):
                        from tools.browser_use_cli import stop_harness_daemons
                        stop_harness_daemons(home_key)
            hub.register_bound_home(home_key, route)
            return route.url
        else:
            if now_live and is_tunnel_cdp_url(now_live):
                set_live_cdp_override(None)
                _stop_stale_profile_sessions(home_key, now_live)
            if hub is not None:
                hub.forget_bound_home(home_key)
            return None


# ---------------------------------------------------------------------------
# RPC validation for `plugin.hermie-device.mac_browser`
# ---------------------------------------------------------------------------

def _validate_push_events(events: Any) -> Optional[list[dict[str, Any]]]:
    if not isinstance(events, list) or len(events) > MAX_PUSH_EVENTS:
        return None
    validated: list[dict[str, Any]] = []
    for item in events:
        if not isinstance(item, dict):
            return None
        etype = item.get("type")
        if etype == "browser_ready":
            req_id = item.get("req_id")
            ok = item.get("ok")
            if not _valid_uuid(req_id) or type(ok) is not bool:
                return None
            bname = item.get("browser_name", "")
            mode = item.get("mode", "dedicated")
            err = item.get("error", "")
            slot_inst = item.get("slot_instance_id", "")
            if (not _valid_label(bname, allow_empty=True)
                    or (mode and mode not in _VALID_MODES)
                    or not isinstance(err, str) or len(err.encode("utf-8")) > 1024
                    or not isinstance(slot_inst, str)
                    or (slot_inst and _SLOT_INSTANCE_RE.fullmatch(slot_inst) is None)):
                return None
            ev_out = {
                "type": "browser_ready",
                "req_id": req_id.upper(),
                "ok": ok,
                "browser_name": bname.strip(),
                "mode": mode or "dedicated",
                "error": err,
            }
            if slot_inst:
                ev_out["slot_instance_id"] = slot_inst
            validated.append(ev_out)
        elif etype == "ws_opened":
            conn_id = item.get("conn_id")
            ok = item.get("ok")
            err = item.get("error", "")
            if (not _valid_uuid(conn_id) or type(ok) is not bool
                    or not isinstance(err, str) or len(err.encode("utf-8")) > 1024):
                return None
            validated.append({"type": "ws_opened", "conn_id": conn_id.upper(), "ok": ok, "error": err})
        elif etype == "ws_msg":
            conn_id = item.get("conn_id")
            data = item.get("data")
            if not _valid_uuid(conn_id) or not isinstance(data, str) or len(data.encode("utf-8")) > MAX_EVENT_BYTES:
                return None
            validated.append({"type": "ws_msg", "conn_id": conn_id.upper(), "data": data})
        elif etype == "ws_chunk":
            conn_id = item.get("conn_id")
            data = item.get("data")
            more = item.get("more")
            if (not _valid_uuid(conn_id) or not isinstance(data, str)
                    or len(data.encode("utf-8")) > MAX_EVENT_BYTES or type(more) is not bool):
                return None
            validated.append({"type": "ws_chunk", "conn_id": conn_id.upper(), "data": data, "more": more})
        elif etype == "ws_closed":
            conn_id = item.get("conn_id")
            reason = item.get("reason", "")
            if (not _valid_uuid(conn_id) or not isinstance(reason, str)
                    or len(reason.encode("utf-8")) > 512):
                return None
            validated.append({"type": "ws_closed", "conn_id": conn_id.upper(), "reason": reason})
        else:
            return None
    return validated


def handle_mac_browser_rpc(hub: MacBrowserHub, params: dict[str, Any]) -> dict[str, Any]:
    """Validate and dispatch `plugin.hermie-device.mac_browser` RPC parameters."""
    action = params.get("action")
    if action == "status":
        if set(params) != {"profile", "action"}:
            return {"ok": False}
        return hub.status()
    if action == "set_enabled":
        if set(params) != {"profile", "action", "enabled"}:
            return {"ok": False}
        enabled = params["enabled"]
        if type(enabled) is not bool:
            return {"ok": False}
        return hub.set_enabled(enabled)

    host_id = params.get("host_id")
    if not _valid_uuid(host_id):
        return {"ok": False}
    host_id = host_id.upper()

    if action == "offline":
        if not ({"profile", "action", "host_id"} <= set(params) <= {"profile", "action", "host_id", "browser_stopped"}):
            return {"ok": False}
        browser_stopped = params.get("browser_stopped", False)
        if type(browser_stopped) is not bool:
            return {"ok": False}
        return hub.offline(host_id, browser_stopped=browser_stopped)
    if action == "pull":
        allowed = {"profile", "action", "host_id", "name", "mode", "browser_name", "running", "available", "wait_ms", "slots"}
        required = {"profile", "action", "host_id", "name", "mode"}
        if not (required <= set(params) <= allowed):
            return {"ok": False}
        name = params["name"]
        mode = params["mode"]
        browser_name = params.get("browser_name", "")
        running = params.get("running", False)
        available = params.get("available")
        wait_ms = params.get("wait_ms", DEFAULT_PULL_WAIT_MS)
        raw_slots = params.get("slots")
        validated_slots: Optional[dict[str, str]] = None
        if raw_slots is not None:
            if not isinstance(raw_slots, dict) or len(raw_slots) > 64:
                return {"ok": False}
            validated_slots = {}
            for k, v in raw_slots.items():
                if (not isinstance(k, str) or not isinstance(v, str)
                        or _PROFILE_KEY_RE.fullmatch(k) is None
                        or _SLOT_INSTANCE_RE.fullmatch(v) is None):
                    return {"ok": False}
                validated_slots[k] = v
        if (not _valid_label(name) or mode not in _VALID_MODES
                or not _valid_label(browser_name, allow_empty=True)
                or type(running) is not bool
                or (available is not None and type(available) is not bool)
                or type(wait_ms) is not int or not 0 <= wait_ms <= MAX_PULL_WAIT_MS):
            return {"ok": False}
        return hub.pull(
            host_id,
            name.strip(),
            mode,
            browser_name.strip(),
            running,
            wait_ms,
            available=available,
            slots=validated_slots,
        )
    if action == "push":
        if set(params) != {"profile", "action", "host_id", "events"}:
            return {"ok": False}
        events = _validate_push_events(params["events"])
        if events is None:
            return {"ok": False}
        return hub.push(host_id, events)
    return {"ok": False}
