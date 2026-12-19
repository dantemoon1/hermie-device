"""Host live browser watch and takeover for Hermie (`plugin.hermie-device.browser`).

The owner watches the agent's own browser tab for one conversation and can take control of it
from a phone, tablet or Mac. One loopback CDP connection per conversation carries a screencast
that runs only while a viewer holds a short lease. Frames, typed text and keystrokes stay in
memory: they are never logged, persisted or written into history.

Privacy fences:
- Card-Live Safe Mode on the endpoint (wallet payment fill or a human typing card data) returns
  `private` with zero image bytes, even to the controlling viewer, and refuses takeover.
- Card inputs anywhere in the tab, including cross-origin payment iframes, hide frames from a
  viewer that does not hold control (checked before and after every capture).
- The pinned target and its document loader must match before and after a capture.

While a person holds control, a `pre_tool_call` fence blocks the agent's `browser_*` tools and
browser-touching `hermie_wallet` actions on that conversation and browser endpoint.
"""
from __future__ import annotations

import asyncio
import errno
import hashlib
import json
import math
import threading
import time
from dataclasses import dataclass
from typing import Any, Callable, Optional
from urllib.parse import urlsplit

from .checkout import CDPCheckoutDriver, CheckoutPage, classify_inputs, trusted_cdp_url

WATCH_TTL = 15.0
CONTROL_TTL = 180.0
_DEFAULT_WAIT_MS = 10000
_MAX_WAIT_MS = 15000
_FALLBACK_AFTER = 1.5
_IDLE_CLOSE = 15.0
_REAP_INTERVAL = 0.25
_FENCE_REPROBE_INTERVAL = 5.0
_DRAIN_TIMEOUT = 8.0
_INFLIGHT_STALE = 1860.0
_EXPIRY_SCAN_TIMEOUT = 5.0
_MAX_VIEWER = 64
_MAX_TEXT_BYTES = 1024
_MAX_SCROLL = 10000.0
_MAX_STATES = 256
_MAX_TASKS = 8
_SCREENCAST = {"format": "jpeg", "quality": 70, "maxWidth": 1000, "maxHeight": 1000, "everyNthFrame": 1}
_SCREENSHOT = {"format": "jpeg", "quality": 70}
_KEYS = {
    "Enter": (13, "Enter", "\r"),
    "Backspace": (8, "Backspace", ""),
    "Tab": (9, "Tab", ""),
    "Escape": (27, "Escape", ""),
    "ArrowUp": (38, "ArrowUp", ""),
    "ArrowDown": (40, "ArrowDown", ""),
    "ArrowLeft": (37, "ArrowLeft", ""),
    "ArrowRight": (39, "ArrowRight", ""),
}
_CARD_TOKENS = frozenset({"cc-number", "cc-csc", "cc-exp", "cc-exp-month", "cc-exp-year"})
_WALLET_OFFLINE_ACTIONS = frozenset({"list", "settle"})
_WALLET_MANUAL_CARD_ALLOWED = frozenset({"list", "settle", "close"})
_COMMON = frozenset({"profile", "session_id", "viewer", "action"})
_ALLOWED = {
    "status": _COMMON,
    "frame": _COMMON | {"last", "wait_ms"},
    "take": _COMMON | {"force"},
    "input": _COMMON | {"epoch", "kind", "x", "y", "dx", "dy", "text", "key"},
    "back": _COMMON | {"epoch"},
    "reload": _COMMON | {"epoch"},
    "hand_back": _COMMON | {"epoch"},
}
ACTIONS = frozenset(_ALLOWED)
_HUMAN_HAS_CONTROL = json.dumps({
    "error": "human_has_control",
    "next": "The user currently has control of the browser. Wait until they hand control back.",
})
_MANUAL_CARD_LIVE = json.dumps({
    "error": "manual_card_live",
    "next": (
        "Manually entered payment details are live in the browser. Browser tools and page observation "
        "are blocked until the user finishes or navigates away from the payment page."
    ),
})


def unavailable() -> dict:
    return {"ok": False, "error": "unavailable", "state": "unavailable"}


# One pass over the main document or a frame: the Safe Mode marker plus every visible input with
# the fields checkout's card classifier reads and whether it holds a value. Values never leave the page.
_CARD_SCAN_JS = r"""(() => {
  let marked = false;
  let index = 0;
  const inputs = [];
  (function walk(root) {
    for (const el of root.querySelectorAll("*")) {
      if (el.getAttribute && el.getAttribute("data-hermie-sensitive") === "1") marked = true;
      if (el.tagName === "INPUT" || el.tagName === "SELECT" || el.tagName === "TEXTAREA") {
        const i = index++;
        const type = el.tagName === "SELECT" ? "select"
          : (el.tagName === "TEXTAREA" ? "textarea" : (el.type || "text").toLowerCase());
        if (!["hidden", "submit", "button", "reset", "file", "image", "checkbox", "radio"].includes(type)) {
          const style = getComputedStyle(el);
          if (style.display !== "none" && style.visibility !== "hidden" && el.getClientRects().length > 0) {
            const labels = el.labels ? Array.from(el.labels, l => l.textContent || "") : [];
            const ariaText = (el.getAttribute("aria-labelledby") || "").split(/\s+/).filter(Boolean)
              .map(id => { const n = document.getElementById(id); return n ? (n.textContent || "") : ""; }).join(" ");
            inputs.push({
              index: i,
              type,
              autocomplete: el.getAttribute("autocomplete") || "",
              name: [el.name || "", el.id || ""].join(" "),
              label: [...labels, el.getAttribute("aria-label") || "", ariaText,
                      el.getAttribute("placeholder") || "", el.getAttribute("title") || ""].join(" "),
              filled: typeof el.value === "string" && el.value.length > 0,
            });
          }
        }
      }
      if (el.shadowRoot) walk(el.shadowRoot);
    }
  })(document);
  return { marked, inputs };
})()"""


def _origin(url: str) -> str:
    try:
        parts = urlsplit(url or "")
        if parts.scheme not in ("http", "https") or not parts.hostname:
            return ""
        host = parts.hostname
        if ":" in host:
            host = f"[{host}]"
        default = 443 if parts.scheme == "https" else 80
        port = f":{parts.port}" if parts.port and parts.port != default else ""
        return f"{parts.scheme}://{host}{port}"
    except ValueError:
        return ""


def _unit(value) -> bool:
    return type(value) in (int, float) and math.isfinite(value) and 0.0 <= value <= 1.0


def _finite(value) -> bool:
    return type(value) in (int, float) and math.isfinite(value)


def _int_value(value) -> int | None:
    if type(value) is int:
        return value
    if type(value) is float and math.isfinite(value) and value.is_integer():
        return int(value)
    return None


def _validate(params, session_id, profile) -> bool:
    if (not isinstance(session_id, str) or not session_id or not isinstance(params, dict)
            or params.get("session_id") != session_id or params.get("profile") != profile):
        return False
    action = params.get("action")
    if action not in ACTIONS or not set(params) <= _ALLOWED[action]:
        return False
    viewer = params.get("viewer")
    if not isinstance(viewer, str) or not viewer or len(viewer) > _MAX_VIEWER or not viewer.isprintable():
        return False
    if action == "frame":
        last = params.get("last")
        wait_ms = _int_value(params.get("wait_ms", _DEFAULT_WAIT_MS))
        if (last is not None and (not isinstance(last, str) or len(last) > 128)) or wait_ms is None:
            return False
    elif action == "take":
        if type(params.get("force", False)) is not bool:
            return False
    elif action in ("input", "back", "reload", "hand_back"):
        if _int_value(params.get("epoch")) is None:
            return False
    if action == "input":
        kind = params.get("kind")
        fields = set(params) - _COMMON - {"epoch", "kind"}
        if kind == "tap":
            return fields == {"x", "y"} and _unit(params["x"]) and _unit(params["y"])
        if kind == "scroll":
            return (fields <= {"x", "y", "dx", "dy"} and {"x", "y"} <= fields
                    and _unit(params["x"]) and _unit(params["y"])
                    and _finite(params.get("dx", 0)) and _finite(params.get("dy", 0)))
        if kind == "text":
            text = params.get("text")
            return (fields == {"text"} and isinstance(text, str) and text and "\x00" not in text
                    and len(text.encode("utf-8")) <= _MAX_TEXT_BYTES)
        if kind == "key":
            return fields == {"key"} and params.get("key") in _KEYS
        return False
    return True


# ---------------------------------------------------------------------------
# Loopback CDP transport
# ---------------------------------------------------------------------------

class _CDP:
    """Multiplexed CDP client: many concurrent calls plus an event callback on one WebSocket."""

    def __init__(self, url: str, on_event: Callable[[dict], None]):
        self.url = url
        self.on_event = on_event
        self.ws = None
        self.seq = 0
        self.pending: dict[int, asyncio.Future] = {}
        self.reader: Optional[asyncio.Task] = None
        self.closed = False

    async def open(self) -> None:
        import websockets

        if not trusted_cdp_url(self.url):
            raise ValueError("Untrusted browser transport")

        class PinnedConnection(websockets.connect):
            def process_redirect(self, exc):
                return exc  # Never follow a redirect to another browser.

        self.ws = await PinnedConnection(self.url, max_size=32 * 1024 * 1024, open_timeout=8,
                                         close_timeout=2, proxy=None)
        self.reader = asyncio.ensure_future(self._read())

    async def _read(self) -> None:
        try:
            async for raw in self.ws:
                try:
                    message = json.loads(raw)
                except ValueError:
                    continue
                if "id" in message:
                    future = self.pending.pop(message["id"], None)
                    if future is not None and not future.done():
                        future.set_result(message)
                else:
                    try:
                        self.on_event(message)
                    except Exception:
                        pass
        except Exception:
            pass
        finally:
            self.closed = True
            for future in self.pending.values():
                if not future.done():
                    future.set_exception(ConnectionError("CDP connection closed"))
            self.pending.clear()
            try:
                self.on_event({"method": "Hermie.closed"})
            except Exception:
                pass

    async def call(self, method: str, params: Optional[dict] = None, sid: Optional[str] = None,
                   timeout: float = 15.0) -> dict:
        if self.closed or self.ws is None:
            raise ConnectionError("CDP connection closed")
        self.seq += 1
        request_id = self.seq
        message: dict[str, Any] = {"id": request_id, "method": method, "params": params or {}}
        if sid:
            message["sessionId"] = sid
        future = asyncio.get_running_loop().create_future()
        self.pending[request_id] = future
        try:
            await self.ws.send(json.dumps(message))
            raw = await asyncio.wait_for(future, timeout)
        finally:
            self.pending.pop(request_id, None)
        if "error" in raw:
            raise RuntimeError(f"CDP {method} failed")
        return raw.get("result", {})

    async def close(self) -> None:
        self.closed = True
        ws, self.ws = self.ws, None
        if ws is not None:
            try:
                await ws.close()
            except Exception:
                pass
        if self.reader is not None:
            self.reader.cancel()


class _Inspector(CDPCheckoutDriver):
    """Reuses checkout's frame walk (main document, in-process frames and cross-origin OOPIFs) over the
    shared view connection, with isolated worlds cached per frame so polling never leaks contexts."""

    def __init__(self, page: "_LivePage"):
        super().__init__(page.endpoint, None, page=CheckoutPage(
            endpoint=page.endpoint, target_id=page.target_id, context=page.context))
        self._view = page
        self._main_sid = page.main_sid
        self._known_sessions = {page.main_sid}
        self._worlds: dict[tuple, int] = {}

    def reset(self) -> None:
        self._worlds.clear()
        self._oopif_sessions.clear()
        self._known_sessions = {self._main_sid}

    def forget_frame(self, frame_id: str) -> None:
        for key in [k for k in self._worlds if k[1] == frame_id]:
            self._worlds.pop(key, None)

    def forget_session(self, sid: str) -> None:
        self._oopif_sessions.pop(sid, None)
        self._known_sessions.discard(sid)
        for key in [k for k in self._worlds if k[0] == sid]:
            self._worlds.pop(key, None)

    async def _call(self, method, params=None, *, sid=None):
        if method == "Page.createIsolatedWorld":
            key = (sid, (params or {}).get("frameId"))
            cached = self._worlds.get(key)
            if cached is not None:
                return {"executionContextId": cached}
            result = await self._view.cdp.call(method, params, sid)
            self._worlds[key] = result["executionContextId"]
            return result
        return await self._view.cdp.call(method, params, sid)

    async def scan(self) -> tuple[bool, bool]:
        """Return (card inputs present, card data filled) across every frame of the pinned tab.
        Fails closed: an incomplete inspection counts as present and filled."""
        for attempt in range(2):
            try:
                present = filled = False
                for sid, context_id, _ in await self._list_frame_channels(strict=True):
                    found = await self._eval_channel(sid, context_id, _CARD_SCAN_JS)
                    if (not isinstance(found, dict) or type(found.get("marked")) is not bool
                            or not isinstance(found.get("inputs"), list)):
                        raise RuntimeError("Incomplete card inspection")
                    if found["marked"]:
                        present = filled = True
                        continue
                    for item in found["inputs"]:
                        if isinstance(item, dict) and classify_inputs([item], kind="card").keys() & _CARD_TOKENS:
                            present = True
                            filled = filled or item.get("filled") is True
                return present, filled
            except Exception:
                self.reset()
        return True, True


@dataclass
class _Frame:
    id: str
    data: str
    width: int
    height: int
    at: float
    loader: str


class _LivePage:
    """One pinned tab on one loopback browser endpoint, driven from the view's event loop."""

    def __init__(self, endpoint: str, target_id: str):
        self.endpoint = endpoint
        self.target_id = target_id
        self.context = ""
        self.cdp = _CDP(endpoint, self._on_event)
        self.main_sid: Optional[str] = None
        self.inspector: Optional[_Inspector] = None
        self.loader = ""
        self.casting = False
        self.cast_count = 0
        self.latest: Optional[_Frame] = None
        self.navigations = 0
        self.dead = False
        self.detached = False
        self._event = asyncio.Event()

    def _notify(self) -> None:
        event, self._event = self._event, asyncio.Event()
        event.set()

    async def open(self) -> None:
        await self.cdp.open()
        info = (await self.cdp.call("Target.getTargetInfo", {"targetId": self.target_id}))["targetInfo"]
        if info.get("type") != "page":
            raise RuntimeError("Not a page")
        self.context = str(info.get("browserContextId") or "")
        attached = await self.cdp.call("Target.attachToTarget", {"targetId": self.target_id, "flatten": True})
        self.main_sid = attached["sessionId"]
        await self.cdp.call("Page.enable", sid=self.main_sid)
        self.loader = await self.document()
        self.inspector = _Inspector(self)

    async def close(self) -> None:
        self.dead = True
        self.casting = False
        self.latest = None
        await self.cdp.close()
        self._notify()

    def _on_event(self, message: dict) -> None:
        method = message.get("method")
        params = message.get("params") or {}
        sid = message.get("sessionId")
        if method == "Page.screencastFrame" and sid == self.main_sid and self.main_sid:
            asyncio.ensure_future(self._ack(params.get("sessionId")))
            data = params.get("data")
            if not self.casting or not isinstance(data, str) or not data:
                return
            meta = params.get("metadata") or {}
            self.latest = _Frame(
                id=hashlib.sha256(data.encode("ascii", "ignore")).hexdigest()[:24], data=data,
                width=int(round(meta.get("deviceWidth") or 0)), height=int(round(meta.get("deviceHeight") or 0)),
                at=time.time(), loader=self.loader)
            self.cast_count += 1
            self._notify()
        elif method == "Page.frameNavigated" and sid == self.main_sid:
            frame = params.get("frame") or {}
            if frame.get("parentId"):
                if self.inspector:
                    self.inspector.forget_frame(str(frame.get("id") or ""))
                return
            self.loader = str(frame.get("loaderId") or "")
            self.latest = None
            self.navigations += 1
            if self.inspector:
                self.inspector.reset()
            self._notify()
        elif method == "Page.navigatedWithinDocument" and sid == self.main_sid:
            self.navigations += 1
            self._notify()
        elif method == "Target.detachedFromTarget":
            detached = params.get("sessionId")
            if detached and detached == self.main_sid:
                self.dead = True
                self.detached = True
                self.latest = None
                self._notify()
            elif detached and self.inspector:
                self.inspector.forget_session(detached)
        elif method == "Hermie.closed":
            self.dead = True
            self.latest = None
            self._notify()

    async def _ack(self, cast_session) -> None:
        try:
            await self.cdp.call("Page.screencastFrameAck", {"sessionId": cast_session}, self.main_sid, timeout=5)
        except Exception:
            pass

    async def document(self) -> str:
        tree = (await self.cdp.call("Page.getFrameTree", sid=self.main_sid))["frameTree"]["frame"]
        if tree.get("id") != self.target_id or not tree.get("loaderId"):
            raise RuntimeError("Missing document")
        return str(tree["loaderId"])

    async def info(self) -> dict:
        target = (await self.cdp.call("Target.getTargetInfo", {"targetId": self.target_id}))["targetInfo"]
        width, height = await self.viewport()
        return {"origin": _origin(str(target.get("url") or "")), "title": str(target.get("title") or "")[:200],
                "width": width, "height": height}

    async def viewport(self) -> tuple[int, int]:
        metrics = await self.cdp.call("Page.getLayoutMetrics", sid=self.main_sid)
        view = metrics.get("cssVisualViewport") or metrics.get("visualViewport") or {}
        return int(round(view.get("clientWidth") or 0)), int(round(view.get("clientHeight") or 0))

    async def scan(self) -> tuple[bool, bool]:
        return await self.inspector.scan()

    async def start_cast(self) -> None:
        if not self.casting:
            self.casting = True
            self.cast_count = 0
            self.latest = None
            try:
                await self.cdp.call("Page.startScreencast", dict(_SCREENCAST), self.main_sid)
            except BaseException:
                self.casting = False
                raise

    async def stop_cast(self) -> None:
        was = self.casting
        self.casting = False
        self.latest = None
        if was and not self.dead:
            try:
                await self.cdp.call("Page.stopScreencast", sid=self.main_sid, timeout=5)
            except Exception:
                pass

    async def _hidden(self) -> bool:
        try:
            return await self.inspector._eval_main("document.visibilityState") == "hidden"
        except Exception:
            self.inspector.reset()
            return False

    async def screenshot(self, loader: str) -> Optional[_Frame]:
        shot = await self.cdp.call("Page.captureScreenshot", dict(_SCREENSHOT), self.main_sid)
        data = shot.get("data")
        if not isinstance(data, str) or not data or self.loader != loader:
            return None
        width, height = await self.viewport()
        return _Frame(id=hashlib.sha256(data.encode("ascii", "ignore")).hexdigest()[:24], data=data,
                      width=width, height=height, at=time.time(), loader=loader)

    async def wait_frame(self, last: Optional[str], loader: str, deadline: float) -> Optional[_Frame]:
        """Wait for a frame of `loader` whose id differs from `last`; fall back to one capture when the
        tab is hidden or the screencast stays silent for `_FALLBACK_AFTER` seconds."""
        loop = asyncio.get_running_loop()
        fallback_at = loop.time() + _FALLBACK_AFTER
        fell_back = False
        while True:
            frame = self.latest
            if frame is not None and frame.loader == loader and frame.id != last:
                return frame
            if self.dead or self.loader != loader:
                return None
            now = loop.time()
            if now >= deadline:
                return None
            if not fell_back and now >= fallback_at:
                fell_back = True
                if self.cast_count == 0 or await self._hidden():
                    shot = await self.screenshot(loader)
                    if shot is not None:
                        self.latest = shot
                        if shot.id != last:
                            return shot
                continue
            until = deadline if fell_back else min(deadline, fallback_at)
            event = self._event
            try:
                await asyncio.wait_for(event.wait(), max(0.01, until - now))
            except asyncio.TimeoutError:
                pass

    async def _point(self, x: float, y: float) -> tuple[float, float]:
        width, height = await self.viewport()
        return (min(max(x, 0.0), 1.0) * max(width - 1, 0), min(max(y, 0.0), 1.0) * max(height - 1, 0))

    async def tap(self, x: float, y: float) -> None:
        px, py = await self._point(x, y)
        mouse = {"x": px, "y": py}
        await self.cdp.call("Input.dispatchMouseEvent", {"type": "mouseMoved", **mouse}, self.main_sid)
        for kind in ("mousePressed", "mouseReleased"):
            await self.cdp.call("Input.dispatchMouseEvent",
                                {"type": kind, **mouse, "button": "left", "clickCount": 1}, self.main_sid)

    async def scroll(self, x: float, y: float, dx: float, dy: float) -> None:
        px, py = await self._point(x, y)
        clamp = lambda v: max(-_MAX_SCROLL, min(_MAX_SCROLL, float(v)))
        await self.cdp.call("Input.dispatchMouseEvent", {
            "type": "mouseWheel", "x": px, "y": py, "deltaX": clamp(dx), "deltaY": clamp(dy)}, self.main_sid)

    async def text(self, text: str) -> None:
        await self.cdp.call("Input.insertText", {"text": text}, self.main_sid)

    async def key(self, key: str) -> None:
        code, name, text = _KEYS[key]
        down = {"type": "keyDown" if text else "rawKeyDown", "key": name, "code": name,
                "windowsVirtualKeyCode": code, "nativeVirtualKeyCode": code}
        if text:
            # Enter carries its character so forms submit, as a hardware key would.
            down.update(text=text, unmodifiedText=text)
        await self.cdp.call("Input.dispatchKeyEvent", down, self.main_sid)
        await self.cdp.call("Input.dispatchKeyEvent", {
            "type": "keyUp", "key": name, "code": name,
            "windowsVirtualKeyCode": code, "nativeVirtualKeyCode": code}, self.main_sid)

    async def _await_navigation(self, before: int, timeout: float) -> None:
        loop = asyncio.get_running_loop()
        deadline = loop.time() + timeout
        while self.navigations == before and not self.dead:
            remaining = deadline - loop.time()
            if remaining <= 0:
                return
            event = self._event
            try:
                await asyncio.wait_for(event.wait(), remaining)
            except asyncio.TimeoutError:
                return

    async def back(self) -> None:
        history = await self.cdp.call("Page.getNavigationHistory", sid=self.main_sid)
        index = history.get("currentIndex", 0)
        entries = history.get("entries") or []
        if isinstance(index, int) and 0 < index < len(entries):
            before = self.navigations
            await self.cdp.call("Page.navigateToHistoryEntry", {"entryId": entries[index - 1]["id"]}, self.main_sid)
            await self._await_navigation(before, 3.0)

    async def reload(self) -> None:
        before = self.navigations
        await self.cdp.call("Page.reload", sid=self.main_sid)
        await self._await_navigation(before, 5.0)


# ---------------------------------------------------------------------------
# Session leases, takeover fence and RPC
# ---------------------------------------------------------------------------

@dataclass
class _Lease:
    viewer: str
    expires: float
    endpoint: str = ""
    target_id: str = ""


@dataclass
class _InFlightCall:
    key: tuple[str, str]
    session_id: str
    owner: str
    task_id: str
    tool_name: str
    endpoint: str
    started: float


class _ViewState:
    def __init__(self, session_id: str):
        self.session_id = session_id
        self.endpoint = ""
        self.target_id: Optional[str] = None
        self.page = None
        self.page_lock: Optional[asyncio.Lock] = None
        self.op_lock = threading.Lock()
        # Multiple passive watchers can share frames simultaneously (Design for the next device).
        self.watchers: dict[str, float] = {}
        self.control: Optional[_Lease] = None
        # Set while `_take` is draining already-admitted browser/wallet calls before enabling human input.
        self.taking_in_progress: Optional[tuple[str, str]] = None
        # Set when control expires until the scan confirms clean or arms manual_card_fence.
        self.pending_expiry_scan: bool = False
        self.pending_expiry_target: Optional[tuple[str, str]] = None
        self.pending_expiry_desktop = None
        # Self-contained manual-card fence: (endpoint, target_id, loader_id). Blocks agent tools
        # (including unscrubbed wallet observe) and passive watchers without locking out the user.
        self.manual_card_fence: Optional[tuple[str, str, Optional[str]]] = None
        self.last_fence_probe: float = 0.0
        self.epoch = 0
        self.desktop = None
        self.used = 0.0


def _lookup_task(task_id: str) -> tuple[str, Optional[str]]:
    """Raw (CDP URL, driven target) Hermes recorded for a browser task, without any fallback."""
    try:
        from browser.supervisor import SUPERVISOR_REGISTRY
        supervisor = SUPERVISOR_REGISTRY.get(task_id)
        url = str(getattr(supervisor, "cdp_url", "") or "") if supervisor else ""
        if url:
            target = str(getattr(supervisor, "_driven_target_id", "") or getattr(supervisor, "target_id", "") or "")
            return url, target.strip() or None
    except Exception:
        pass
    try:
        from browser.session import session_for_task
        session = session_for_task(task_id) or {}
        url = str(session.get("cdp_url") or "")
        if url:
            target = str(session.get("_driven_target_id") or session.get("target_id")
                         or session.get("page_target_id") or "")
            return url, target.strip() or None
    except Exception:
        pass
    return "", None


def _default_fence_status(endpoint: str) -> bool:
    from .wallet_browser import is_endpoint_fenced
    return is_endpoint_fenced(endpoint)


def _default_mark_fenced(endpoint: str, **scope) -> bool:
    from .wallet_browser import mark_endpoint_fenced
    return mark_endpoint_fenced(endpoint, **scope)


def _default_owner_of(session_id: str) -> str:
    try:
        from gateway.session_plugin_rpc import _find_live
        owner_id, _ = _find_live(session_id)
        return str(owner_id or session_id)
    except Exception:
        return session_id


def _desktop_acquire(viewer: str, *, profile_key: Optional[str] = None):
    """Acquire upstream `bots.desktop.lease` for `profile_key` (Hermes HERMES_HOME path)."""
    try:
        from bots.desktop import lease
    except Exception:
        return None
    try:
        if profile_key is not None:
            grant = lease.acquire(viewer, profile_key=profile_key)
        else:
            grant = lease.acquire(viewer)
        return (lease, viewer, grant, profile_key) if grant is not None else None
    except Exception:
        return None


def _desktop_release(held) -> None:
    if not held:
        return
    lease, viewer, grant, profile_key = held
    epoch = getattr(grant, "epoch", None)
    try:
        if profile_key is not None:
            lease.release(viewer, profile_key=profile_key, epoch=epoch)
        else:
            lease.release(viewer, epoch=epoch)
    except Exception:
        pass


def _desktop_still_held(held) -> bool:
    """Verify upstream `bots.desktop.lease.get(profile_key)` still matches our human viewer and epoch."""
    if not held:
        return True
    lease, viewer, grant, profile_key = held
    getter = getattr(lease, "get", None)
    if not callable(getter):
        return True
    try:
        active = getter(profile_key) if profile_key is not None else getter()
        if active is None:
            return False
        holder = getattr(active, "holder", None)
        viewer_id = getattr(active, "viewer_id", None)
        active_epoch = getattr(active, "epoch", None)
        expected_epoch = getattr(grant, "epoch", None)
        if holder != "human":
            return False
        if viewer_id != viewer:
            return False
        if expected_epoch is not None and active_epoch != expected_epoch:
            return False
        return True
    except Exception:
        return False


def _live_cdp_override_for_fence() -> str:
    try:
        from browser.session_cdp import live_cdp_override
        return str(live_cdp_override() or "")
    except Exception:
        return ""


_VIEWS_LOCK = threading.Lock()
_ACTIVE_VIEWS: list["BrowserView"] = []
_LOCAL_ADMISSION_LOCK = threading.RLock()


def _shared_view_registry() -> tuple[threading.Lock, list["BrowserView"]]:
    """Share the active BrowserView list across separately loaded profile module instances
    even when a profile registers before `_default_authority()` exists."""
    try:
        from .mac_browser import _shared_state
        st = _shared_state()
        return st.views_lock, st.active_views
    except Exception:
        pass
    return _VIEWS_LOCK, _ACTIVE_VIEWS


def _shared_admission_lock() -> threading.RLock:
    """Process-wide lock serializing Take Control publication against cross-profile call admission."""
    try:
        from .mac_browser import _shared_state
        return _shared_state().admission_lock
    except Exception:
        return _LOCAL_ADMISSION_LOCK


def _same_endpoint(ep1: str, ep2: str) -> bool:
    if not ep1 or not ep2:
        return False
    if ep1 == ep2:
        return True
    try:
        from .mac_browser import same_browser_process
        return same_browser_process(ep1, ep2)
    except Exception:
        return False


class BrowserView:
    def __init__(self, ctx, *, resolve=None, fence_status=None, mark_fenced=None, owner_of=None,
                 page_factory=None, probe_target=None, clock: Callable[[], float] = time.monotonic,
                 watch_ttl: float = WATCH_TTL, control_ttl: float = CONTROL_TTL,
                 reap_interval: float = _REAP_INTERVAL, drain_timeout: float = _DRAIN_TIMEOUT,
                 expiry_scan_timeout: float = _EXPIRY_SCAN_TIMEOUT):
        self.ctx = ctx
        self.profile = getattr(ctx, "profile_name", None)
        self._resolve_override = resolve
        self._fence_status = fence_status or _default_fence_status
        self._mark_fenced = mark_fenced or _default_mark_fenced
        self._owner_of = owner_of or _default_owner_of
        self._page_factory = page_factory or _LivePage
        self._probe_target_override = probe_target
        self._clock = clock
        self.watch_ttl = watch_ttl
        self.control_ttl = control_ttl
        self.reap_interval = reap_interval
        self.drain_timeout = drain_timeout
        self.expiry_scan_timeout = expiry_scan_timeout
        self._lock = threading.Lock()
        self._inflight_cv = threading.Condition(self._lock)
        self._inflight: dict[tuple[str, str], _InFlightCall] = {}
        self._states: dict[str, _ViewState] = {}
        self._tasks: dict[str, list[str]] = {}
        self._loop: Optional[asyncio.AbstractEventLoop] = None
        self._thread: Optional[threading.Thread] = None
        self.closed = False
        self._view_registry = _shared_view_registry()
        vlock, vlist = self._view_registry
        with vlock:
            vlist.append(self)

    # -- event loop ---------------------------------------------------------

    def _ensure_loop(self) -> asyncio.AbstractEventLoop:
        with self._lock:
            if self.closed:
                raise RuntimeError("closed")
            if self._loop is not None:
                return self._loop
            loop = asyncio.new_event_loop()
            ready = threading.Event()

            def run():
                asyncio.set_event_loop(loop)
                loop.call_soon(ready.set)
                loop.create_task(self._reaper())
                loop.run_forever()
                try:
                    pending = [t for t in asyncio.all_tasks(loop) if not t.done()]
                    for task in pending:
                        task.cancel()
                    if pending:
                        loop.run_until_complete(asyncio.gather(*pending, return_exceptions=True))
                finally:
                    loop.close()

            self._thread = threading.Thread(target=run, name="hermie-browser-view", daemon=True)
            self._thread.start()
            self._loop = loop
        ready.wait(5)
        return loop

    def _run(self, coro, timeout: float = 30.0):
        loop = self._ensure_loop()
        future = asyncio.run_coroutine_threadsafe(coro, loop)
        try:
            return future.result(timeout)
        except BaseException:
            future.cancel()
            raise

    async def _reaper(self) -> None:
        while True:
            await asyncio.sleep(self.reap_interval)
            try:
                await self._reap_once()
            except Exception:
                pass

    async def _reap_once(self) -> None:
        now = self._clock()
        work = []
        expiry_scans = []
        fence_rechecks = []
        with self._lock:
            for state in list(self._states.values()):
                if self._expire_locked(state, now):
                    exp_ep, exp_tid = state.pending_expiry_target or (state.endpoint, state.target_id or "")
                    expiry_scans.append((state, state.page, exp_ep, exp_tid, state.pending_expiry_desktop))
                    state.pending_expiry_desktop = None
                active = (bool(state.watchers) or state.control is not None
                          or state.pending_expiry_scan or state.taking_in_progress is not None)
                work.append((state, active, state.page, now - state.used))
                if (state.manual_card_fence is not None and state.control is None
                        and not state.pending_expiry_scan and state.taking_in_progress is None):
                    detached = bool(state.page is not None and getattr(state.page, "detached", False)
                                    and state.manual_card_fence[:2] == (state.page.endpoint, state.page.target_id))
                    if detached or (now - state.last_fence_probe >= _FENCE_REPROBE_INTERVAL):
                        state.last_fence_probe = now
                        fence_rechecks.append(state)
        for state, page, endpoint, target_id, held_desktop in expiry_scans:
            await self._finish_expiry_scan(state, page, endpoint, target_id, held_desktop)
        for state in fence_rechecks:
            await self._maybe_clear_manual_fence(state)
        for state, active, page, idle in work:
            if page is None or active:
                continue
            if page.casting:
                await page.stop_cast()
            if idle >= _IDLE_CLOSE or page.dead:
                with self._lock:
                    if (state.page is page and not state.watchers and state.control is None
                            and not state.pending_expiry_scan and state.taking_in_progress is None):
                        state.page = None
                        if (getattr(page, "detached", False) and state.manual_card_fence
                                and state.manual_card_fence[:2] == (page.endpoint, page.target_id)):
                            state.manual_card_fence = None
                    else:
                        continue
                await page.close()

    async def _finish_expiry_scan(self, state: _ViewState, page, endpoint: str, target_id: Optional[str], held_desktop) -> None:
        """Scan a pinned tab after control expiry BEFORE lifting the agent fence.
        Runs under a strict timeout and always cleans up `pending_expiry_scan` and the desktop
        lease in `finally` (arming `manual_card_fence` fail-closed on timeout/cancel/error)."""
        filled = True
        loader = None
        live_target = target_id or ""
        try:
            if not endpoint or not live_target:
                filled = False
            elif page is not None and page.endpoint == endpoint and page.target_id == live_target:
                if getattr(page, "detached", False):
                    filled = False
                elif not page.dead:
                    _, filled = await asyncio.wait_for(page.scan(), timeout=self.expiry_scan_timeout)
                    loader = page.loader or None
                else:
                    filled = await asyncio.wait_for(
                        self._probe_fenced_target(endpoint, live_target, None),
                        timeout=self.expiry_scan_timeout,
                    )
            else:
                filled = await asyncio.wait_for(
                    self._probe_fenced_target(endpoint, live_target, None),
                    timeout=self.expiry_scan_timeout,
                )
        except BaseException:
            # Timeout, cancellation, or CDP failure: keep manual_card_fence armed fail-closed.
            filled = bool(endpoint and live_target)
        finally:
            with self._lock:
                if filled and endpoint and live_target:
                    state.manual_card_fence = (endpoint, live_target, loader)
                state.pending_expiry_scan = False
                state.pending_expiry_target = None
            _desktop_release(held_desktop)

    def reap(self) -> None:
        """Run one expiry pass now (tests and shutdown)."""
        self._run(self._reap_once(), timeout=10)

    def close(self) -> None:
        vlock, vlist = self._view_registry
        with vlock:
            vlist[:] = [v for v in vlist if v is not self]
        with self._lock:
            if self.closed:
                return
            self.closed = True
            states = list(self._states.values())
            self._states.clear()
            self._tasks.clear()
            self._inflight.clear()
            self._inflight_cv.notify_all()
            loop, thread = self._loop, self._thread
            self._loop = self._thread = None
            held = []
            for state in states:
                state.control = None
                state.taking_in_progress = None
                state.watchers.clear()
                state.pending_expiry_scan = False
                state.pending_expiry_target = None
                state.manual_card_fence = None
                held.append(state.desktop)
                held.append(state.pending_expiry_desktop)
                state.desktop = None
                state.pending_expiry_desktop = None
        for item in held:
            _desktop_release(item)
        if loop is None:
            return

        async def shutdown():
            for state in states:
                if state.page is not None:
                    try:
                        await state.page.stop_cast()
                        await state.page.close()
                    except Exception:
                        pass
                    state.page = None

        try:
            asyncio.run_coroutine_threadsafe(shutdown(), loop).result(5)
        except Exception:
            pass
        loop.call_soon_threadsafe(loop.stop)
        if thread is not None and thread is not threading.current_thread():
            thread.join(5)

    # -- leases -------------------------------------------------------------

    def _expire_locked(self, state: _ViewState, now: float) -> bool:
        """Expire stale watch/control leases. Control expiry marks `pending_expiry_scan` so the
        agent fence stays armed until the live tab is scanned for manually entered card data."""
        for vid in [v for v, exp in state.watchers.items() if exp <= now]:
            state.watchers.pop(vid, None)
        if state.control is not None and state.control.expires <= now:
            leased = state.control
            state.control = None
            state.epoch += 1
            state.pending_expiry_scan = True
            state.pending_expiry_target = (leased.endpoint or state.endpoint, leased.target_id or state.target_id or "")
            state.pending_expiry_desktop, state.desktop = state.desktop, None
            if state.page is not None:
                state.page.latest = None
                if hasattr(state.page, "cast_count"):
                    state.page.cast_count = 0
            return True
        return False

    def _state_locked(self, session_id: str) -> _ViewState:
        state = self._states.get(session_id)
        if state is None:
            if len(self._states) >= _MAX_STATES:
                idle = sorted((s for s in self._states.values()
                               if s.control is None and not s.watchers and s.page is None
                               and not s.pending_expiry_scan and s.manual_card_fence is None),
                              key=lambda s: s.used)
                for victim in idle[: max(1, len(self._states) - _MAX_STATES + 1)]:
                    self._states.pop(victim.session_id, None)
            state = self._states[session_id] = _ViewState(session_id)
        state.used = self._clock()
        return state

    def _other_controls(self, state: _ViewState, viewer: str) -> bool:
        """True when a different viewer holds exclusive input control."""
        return state.control is not None and state.control.viewer != viewer

    def _profile_key(self) -> Optional[str]:
        home = getattr(getattr(self.ctx, "_manager", None), "owner_home", None)
        return str(home) if home is not None and str(home) else None

    def _manual_fence_for(self, state: _ViewState, endpoint: str) -> bool:
        return bool(state.manual_card_fence and _same_endpoint(state.manual_card_fence[0], endpoint))

    async def _probe_fenced_target(self, endpoint: str, target_id: str, fenced_loader: Optional[str]) -> bool:
        """Directly check whether the pinned `(endpoint, target_id)` still exists with live card data.
        Returns False ONLY when the tab/browser is confirmed gone or the pinned tab is confirmed clean."""
        if self._probe_target_override is not None:
            try:
                return bool(await self._probe_target_override(endpoint, target_id, fenced_loader))
            except Exception:
                return True
        # Release ONLY when the backing Mac Chromium process is positively confirmed dead;
        # if the same process reconnected under a fresh tunnel URL, probe that fresh URL!
        probe_endpoint = endpoint
        try:
            from .mac_browser import (
                current_url_for_tunnel_process,
                is_confirmed_dead_tunnel_url,
                is_retired_tunnel_url,
            )
            if is_confirmed_dead_tunnel_url(endpoint):
                return False
            if is_retired_tunnel_url(endpoint):
                live = current_url_for_tunnel_process(endpoint)
                if not live:
                    return True
                probe_endpoint = live
        except Exception:
            pass
        if self._page_factory is _LivePage:
            cdp = None
            try:
                cdp = _CDP(probe_endpoint, lambda _: None)
                await asyncio.wait_for(cdp.open(), timeout=3.0)
                targets = (await asyncio.wait_for(cdp.call("Target.getTargets"), timeout=3.0)).get("targetInfos") or []
            except (ConnectionRefusedError, FileNotFoundError):
                return False
            except OSError as exc:
                if exc.errno in (errno.ECONNREFUSED, errno.ENOENT):
                    return False
                return True
            except Exception:
                return True
            finally:
                if cdp is not None:
                    try:
                        await cdp.close()
                    except Exception:
                        pass
            if not any(t.get("targetId") == target_id and t.get("type") == "page" for t in targets):
                return False
            probe = _LivePage(probe_endpoint, target_id)
            try:
                await asyncio.wait_for(probe.open(), timeout=3.0)
                cur_loader = await asyncio.wait_for(probe.document(), timeout=3.0)
                present, filled = await asyncio.wait_for(probe.scan(), timeout=3.0)
                if not filled and (not present or (fenced_loader is not None and cur_loader != fenced_loader)):
                    return False
                return True
            except Exception:
                return True
            finally:
                try:
                    await probe.close()
                except Exception:
                    pass
        probe = self._page_factory(endpoint, target_id)
        try:
            await asyncio.wait_for(probe.open(), timeout=3.0)
            if getattr(probe, "detached", False):
                return False
            cur_loader = await asyncio.wait_for(probe.document(), timeout=3.0)
            present, filled = await asyncio.wait_for(probe.scan(), timeout=3.0)
            if not filled and (not present or (fenced_loader is not None and cur_loader != fenced_loader)):
                return False
            return True
        except (ConnectionRefusedError, LookupError):
            return False
        except OSError as exc:
            if exc.errno in (errno.ECONNREFUSED, errno.ENOENT):
                return False
            return True
        except Exception:
            return True
        finally:
            try:
                await probe.close()
            except Exception:
                pass

    async def _maybe_clear_manual_fence(self, state: _ViewState, page=None, endpoint: Optional[str] = None) -> bool:
        """Clear a manual-card fence ONLY when its pinned target is confirmed closed or clean."""
        with self._lock:
            fence = state.manual_card_fence
            live_page = page if page is not None else state.page
        if not fence:
            return False
        fenced_endpoint, fenced_target, fenced_loader = fence
        if endpoint is not None and fenced_endpoint != endpoint:
            return False
        if live_page is not None and live_page.endpoint == fenced_endpoint and live_page.target_id == fenced_target:
            if getattr(live_page, "detached", False):
                with self._lock:
                    if state.manual_card_fence == fence:
                        state.manual_card_fence = None
                return False
            if not live_page.dead:
                try:
                    cur_loader = await asyncio.wait_for(live_page.document(), timeout=self.expiry_scan_timeout)
                    present, filled = await asyncio.wait_for(live_page.scan(), timeout=self.expiry_scan_timeout)
                except Exception:
                    return True
                if not filled and (not present or (fenced_loader is not None and cur_loader != fenced_loader)):
                    with self._lock:
                        if state.manual_card_fence == fence:
                            state.manual_card_fence = None
                    return False
                return True
        still_fenced = await self._probe_fenced_target(fenced_endpoint, fenced_target, fenced_loader)
        if not still_fenced:
            with self._lock:
                if state.manual_card_fence == fence:
                    state.manual_card_fence = None
            return False
        return True

    # -- resolution ---------------------------------------------------------

    def _remember_task(self, session_id: str, task_id: str) -> None:
        if not session_id or not task_id or not isinstance(task_id, str):
            return
        with self._lock:
            tasks = self._tasks.setdefault(session_id, [])
            if task_id in tasks:
                tasks.remove(task_id)
            tasks.insert(0, task_id)
            del tasks[_MAX_TASKS:]
            if len(self._tasks) > _MAX_STATES:
                self._tasks.pop(next(iter(self._tasks)))

    def _agent_task(self, session_id: str) -> Optional[str]:
        try:
            from . import _owner
            authority, _ = _owner(self.ctx)
            _, agent = authority.adopted[session_id]
            task = getattr(agent, "_current_task_id", None)
            return task if isinstance(task, str) and task else None
        except Exception:
            return None

    def _resolve(self, session_id: str) -> tuple[str, Optional[str]]:
        if callable(self._resolve_override):
            return self._resolve_override(session_id)
        with self._lock:
            candidates = list(self._tasks.get(session_id, ()))
        agent_task = self._agent_task(session_id)
        for task in (*candidates, agent_task, session_id):
            if task:
                url, target = _lookup_task(task)
                if url and target:
                    return url, target
        # Never fall back to a process-global CDP URL or arbitrary unowned tab.
        return "", None

    async def _page(self, state: _ViewState, endpoint: str, target_id: Optional[str]):
        if state.page_lock is None:
            state.page_lock = asyncio.Lock()
        async with state.page_lock:
            if not target_id:
                with self._lock:
                    if state.endpoint == endpoint and state.target_id:
                        target_id = state.target_id
                    else:
                        return None
            page = state.page
            swapped = page is not None and (page.endpoint != endpoint or page.target_id != target_id)
            if page is not None and (page.dead or swapped):
                # Target swapped or closed: invalidate any control lease pinned to the old tab!
                old_desktop = None
                old_filled = False
                with self._lock:
                    revoking_control = (
                        swapped and state.control is not None
                        and (state.control.endpoint != endpoint or state.control.target_id != target_id)
                    )
                if revoking_control:
                    if not page.dead:
                        try:
                            _, old_filled = await asyncio.wait_for(page.scan(), timeout=self.expiry_scan_timeout)
                        except Exception:
                            old_filled = True
                    elif not getattr(page, "detached", False) and page.endpoint and page.target_id:
                        try:
                            old_filled = await asyncio.wait_for(
                                self._probe_fenced_target(page.endpoint, page.target_id, None),
                                timeout=self.expiry_scan_timeout,
                            )
                        except Exception:
                            old_filled = True
                with self._lock:
                    if state.control is not None and (
                        state.control.endpoint != endpoint or state.control.target_id != target_id
                    ):
                        state.control = None
                        state.epoch += 1
                        old_desktop, state.desktop = state.desktop, None
                        if old_filled and page.endpoint:
                            state.manual_card_fence = (page.endpoint, page.target_id, page.loader or None)
                    elif (getattr(page, "detached", False) and state.manual_card_fence
                          and state.manual_card_fence[:2] == (page.endpoint, page.target_id)):
                        state.manual_card_fence = None
                _desktop_release(old_desktop)
                state.page = None
                try:
                    await page.stop_cast()
                    await page.close()
                except Exception:
                    pass
                page = None
            if page is None:
                page = self._page_factory(endpoint, target_id)
                try:
                    await page.open()
                except BaseException:
                    try:
                        await page.close()
                    except Exception:
                        pass
                    raise
                state.page = page
            state.endpoint, state.target_id = endpoint, target_id
            return page

    # -- RPC ----------------------------------------------------------------

    def handle(self, params, *, session_id=None) -> dict:
        try:
            if self.closed or not _validate(params, session_id, self.profile):
                return unavailable()
            return self._dispatch(session_id, params)
        except Exception:
            return unavailable()

    def _dispatch(self, session_id: str, params: dict) -> dict:
        action = params["action"]
        viewer = params["viewer"]
        endpoint, target_id = self._resolve(session_id)
        if endpoint and not trusted_cdp_url(endpoint):
            if action == "hand_back":
                return self._hand_back(session_id, viewer, int(params["epoch"]), None, None)
            return unavailable()
        if action == "hand_back":
            return self._hand_back(session_id, viewer, int(params["epoch"]), endpoint or None, target_id)
        now = self._clock()
        expiry_job = None
        with self._lock:
            state = self._state_locked(session_id)
            if self._expire_locked(state, now):
                exp_ep, exp_tid = state.pending_expiry_target or (state.endpoint, state.target_id or "")
                expiry_job = (state.page, exp_ep, exp_tid, state.pending_expiry_desktop)
                state.pending_expiry_desktop = None
        if expiry_job is not None:
            self._run(self._finish_expiry_scan(state, *expiry_job), timeout=self.expiry_scan_timeout + 5.0)
        page = self._run(self._page(state, endpoint, target_id)) if endpoint else None
        if page is None:
            return self._idle(state, viewer, action)
        wallet_fenced = bool(self._fence_status(endpoint))
        if action == "status":
            return self._status(state, page, viewer, endpoint, wallet_fenced)
        if action == "frame":
            raw_wait = _int_value(params.get("wait_ms", _DEFAULT_WAIT_MS))
            wait_ms = max(0, min(_MAX_WAIT_MS, _DEFAULT_WAIT_MS if raw_wait is None else raw_wait))
            return self._frame(state, page, viewer, params.get("last"), wait_ms, endpoint)
        if action == "take":
            return self._take(state, page, viewer, params.get("force", False), endpoint, wallet_fenced)
        return self._control_action(state, page, viewer, params, endpoint)

    def _idle(self, state: _ViewState, viewer: str, action: str) -> dict:
        with self._lock:
            controlling = state.control is not None and state.control.viewer == viewer
            epoch = state.epoch
        if action in ("status", "frame"):
            out = {"ok": True, "state": "idle", "origin": "", "title": "", "can_take_control": False,
                   "controlling": controlling, "epoch": epoch, "width": 0, "height": 0}
            if action == "frame":
                out.update(frame_id=None, jpeg_b64=None, captured_at=None)
            return out
        return {"ok": False, "error": "idle", "state": "idle"}

    def _status(self, state: _ViewState, page, viewer: str, endpoint: str, wallet_fenced: bool) -> dict:
        manual_fenced = self._run(self._maybe_clear_manual_fence(state, page, endpoint))
        info = self._run(page.info())
        with self._lock:
            other_controls = self._other_controls(state, viewer)
            controlling = state.control is not None and state.control.viewer == viewer
            epoch = state.epoch
        if other_controls:
            label = "busy"
        elif wallet_fenced:
            label = "private"
        elif controlling:
            label = "taking"
        elif manual_fenced:
            label = "private"
        else:
            present, _ = self._run(page.scan())
            label = "private" if present else "watching"
        # Wallet Safe Mode blocks takeover (`not wallet_fenced`); manual-card fence & card forms
        # allow the owner to take control (`can_take_control: True`), and busy lets another device force-take.
        return {"ok": True, "state": label, **info, "can_take_control": not wallet_fenced,
                "controlling": controlling, "epoch": epoch}

    def _frame(self, state: _ViewState, page, viewer: str, last, wait_ms: int, endpoint: str) -> dict:
        now = self._clock()
        with self._lock:
            if self._other_controls(state, viewer):
                return {"ok": False, "error": "busy", "state": "busy", "controlling": False}
            # Leases run from the end of this long poll, so a viewer that keeps polling keeps its view.
            poll = wait_ms / 1000.0
            controlling = state.control is not None and state.control.viewer == viewer
            if controlling:
                # The controller is looking: keep control while they watch, expire when they step away.
                state.control.expires = now + poll + self.control_ttl
            else:
                state.watchers[viewer] = now + poll + self.watch_ttl
            start_epoch = state.epoch

        def is_still_controller() -> bool:
            with self._lock:
                return (state.control is not None and state.control.viewer == viewer
                        and state.epoch == start_epoch and state.control.target_id == page.target_id)

        async def capture():
            loop = asyncio.get_running_loop()
            deadline = loop.time() + wait_ms / 1000.0
            while True:
                active_ctrl = is_still_controller()
                with self._lock:
                    if self._other_controls(state, viewer):
                        return None, "busy"
                private = await self._private(state, page, endpoint, active_ctrl)
                if private:
                    with self._lock:
                        has_ctrl = state.control is not None
                    if not has_ctrl:
                        await page.stop_cast()
                    return None, private
                loader = await page.document()
                await page.start_cast()
                frame = await page.wait_frame(last, loader, deadline)
                if frame is None:
                    if page.dead:
                        raise ConnectionError("Tab closed")
                    if page.loader != loader and loop.time() < deadline:
                        continue
                    return None, None
                active_ctrl_after = is_still_controller()
                with self._lock:
                    if self._other_controls(state, viewer):
                        return None, "busy"
                private = await self._private(state, page, endpoint, active_ctrl_after)
                if private:
                    with self._lock:
                        has_ctrl = state.control is not None
                    if not has_ctrl:
                        await page.stop_cast()
                    return None, private
                if page.dead or await page.document() != loader or frame.loader != loader:
                    if page.latest is frame:
                        page.latest = None
                    if loop.time() < deadline:
                        continue
                    return None, None
                return frame, None

        try:
            frame, private = self._run(capture(), timeout=wait_ms / 1000.0 + 30)
        finally:
            ended = self._clock()
            with self._lock:
                if state.control is not None and state.control.viewer == viewer and state.epoch == start_epoch:
                    state.control.expires = ended + self.control_ttl
                elif viewer in state.watchers:
                    state.watchers[viewer] = ended + self.watch_ttl

        if private == "busy":
            return {"ok": False, "error": "busy", "state": "busy", "controlling": False}
        info = self._run(page.info())
        with self._lock:
            now_controlling = (state.control is not None and state.control.viewer == viewer
                               and state.epoch == start_epoch and state.control.target_id == page.target_id)
            cur_epoch = state.epoch
            other_controls = self._other_controls(state, viewer)
        if other_controls:
            return {"ok": False, "error": "busy", "state": "busy", "controlling": False}
        wallet_fenced = bool(self._fence_status(endpoint))
        base = {"ok": True, "origin": info["origin"], "title": info["title"],
                "controlling": False if wallet_fenced else now_controlling,
                "epoch": cur_epoch, "can_take_control": not wallet_fenced}
        if private or wallet_fenced or (controlling and not now_controlling):
            # Never emit a late frame if Safe Mode engaged or control changed mid-poll.
            state_label = "private" if (private or wallet_fenced) else "watching"
            return {**base, "state": state_label, "frame_id": None, "jpeg_b64": None,
                    "width": info["width"], "height": info["height"], "captured_at": None}
        label = "taking" if now_controlling else "watching"
        if frame is None:
            return {**base, "state": label, "frame_id": last, "jpeg_b64": None,
                    "width": info["width"], "height": info["height"], "captured_at": None}
        return {**base, "state": label, "frame_id": frame.id, "jpeg_b64": frame.data,
                "width": frame.width or info["width"], "height": frame.height or info["height"],
                "captured_at": frame.at}

    async def _private(self, state: _ViewState, page, endpoint: str, controlling: bool) -> Optional[str]:
        if self._fence_status(endpoint):
            return "fenced"
        manual_fenced = await self._maybe_clear_manual_fence(state, page, endpoint)
        if not controlling:
            if manual_fenced:
                return "manual_card"
            present, _ = await page.scan()
            if present:
                return "card_inputs"
        return None

    def _has_matching_inflight_locked(self, state: _ViewState, endpoint: str, now: float) -> bool:
        stale = [k for k, call in self._inflight.items() if now - call.started >= _INFLIGHT_STALE]
        for k in stale:
            self._inflight.pop(k, None)
        if not self._inflight:
            return False
        state_tasks = set(self._tasks.get(state.session_id, ()))
        for call in self._inflight.values():
            if (call.session_id == state.session_id or call.owner == state.session_id
                    or (call.task_id and call.task_id in state_tasks)
                    or (call.endpoint and endpoint and _same_endpoint(call.endpoint, endpoint))
                    or (not call.session_id and not call.task_id)):
                return True
        return False

    def _other_active_views(self) -> list["BrowserView"]:
        vlock, vlist = _shared_view_registry()
        with vlock:
            others = [v for v in vlist if v is not self and not v.closed]
        if self._view_registry[1] is not vlist:
            vlock2, vlist2 = self._view_registry
            with vlock2:
                for v in vlist2:
                    if v is not self and not v.closed and v not in others:
                        others.append(v)
        return others

    def _has_endpoint_inflight_locked(self, endpoint: str, now: float) -> bool:
        stale = [k for k, call in self._inflight.items() if now - call.started >= _INFLIGHT_STALE]
        for k in stale:
            self._inflight.pop(k, None)
        if not self._inflight:
            return False
        for call in self._inflight.values():
            if not call.endpoint or not endpoint or _same_endpoint(call.endpoint, endpoint):
                return True
        return False

    def _drain_inflight_for_take(self, state: _ViewState, endpoint: str, drain_deadline: float) -> bool:
        """Drain matching in-flight browser/wallet calls on this view AND any other profile sharing `endpoint`."""
        while True:
            with self._lock:
                if self.closed:
                    return False
                if self._has_matching_inflight_locked(state, endpoint, self._clock()):
                    remaining = drain_deadline - time.monotonic()
                    if remaining <= 0:
                        return False
                    self._inflight_cv.wait(timeout=min(remaining, 0.25))
                    continue
            # Check other profiles sharing `endpoint` without nesting locks.
            blocker = None
            for other in self._other_active_views():
                with other._lock:
                    if not other.closed and other._has_endpoint_inflight_locked(endpoint, other._clock()):
                        blocker = other
                        break
            if blocker is None:
                return True
            remaining = drain_deadline - time.monotonic()
            if remaining <= 0 or self.closed:
                return False
            with blocker._lock:
                if not blocker.closed and blocker._has_endpoint_inflight_locked(endpoint, blocker._clock()):
                    blocker._inflight_cv.wait(timeout=min(remaining, 0.1))

    def _take(self, state: _ViewState, page, viewer: str, force: bool, endpoint: str, wallet_fenced: bool) -> dict:
        with state.op_lock:
            # Publish `taking_in_progress` under `_shared_admission_lock()` so no sibling profile can
            # concurrently admit a new `_inflight` call on `endpoint` while `_take` drains!
            with _shared_admission_lock():
                with self._lock:
                    if state.control is not None and state.control.viewer != viewer and not force:
                        return {"ok": False, "error": "busy", "state": "busy"}
                    if wallet_fenced:
                        return {"ok": False, "error": "private", "state": "private"}
                    state.taking_in_progress = (viewer, endpoint)
            try:
                drain_deadline = time.monotonic() + self.drain_timeout
                if not self._drain_inflight_for_take(state, endpoint, drain_deadline):
                    return {"ok": False, "error": "busy", "state": "busy"}
                # Re-resolve after draining: the admitted browser call may have switched or closed tabs.
                fresh_ep, fresh_tid = self._resolve(state.session_id)
                if not fresh_ep:
                    return {"ok": False, "error": "idle", "state": "idle"}
                if not trusted_cdp_url(fresh_ep):
                    return unavailable()
                if fresh_ep != endpoint or (fresh_tid and fresh_tid != page.target_id) or page.dead:
                    if fresh_ep != endpoint:
                        with _shared_admission_lock():
                            with self._lock:
                                state.taking_in_progress = (viewer, fresh_ep)
                        if not self._drain_inflight_for_take(state, fresh_ep, drain_deadline):
                            return {"ok": False, "error": "busy", "state": "busy"}
                    endpoint = fresh_ep
                    page = self._run(self._page(state, fresh_ep, fresh_tid))
                    if page is None:
                        return {"ok": False, "error": "idle", "state": "idle"}
                if self._fence_status(endpoint):
                    return {"ok": False, "error": "private", "state": "private"}
                now = self._clock()
                with self._lock:
                    if state.control is not None and state.control.viewer != viewer and not force:
                        return {"ok": False, "error": "busy", "state": "busy"}
                    previous, state.desktop = state.desktop, None
                    state.epoch += 1
                    epoch = state.epoch
                    state.control = _Lease(viewer, now + self.control_ttl, endpoint=endpoint, target_id=page.target_id)
                    state.watchers.pop(viewer, None)
                _desktop_release(previous)
                held = _desktop_acquire(viewer, profile_key=self._profile_key())
                with self._lock:
                    if state.control is not None and state.control.viewer == viewer and state.epoch == epoch:
                        state.desktop = held
                        held = None
                _desktop_release(held)
                info = self._run(page.info())
                return {"ok": True, "state": "taking", "can_take_control": True, "controlling": True, "epoch": epoch, **info}
            finally:
                with self._lock:
                    state.taking_in_progress = None

    def _check_control_locked(self, state: _ViewState, viewer: str, epoch: int,
                              endpoint: Optional[str] = None, target_id: Optional[str] = None) -> Optional[dict]:
        if epoch != state.epoch:
            return {"ok": False, "error": "stale_epoch"}
        if state.control is None or state.control.viewer != viewer:
            return {"ok": False, "error": "not_controlling"}
        if endpoint is not None and state.control.endpoint and state.control.endpoint != endpoint:
            return {"ok": False, "error": "not_controlling"}
        if target_id is not None and state.control.target_id and state.control.target_id != target_id:
            return {"ok": False, "error": "not_controlling"}
        return None

    def _control_action(self, state: _ViewState, page, viewer: str, params: dict, endpoint: str) -> dict:
        action = params["action"]
        epoch = int(params["epoch"])
        with state.op_lock:
            now = self._clock()
            with self._lock:
                refused = self._check_control_locked(state, viewer, epoch, endpoint=endpoint, target_id=page.target_id)
                if refused:
                    return refused
                desktop_held = state.desktop
                state.control.expires = now + self.control_ttl
            if desktop_held is not None and not _desktop_still_held(desktop_held):
                revoked_target = None
                with self._lock:
                    if state.control is not None and state.control.viewer == viewer and state.epoch == epoch:
                        leased = state.control
                        state.control = None
                        state.epoch += 1
                        state.desktop = None
                        state.pending_expiry_scan = True
                        revoked_target = (leased.endpoint or state.endpoint, leased.target_id or state.target_id or "")
                        state.pending_expiry_target = revoked_target
                        page.latest = None
                        if hasattr(page, "cast_count"):
                            page.cast_count = 0
                        if state.page is not None:
                            state.page.latest = None
                            if hasattr(state.page, "cast_count"):
                                state.page.cast_count = 0
                if revoked_target is not None:
                    self._run(
                        self._finish_expiry_scan(state, page, revoked_target[0], revoked_target[1], None),
                        timeout=self.expiry_scan_timeout + 5.0,
                    )
                return {"ok": False, "error": "not_controlling"}
            if action == "input":
                kind = params["kind"]
                if kind == "tap":
                    self._run(page.tap(params["x"], params["y"]))
                elif kind == "scroll":
                    self._run(page.scroll(params["x"], params["y"], params.get("dx", 0), params.get("dy", 0)))
                elif kind == "text":
                    self._run(page.text(params["text"]))
                else:
                    self._run(page.key(params["key"]))
            else:
                self._run(page.back() if action == "back" else page.reload(), timeout=30)
            info = self._run(page.info())
            return {"ok": True, "state": "taking", "can_take_control": True, "controlling": True, "epoch": epoch, **info}

    def _hand_back(self, session_id: str, viewer: str, epoch: int, endpoint: Optional[str], target_id) -> dict:
        now = self._clock()
        expiry_job = None
        with self._lock:
            state = self._state_locked(session_id)
            if self._expire_locked(state, now):
                exp_ep, exp_tid = state.pending_expiry_target or (state.endpoint, state.target_id or "")
                expiry_job = (state.page, exp_ep, exp_tid, state.pending_expiry_desktop)
                state.pending_expiry_desktop = None
        if expiry_job is not None:
            self._run(self._finish_expiry_scan(state, *expiry_job), timeout=self.expiry_scan_timeout + 5.0)
        with state.op_lock:
            with self._lock:
                refused = self._check_control_locked(state, viewer, epoch)
                # Always prefer the exact tab leased during takeover over a newly resolved target.
                pinned_endpoint = (state.control.endpoint if state.control and state.control.endpoint else None) or endpoint or state.endpoint
                pinned_target = (state.control.target_id if state.control and state.control.target_id else None) or target_id or state.target_id
            if refused:
                return refused
            card_live = False
            origin = ""
            title = ""
            width = 0
            height = 0
            page = None
            if pinned_endpoint and pinned_target:
                try:
                    page = self._run(self._page(state, pinned_endpoint, pinned_target))
                except Exception:
                    page = None
            if page is not None:
                # Check while the human still holds control so the agent cannot act in between.
                try:
                    _, filled = self._run(page.scan())
                except Exception:
                    filled = True
                if filled:
                    card_live = True
                    with self._lock:
                        state.manual_card_fence = (pinned_endpoint, page.target_id, page.loader or None)
                else:
                    # Clean document: clear any earlier manual-card fence on this tab.
                    with self._lock:
                        if state.manual_card_fence and state.manual_card_fence[:2] == (pinned_endpoint, page.target_id):
                            state.manual_card_fence = None
                try:
                    info = self._run(page.info())
                    origin, title, width, height = info["origin"], info["title"], info["width"], info["height"]
                except Exception:
                    pass
            elif pinned_endpoint and pinned_target:
                # Probe the pinned tab directly; only clear if confirmed closed/clean, else fail closed.
                try:
                    still_fenced = self._run(self._probe_fenced_target(pinned_endpoint, pinned_target, None),
                                             timeout=self.expiry_scan_timeout + 3.0)
                except Exception:
                    still_fenced = True
                if still_fenced:
                    card_live = True
                    with self._lock:
                        state.manual_card_fence = (pinned_endpoint, pinned_target, None)
                else:
                    with self._lock:
                        if state.manual_card_fence and state.manual_card_fence[:2] == (pinned_endpoint, pinned_target):
                            state.manual_card_fence = None
            with self._lock:
                desktop = None
                if state.control is not None and state.control.viewer == viewer and state.epoch == epoch:
                    state.control = None
                    state.epoch += 1
                    desktop, state.desktop = state.desktop, None
                    state.watchers[viewer] = self._clock() + self.watch_ttl
                    # Never serve a controller-era cached frame to passive viewers after hand-back.
                    if page is not None:
                        page.latest = None
                        if hasattr(page, "cast_count"):
                            page.cast_count = 0
                    if state.page is not None:
                        state.page.latest = None
                        if hasattr(state.page, "cast_count"):
                            state.page.cast_count = 0
                new_epoch = state.epoch
            _desktop_release(desktop)
            wallet_fenced = bool(pinned_endpoint and self._fence_status(pinned_endpoint))
            next_state = "private" if (card_live or wallet_fenced) else "watching"
            return {
                "ok": True, "state": next_state, "origin": origin, "title": title,
                "can_take_control": not wallet_fenced, "controlling": False, "epoch": new_epoch,
                "width": width, "height": height, "handed_back_at": time.time(), "card_live": card_live,
            }

    # -- agent fence --------------------------------------------------------

    def _snapshot_fences_locked(self):
        fences = []
        for state in self._states.values():
            if state.control is not None or state.pending_expiry_scan or state.taking_in_progress is not None:
                ep = (state.taking_in_progress[1] if state.taking_in_progress is not None
                      else (state.control.endpoint if state.control and state.control.endpoint else state.endpoint))
                fences.append(("control", state, state.session_id, ep,
                               set(self._tasks.get(state.session_id, ()))))
            elif state.manual_card_fence is not None:
                fences.append(("manual", state, state.session_id, state.manual_card_fence[0],
                               set(self._tasks.get(state.session_id, ()))))
        return fences

    def release_retired_tunnel_fences(self, session_id: str, task_id: str = "") -> None:
        """Clear a manual-card fence ONLY when its pinned Mac Chromium process has been positively
        confirmed exited/stopped (NEVER on a transient network drop where the tab may still be open)."""
        try:
            from .mac_browser import is_confirmed_dead_tunnel_url
        except Exception:
            return
        owner = self._owner_of(session_id) if session_id else ""
        with self._lock:
            if self.closed:
                return
            for state in self._states.values():
                if state.manual_card_fence is None:
                    continue
                tasks = set(self._tasks.get(state.session_id, ()))
                matches = (
                    (session_id and (session_id == state.session_id or owner == state.session_id))
                    or (task_id and task_id in tasks)
                )
                if matches and is_confirmed_dead_tunnel_url(state.manual_card_fence[0]):
                    state.manual_card_fence = None

    def is_session_fenced(self, session_id: str, task_id: str = "") -> bool:
        """True when this session/task currently has an active human control lease or a manual-card
        fence on a live browser (returns False for a manual-card fence whose Mac tunnel is currently
        offline so the conversation can fall back to the clean server browser while keeping the Mac
        Chromium process fenced if it reconnects)."""
        try:
            from .mac_browser import current_url_for_tunnel_process, is_retired_tunnel_url
        except Exception:
            is_retired_tunnel_url = lambda _u: False
            current_url_for_tunnel_process = lambda _u: ""
        owner = self._owner_of(session_id) if session_id else ""
        with self._lock:
            if self.closed:
                return False
            for kind, _state, fenced_session, ep, tasks in self._snapshot_fences_locked():
                if (session_id and (session_id == fenced_session or owner == fenced_session)) or (task_id and task_id in tasks):
                    if kind == "manual" and ep and is_retired_tunnel_url(ep) and not current_url_for_tunnel_process(ep):
                        continue
                    return True
            return False

    def _cross_profile_endpoint_block(self, endpoint: str, *, browser: bool, wallet_for_control: bool,
                                      wallet_for_manual: bool) -> Optional[dict]:
        """Check whether ANY other profile holds Take Control, manual-card, or Card-Live Safe Mode on `endpoint`."""
        try:
            from .mac_browser import is_tunnel_cdp_url
        except Exception:
            is_tunnel_cdp_url = lambda _u: False
        # Cross-profile Card-Live Safe Mode (covers cases where wallet_browser hook ran before prepare_for_tool).
        if browser and endpoint and self._fence_status(endpoint):
            return {
                "action": "block",
                "message": json.dumps({
                    "error": "card_live_safe_mode",
                    "next": (
                        "Payment details are live in this browser. Ordinary browser_* tools are paused; "
                        "use hermie_wallet observe, interact, submit, settle, or close until checkout finishes."
                    ),
                }),
            }
        others = self._other_active_views()
        for other in others:
            with other._lock:
                fences = other._snapshot_fences_locked()
            for kind, fenced_state, _fenced_session, fenced_ep, _tasks in fences:
                if endpoint:
                    if not fenced_ep or not _same_endpoint(fenced_ep, endpoint):
                        continue
                else:
                    # Caller endpoint unresolved (e.g. new server-fallback task): fail closed if another
                    # profile holds a fence on an unresolved or non-isolated (non-Mac-tunnel) endpoint.
                    if fenced_ep and is_tunnel_cdp_url(fenced_ep):
                        continue
                if kind == "control" and (browser or wallet_for_control):
                    return {"action": "block", "message": _HUMAN_HAS_CONTROL}
                if kind == "manual" and (browser or wallet_for_manual):
                    still_fenced = other._run(
                        other._maybe_clear_manual_fence(fenced_state),
                        timeout=other.expiry_scan_timeout + 3.0,
                    )
                    if still_fenced:
                        return {"action": "block", "message": _MANUAL_CARD_LIVE}
        return None

    def pre_tool_call(self, tool_name="", args=None, task_id="", session_id="", tool_call_id="", **kwargs):
        try:
            if self.closed or not isinstance(tool_name, str):
                return None
            browser = tool_name.startswith("browser_")
            wallet_action = args.get("action") if isinstance(args, dict) else None
            wallet_for_control = tool_name == "hermie_wallet" and wallet_action not in _WALLET_OFFLINE_ACTIONS
            wallet_for_manual = tool_name == "hermie_wallet" and wallet_action not in _WALLET_MANUAL_CARD_ALLOWED
            if not browser and not wallet_for_control and not wallet_for_manual:
                return None
            owner = self._owner_of(session_id) if session_id else ""
            if task_id and isinstance(task_id, str):
                self._remember_task(owner or session_id, task_id)
                if session_id and owner != session_id:
                    self._remember_task(session_id, task_id)
            now = self._clock()
            expiry_jobs = []
            with self._lock:
                for state in self._states.values():
                    if self._expire_locked(state, now):
                        exp_ep, exp_tid = state.pending_expiry_target or (state.endpoint, state.target_id or "")
                        expiry_jobs.append((state, state.page, exp_ep, exp_tid, state.pending_expiry_desktop))
                        state.pending_expiry_desktop = None
                fences = self._snapshot_fences_locked()
            for job in expiry_jobs:
                # Scan synchronously before deciding whether to let the agent's browser call run!
                self._run(self._finish_expiry_scan(*job), timeout=self.expiry_scan_timeout + 5.0)
            if expiry_jobs:
                with self._lock:
                    fences = self._snapshot_fences_locked()
            caller_endpoint = None
            def _resolve_caller_endpoint() -> str:
                override = _live_cdp_override_for_fence()
                if override:
                    return override
                return _lookup_task(task_id)[0] if task_id else ""

            try:
                from .mac_browser import current_url_for_tunnel_process, is_retired_tunnel_url, is_tunnel_cdp_url
            except Exception:
                is_retired_tunnel_url = lambda _u: False
                current_url_for_tunnel_process = lambda _u: ""
                is_tunnel_cdp_url = lambda _u: False

            for kind, fenced_state, fenced_session, endpoint, tasks in fences:
                if kind == "control" and not (browser or wallet_for_control):
                    continue
                if kind == "manual" and not (browser or wallet_for_manual):
                    continue
                if caller_endpoint is None:
                    caller_endpoint = _resolve_caller_endpoint()
                matches_caller = (not session_id or session_id == fenced_session or owner == fenced_session
                                  or (task_id and task_id in tasks))
                if kind == "manual" and endpoint and is_retired_tunnel_url(endpoint):
                    # A manual-card fence pinned to a currently-offline Mac tunnel stays armed for that
                    # Mac Chromium process (if it reconnects under a new URL, `_same_endpoint` matches!),
                    # while allowing fallback to the separate clean server browser meanwhile.
                    live_same = current_url_for_tunnel_process(endpoint)
                    if not live_same and (not caller_endpoint or not _same_endpoint(caller_endpoint, endpoint)):
                        continue
                if not matches_caller:
                    # Fail closed when caller's browser endpoint is unresolved or matches the fenced browser/process.
                    matches_caller = (not caller_endpoint or not endpoint or _same_endpoint(caller_endpoint, endpoint))
                if not matches_caller:
                    continue
                if kind == "manual":
                    # Re-probe the pinned tab right now so closing/navigating away unblocks immediately.
                    still_fenced = self._run(self._maybe_clear_manual_fence(fenced_state),
                                             timeout=self.expiry_scan_timeout + 3.0)
                    if not still_fenced:
                        continue
                    return {"action": "block", "message": _MANUAL_CARD_LIVE}
                return {"action": "block", "message": _HUMAN_HAS_CONTROL}
            if caller_endpoint is None:
                caller_endpoint = _resolve_caller_endpoint()
            cross_block = self._cross_profile_endpoint_block(
                caller_endpoint, browser=browser, wallet_for_control=wallet_for_control,
                wallet_for_manual=wallet_for_manual,
            )
            if cross_block is not None:
                return cross_block
            # Admitted: atomically re-check BOTH local and cross-profile Take Control fences and
            # record `_inflight` under `_shared_admission_lock()` so a sibling `_take` cannot race!
            if (browser or wallet_for_control) and isinstance(tool_call_id, str) and tool_call_id:
                key = (session_id or "", tool_call_id)
                with _shared_admission_lock():
                    for other in self._other_active_views():
                        with other._lock:
                            other_fences = other._snapshot_fences_locked()
                        for kind, _, _fs, fenced_ep, _ts in other_fences:
                            if kind != "control":
                                continue
                            if caller_endpoint:
                                if fenced_ep and _same_endpoint(fenced_ep, caller_endpoint):
                                    return {"action": "block", "message": _HUMAN_HAS_CONTROL}
                            elif not fenced_ep or not is_tunnel_cdp_url(fenced_ep):
                                return {"action": "block", "message": _HUMAN_HAS_CONTROL}
                    with self._lock:
                        for kind, _, fenced_session, endpoint, tasks in self._snapshot_fences_locked():
                            if kind != "control":
                                continue
                            if (not session_id or session_id == fenced_session or owner == fenced_session
                                    or (task_id and task_id in tasks)
                                    or not caller_endpoint or not endpoint or _same_endpoint(caller_endpoint, endpoint)):
                                return {"action": "block", "message": _HUMAN_HAS_CONTROL}
                        self._inflight[key] = _InFlightCall(
                            key=key,
                            session_id=session_id or "",
                            owner=owner or session_id or "",
                            task_id=task_id if isinstance(task_id, str) else "",
                            tool_name=tool_name,
                            endpoint=caller_endpoint or "",
                            started=self._clock(),
                        )
            return None
        except Exception:
            # Fail closed while any person holds control or manual card data is fenced.
            with self._lock:
                for state in self._states.values():
                    if state.control is not None or state.pending_expiry_scan or state.taking_in_progress is not None:
                        return {"action": "block", "message": _HUMAN_HAS_CONTROL}
                    if state.manual_card_fence is not None:
                        return {"action": "block", "message": _MANUAL_CARD_LIVE}
            return None

    def post_tool_call(self, tool_name="", session_id="", tool_call_id="", **kwargs):
        if not isinstance(tool_call_id, str) or not tool_call_id:
            return None
        with self._lock:
            removed = self._inflight.pop((session_id or "", tool_call_id), None)
            if removed is None:
                for key in [k for k in self._inflight if k[1] == tool_call_id]:
                    self._inflight.pop(key, None)
                    removed = True
            if removed is not None:
                self._inflight_cv.notify_all()
        return None
