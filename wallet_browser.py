"""In-process Hermie wallet & Two-Phase Checkout tool for Hermes 4c485e3e.

Replaces the prior dead-ended `private_page` blind-fill adapter with:
- Phase 1 (Browse & Quote): `list` and `fill_shipping` (no extra modal; supports photos,
  bare/heuristic checkout inputs, and multiple steps per turn).
- Phase 2 (One Approval in Chat): `propose` records a pending PurchaseGrant in the durable
  SQLite PurchaseLedger bound to exact HTTPS origin, pinned per-item versions, max total
  and currency. The owner's single tap on Place Order authorizes it via plugin RPC.
- Phase 3 (Card-Live Safe Mode): `fill_payment` fills over CDP across main document AND
  cross-origin PCI payment iframes using the authorized grant (no second modal; prompts
  one-time unstored CVC only if a site requires it). `observe`, `interact`, `submit`
  (write-ahead SQLite claim before click) and `settle` let the agent inspect real review,
  confirmation, decline and order-history screens without leaking PAN or CVC.
"""
from __future__ import annotations

import asyncio
import json
import os
import re
import sys
import threading
import time
from dataclasses import dataclass, field
from pathlib import Path
from uuid import UUID, uuid4

from .checkout import CDPCheckoutDriver, CheckoutPage, TargetClosed, normalize_https_origin, trusted_cdp_url

_UNAVAILABLE = {"error": "unavailable", "next": "Wallet or browser checkout is unavailable right now."}
_INVALID = {"error": "invalid", "next": "Check the saved choices and arguments."}

_SCHEMA = {
    "name": "hermie_wallet",
    "description": (
        "Use saved cards and shipping addresses for checkout in Hermie Chats and Bot Chats without exposing raw secrets. "
        "Attaches to the agent's existing browser tab (preserving sign-in cookies and cart) or opens a URL with navigate. "
        "Actions: list (masked cards, addresses, defaults and per-item versions); "
        "navigate (open an HTTPS merchant URL in the checkout tab and observe its controls); "
        "fill_shipping (fill shipping/contact on the current HTTPS checkout page using address_id — no user modal); "
        "propose (create a pending checkout proposal bound to the current HTTPS origin, items, delivery, terms, "
        "card_id, address_id, total_cents and currency so the user approves once in chat); "
        "fill_payment (fill the approved card into the current page or cross-origin payment iframe using grant_id); "
        "observe (safe sanitized page text and indexed controls including buttons, dropdowns and non-card text inputs); "
        "interact (click/toggle/select/type on a safe control ref — e.g. sign-in, 2FA/OTP codes, promo codes, "
        "delivery notes or terms checkboxes; typing into payment/card fields is blocked); "
        "submit (atomically claim the single-use grant and click the final Place Order control ref); "
        "settle (record confirmed/declined/changed/uncertain for grant_id after inspecting the real post-submit page or order history); "
        "close (close the checkout tab and release Card-Live Safe Mode). "
        "Use explicit choices first, otherwise defaults. Never ask for card numbers or CVC in chat, and never retry an uncertain order."
    ),
    "parameters": {
        "type": "object",
        "additionalProperties": False,
        "required": ["action"],
        "properties": {
            "action": {
                "type": "string",
                "enum": ["list", "navigate", "fill_shipping", "propose", "fill_payment", "observe", "interact", "submit", "settle", "close"],
            },
            "url": {"type": "string"},
            "address_id": {"type": "string"},
            "card_id": {"type": "string"},
            "grant_id": {"type": "string"},
            "items": {"type": "string"},
            "delivery": {"type": "string"},
            "terms": {"type": "string"},
            "total_cents": {"type": "integer"},
            "currency": {"type": "string"},
            "note": {"type": "string"},
            "supersedes_id": {"type": "string"},
            "ref": {"type": "string"},
            "interaction": {"type": "string", "enum": ["click", "toggle", "select", "type"]},
            "value": {"type": "string"},
            "status": {"type": "string", "enum": ["confirmed", "declined", "changed", "uncertain"]},
            "order_ref": {"type": "string"},
            "reason": {"type": "string"},
        },
    },
}


def _require(condition):
    if not condition:
        raise ValueError()


def _enabled(ctx):
    policy = ctx.get_config("wallet")
    if policy is True:
        return True
    if not isinstance(policy, dict) or policy.get("enabled") is not True:
        return False
    if "profile" in policy and policy["profile"] != ctx.profile_name:
        return False
    for flag in ("single_operator", "trusted_https"):
        if flag in policy and policy[flag] is not True:
            return False
    return True


def _uuid(value):
    return isinstance(value, str) and len(value) == 36 and str(UUID(value)) == value


def _hidden_context(payload):
    """Allow ordinary visible turns, Hermie checkout change turns, AND Hermie action/status turns."""
    if "display_v1" not in payload:
        return None
    _require(payload["display_v1"] == {"kind": "hidden"})
    text = payload.get("text") or ""
    first = text.split("\n", 1)[0]
    if re.fullmatch(r"Hermie checkout change (selection|[0-9a-f]{12})", first):
        parts = text.split("\n", 2)
        _require(len(parts) == 3 and len(parts[1]) <= 512)
        pairs = json.loads(parts[1], object_pairs_hook=tuple)
        _require(isinstance(pairs, tuple) and len(pairs) in (3, 4))
        choice = dict(pairs)
        _require(len(choice) == len(pairs)
                 and choice.keys() in ({"id", "kind", "revision"}, {"id", "kind", "revision", "version"})
                 and choice["kind"] in ("card", "address")
                 and _uuid(choice["id"]) and _uuid(choice["revision"]))
        if "version" in choice:
            _require(isinstance(choice["version"], str) and bool(re.fullmatch(r"[0-9a-f]{16}", choice["version"])))
        return {"kind": "change", "choice": choice}
    match = re.fullmatch(r"Hermie (action|status) [0-9a-f]{12}", first)
    if match:
        lines = [line for line in text.split("\n")[1:] if line.startswith("{")]
        if not lines and match[1] == "status":
            return {"kind": "status"}
        _require(len(lines) == 1)
        pairs = json.loads(lines[0], object_pairs_hook=tuple)
        content = dict(pairs)
        _require(len(content) == len(pairs))
        proposal_id = content.get("proposal_id", "")
        _require(isinstance(proposal_id, str))
        return {"kind": match[1], "proposal_id": proposal_id}
    raise ValueError("Unsupported hidden turn")


def _turn(ctx, session_id, task_id):
    """Verify the active owner-bound Hermie session and execution without needless friction."""
    from . import _owner, _Turn
    from approval.context import (_approval_session_id, _approval_session_key, _approval_tool_call_id,
                                  _approval_turn_id)
    from gateway.session_context import _SESSION_TURN_EVENT, bound_session_key
    from gateway.session_display import admission_submission
    from gateway.session_ingress import viewer_turn
    from gateway.session_local_migration import canonical_bot_chat
    from gateway.session_plugin_rpc import _find_live
    from tools.context import is_interrupted

    event = _SESSION_TURN_EVENT.get()
    client = ctx.turn_client()
    turn_id = _approval_turn_id.get()
    # Note: media_urls IS allowed (e.g., user attached a photo of a book to order).
    # Other attached viewers on the owner's account no longer block Hermie checkout.
    _require(_enabled(ctx) and session_id and task_id and task_id != "default"
             and _approval_session_id.get() == session_id and turn_id and _approval_tool_call_id.get()
             and not ctx.fork_origin() and not ctx.in_delegated_child(include_subprocesses=True)
             and client and client.get("name") == "hermie" and "wallet-1" in client.get("version", "").split("+")
             and not is_interrupted()
             and not event.internal and not event.turn_origin() and event.user_id != ""
             and event.source.platform.value == "local" and not event.source.is_bot and event.message_id)
    authority, profile = _owner(ctx)
    owner_id, live = _find_live(session_id)
    _require(viewer_turn.get() is live and authority.sessions.get(owner_id) is live
             and owner_id == event.source.chat_id and live.source is event.source
             and live.route and live.route == bound_session_key() == _approval_session_key.get()
             and (canonical_bot_chat(authority.persistence, owner_id)
                  or (profile == "default" and ctx.session_source() in ("gui", "cli", "tui"))))
    row = authority.persistence.admissions.get(admission_id=event.message_id)
    _require(row.status == "started" and row.target_session_id == owner_id and row.principal_id
             and row.request_id and row.request_id == admission_submission(event).get("submission_id")
             and row.payload.keys() <= {"text", "surface_v1", "cli_turn_v1", "display_v1", "attachments_v1"}
             and row.payload["text"].strip()
             and row.payload["surface_v1"] == {"client": client}
             and row.payload.get("cli_turn_v1", {}).keys() <= {"clarify_batch"})
    hidden = _hidden_context(row.payload)
    with live.event_stream.lock:
        generation, agent = authority.adopted[owner_id]
        stamp = live.event_stream.execution
        _require(generation and generation == row.generation == authority.executing.get(owner_id)
                 == stamp.get("execution_generation") and stamp.get("admission_id") == event.message_id
                 and stamp.get("authority_epoch") == authority.epoch == row.owner_epoch
                 and agent.session_id == session_id and agent._current_turn_id == turn_id
                 and agent._current_task_id == task_id and agent.model and not agent.is_interrupted)
        # Do not require an active WebSocket subscriber during execution: once the owner's
        # Hermie admission and SQLite grant are recorded, checkout must survive stepping away
        # or iOS backgrounding the app mid-turn.
        return _Turn(row.request_id, profile, None, event, authority, live, agent,
                     agent.model, generation, authority.epoch), hidden, owner_id


def _masked(snapshot):
    _require(isinstance(snapshot, dict) and snapshot.keys() == {"revision", "items"}
             and _uuid(snapshot["revision"]) and isinstance(snapshot["items"], list) and len(snapshot["items"]) <= 128)
    seen = set()
    for item in snapshot["items"]:
        _require(isinstance(item, dict)
                 and item.keys() == {"id", "kind", "label", "summary", "isDefault", "version"}
                 and _uuid(item["id"]) and item["id"] not in seen and type(item["isDefault"]) is bool
                 and item["kind"] in ("card", "address")
                 and isinstance(item["version"], str) and re.fullmatch(r"[0-9a-f]{16}", item["version"]))
        seen.add(item["id"])
        for field in ("label", "summary"):
            value = item[field]
            _require(isinstance(value, str) and 0 < len(value) <= 64 and value.isprintable()
                     and sum(c.isdigit() for c in value) < 12)
        if item["kind"] == "card":
            _require(re.fullmatch(r"(?:Visa|Mastercard|Amex|Discover|Card) [0-9]{4}", item["summary"]))
    return snapshot


def _loopback_cdp_url() -> str:
    raw = (os.environ.get("HERMIE_CHECKOUT_CDP_URL") or "").strip()
    if not raw:
        return ""
    return raw if trusted_cdp_url(raw) else ""


def _resolve_browser_session(task_id: str) -> tuple[str, str | None]:
    """Resolve (loopback CDP WebSocket URL, optional driven target_id) for this task."""
    try:
        from browser.supervisor import SUPERVISOR_REGISTRY
        sup = SUPERVISOR_REGISTRY.get(task_id)
        cdp_url = str(getattr(sup, "cdp_url", "") or "") if sup else ""
        if cdp_url:
            if not trusted_cdp_url(cdp_url):
                return "", None
            tid = str(getattr(sup, "_driven_target_id", "") or getattr(sup, "target_id", "") or "").strip() or None
            return cdp_url, tid
    except Exception:
        pass
    try:
        from browser.session import session_for_task
        session = session_for_task(task_id) or {}
        cdp_url = str(session.get("cdp_url") or "")
        if cdp_url:
            if not trusted_cdp_url(cdp_url):
                return "", None
            tid = str(
                session.get("_driven_target_id")
                or session.get("target_id")
                or session.get("page_target_id")
                or ""
            ).strip() or None
            return cdp_url, tid
    except Exception:
        pass
    try:
        from browser.session_cdp import live_cdp_override
        from .mac_browser import is_active_tunnel_url
        live = str(live_cdp_override() or "").strip()
        if live and is_active_tunnel_url(live) and trusted_cdp_url(live):
            return live, None
    except Exception:
        pass
    return _loopback_cdp_url(), None


def _resolve_cdp_url(task_id: str) -> str:
    """Resolve the live browser CDP WebSocket URL for this task."""
    return _resolve_browser_session(task_id)[0]


@dataclass
class _Checkout:
    # One active checkout target per conversation. Never replace a
    # tainted tab until the browser proves card inputs left or it closed.
    lock: threading.Lock = field(default_factory=threading.Lock)
    page: CheckoutPage = field(default_factory=CheckoutPage)
    owner_id: str = ""
    session_ids: set[str] = field(default_factory=set)
    task_ids: set[str] = field(default_factory=set)
    proposal: str | None = None
    submitted: str | None = None
    fenced: bool = False


# Live checkout scopes of every registered wallet across profiles, shared via the default
# authority so separately loaded per-profile plugin modules honor Card-Live Safe Mode together.
_FENCE_LOCK = threading.Lock()
_FENCE_REGISTRIES: list[tuple[str, dict, threading.Lock, threading.Event]] = []


def _shared_fence_registry() -> tuple[threading.Lock, list[tuple[str, dict, threading.Lock, threading.Event]]]:
    try:
        from .mac_browser import _shared_state
        st = _shared_state()
        return (st.fences_lock, st.wallet_fences)
    except Exception:
        pass
    return (_FENCE_LOCK, _FENCE_REGISTRIES)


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


def _all_fence_registries() -> list[tuple[str, dict, threading.Lock, threading.Event]]:
    flock, flist = _shared_fence_registry()
    with flock:
        registries = list(flist)
    if flist is not _FENCE_REGISTRIES:
        with _FENCE_LOCK:
            for r in _FENCE_REGISTRIES:
                if r not in registries:
                    registries.append(r)
    return registries


def is_endpoint_fenced(endpoint: str) -> bool:
    """True while any checkout scope (in this or any other profile) keeps Card-Live Safe Mode on
    this browser endpoint/process (or on an endpoint not resolved yet, which could be the same browser)."""
    for _, scopes, lock, closed in _all_fence_registries():
        if closed.is_set():
            continue
        with lock:
            for scope in scopes.values():
                if scope.fenced and (not scope.page.endpoint or not endpoint or _same_endpoint(scope.page.endpoint, endpoint)):
                    return True
    return False


def mark_endpoint_fenced(endpoint: str, *, profile, owner_id, session_id="", target_id=None,
                         context=None, document=None) -> bool:
    """Engage Card-Live Safe Mode for a conversation's tab after a person typed card data into it.
    The wallet releases it as usual: a verified fresh document without card fields, or close.
    Returns False when no wallet checkout is registered for this profile."""
    if not isinstance(endpoint, str) or not trusted_cdp_url(endpoint) or not owner_id:
        return False
    registry = next((r for r in _all_fence_registries() if r[0] == profile and not r[3].is_set()), None)
    if registry is None:
        return False
    _, scopes, lock, _ = registry
    with lock:
        scope = scopes.setdefault((profile, owner_id), _Checkout(owner_id=owner_id))
        scope.owner_id = owner_id
        if session_id:
            if len(scope.session_ids) >= 32:
                scope.session_ids.clear()
            scope.session_ids.add(session_id)
        if not scope.fenced and (not scope.page.target_id or scope.page.target_id != target_id
                                 or scope.page.endpoint != endpoint):
            # Pin the tab that now holds card data; a fresh page never inherits another tab's state.
            scope.page = CheckoutPage(endpoint=endpoint, target_id=target_id or None, context=context or "")
        if not scope.fenced:
            scope.page.tainted_document = document or "hermie-browser-takeover"
        scope.fenced = True
    return True


def _notify_push_wait(ctx, kind: str, request_id: str, session_id: str, *, waiting: bool) -> None:
    """Signal hermes-bot-push (if loaded in this process) when a live prompt actually begins/ends."""
    try:
        mod = sys.modules.get("hermes_bot_push._shared_state")
        fn = getattr(mod, "notify_wait", None) if mod is not None else None
        owner_home = getattr(getattr(ctx, "_manager", None), "owner_home", None)
        if callable(fn) and owner_home and session_id:
            fn(str(Path(owner_home).resolve()), kind, request_id, session_id, waiting)
    except Exception:
        pass


def register_wallet_browser(
    ctx,
    wallet_snapshot,
    wallet_fill,
    *,
    ledger_factory=None,
    driver_factory=None,
    request_cvc=None,
):
    """Register the unified hermie_wallet + checkout tool in-process."""
    if (getattr(ctx, "plugin_id", None) != "hermie-device" or not callable(wallet_snapshot)
            or not callable(wallet_fill) or not all(callable(getattr(ctx, name, None)) for name in
                ("register_tool", "register_hook", "on_unload", "get_config", "turn_client", "in_delegated_child", "fork_origin"))):
        return
    try:
        if not _enabled(ctx):
            return
    except Exception:
        return

    closed = threading.Event()
    scopes: dict[tuple[str, str], _Checkout] = {}
    lock = threading.Lock()

    def _pre_tool_call_fence(tool_name="", args=None, task_id="", session_id="", **kwargs):
        """Block ordinary browser tools on the same conversation, unresolved browser, or shared browser while payment secrets are live."""
        if closed.is_set() or not isinstance(tool_name, str) or not tool_name.startswith("browser_"):
            return None
        with lock:
            fenced_scopes = [
                (scope.owner_id, set(scope.session_ids), set(scope.task_ids), scope.page.endpoint)
                for scope in scopes.values()
                if scope.fenced
            ]
        caller_endpoint = _resolve_cdp_url(task_id) if task_id else ""
        if caller_endpoint:
            if is_endpoint_fenced(caller_endpoint):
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
        else:
            # Unresolved caller endpoint: fail closed if any cross-profile checkout is fenced on a
            # non-isolated (unresolved or non-tunnel server) browser.
            try:
                from .mac_browser import is_tunnel_cdp_url
            except Exception:
                is_tunnel_cdp_url = lambda _u: False
            for other_profile, other_scopes, other_lock, other_closed in _all_fence_registries():
                if other_closed.is_set() or other_scopes is scopes or other_profile == ctx.profile_name:
                    continue
                with other_lock:
                    if any(s.fenced and (not s.page.endpoint or not is_tunnel_cdp_url(s.page.endpoint)) for s in other_scopes.values()):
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
        if not fenced_scopes:
            return None
        try:
            from .mac_browser import current_url_for_tunnel_process, is_retired_tunnel_url
        except Exception:
            is_retired_tunnel_url = lambda _u: False
            current_url_for_tunnel_process = lambda _u: ""
        blocked = False
        for owner_id, sids, tids, endpoint in fenced_scopes:
            # If the fenced checkout tab lives on a currently-offline Mac Chromium process, keep
            # `scope.fenced` armed for that process (if it reconnects, `current_url_for_tunnel_process`
            # and `_same_endpoint` immediately block it), while allowing fallback to the distinct
            # clean server browser meanwhile.
            if endpoint and is_retired_tunnel_url(endpoint) and not current_url_for_tunnel_process(endpoint):
                if not caller_endpoint or not _same_endpoint(caller_endpoint, endpoint):
                    continue
            # Fail closed when caller's browser endpoint is not yet resolved (a new task could attach to the same browser).
            # Only allow when the caller belongs to a different conversation AND has resolved to a distinct browser endpoint.
            if (
                not session_id
                or session_id == owner_id
                or session_id in sids
                or (task_id and task_id in tids)
                or not caller_endpoint
                or not endpoint
                or _same_endpoint(caller_endpoint, endpoint)
            ):
                blocked = True
                break
        if blocked:
            return {
                "action": "block",
                "message": json.dumps({
                    "error": "card_live_safe_mode",
                    "next": (
                        "Payment secrets are live in the browser. Ordinary browser tools are blocked until "
                        "checkout leaves the payment page or closes; use hermie_wallet (observe, interact, submit, settle, close)."
                    ),
                }),
            }
        return None

    def _get_ledger():
        if callable(ledger_factory):
            return ledger_factory()
        from .checkout import PurchaseLedger
        return PurchaseLedger(ctx._manager.owner_home / "vault" / "hermie-checkout.db")

    def _request_cvc(turn, owner_id, origin, label, summary):
        wait_id = str(uuid4())
        _notify_push_wait(ctx, "checkout_cvc", wait_id, owner_id, waiting=True)
        try:
            if callable(request_cvc):
                return str(request_cvc(origin, label, summary) or "")
            # This Hermes revision exposes the authenticated admission principal,
            # but not the originating socket. Ask only that principal's approving
            # Hermie viewers, one at a time. A disconnect is not a decline.
            from gateway.session_server_requests import _DECLINE_CODES, ask_transport
            from tools.context import is_interrupted
            row = turn.authority.persistence.admissions.get(admission_id=turn.event.message_id)
            deadline = time.monotonic() + 120
            live = turn.live
            asked: set[int] = set()
            while True:
                remaining = deadline - time.monotonic()
                if remaining <= 0 or is_interrupted():
                    break
                with live.event_stream.lock:
                    viewers = list(live.subscribers.values())
                eligible = []
                for viewer in viewers:
                    transport = turn.authority.events.get(viewer.transport_id)
                    if (not transport or getattr(transport, "closed", False)
                            or id(transport) in asked
                            or viewer.profile_id != turn.authority.profile_id or viewer.subject != row.principal_id
                            or not {"session:approve", "session:control"} <= viewer.capabilities
                            or transport.client_identity.get("name") != "hermie"):
                        continue
                    eligible.append(transport)
                if not eligible:
                    if asked:
                        break
                    # Owner's phone may be briefly locked/reconnecting after tapping Place Order; wait for reconnect.
                    time.sleep(min(0.5, remaining))
                    continue
                transport = eligible[0]
                asked.add(id(transport))
                result, error = ask_transport(
                    live.event_stream, owner_id, "plugin.request",
                    {"plugin": ctx.plugin_id, "name": "checkout_cvc",
                     "payload": {"origin": origin, "label": label, "summary": summary}},
                    target=transport, cancelled=is_interrupted, timeout=remaining)
                if error and error.get("code") in _DECLINE_CODES:
                    continue
                if isinstance(result, dict) and result.get("ok") is True:
                    code = (result.get("value") or {}).get("cvc")
                    if isinstance(code, str) and re.fullmatch(r"[0-9]{3,4}", code):
                        return code
                break
            return ""
        finally:
            _notify_push_wait(ctx, "checkout_cvc", wait_id, owner_id, waiting=False)

    def handler(args, *, session_id="", task_id="", turn_origin=None, parent_session_id=None, **kwargs):
        try:
            if closed.is_set() or turn_origin or parent_session_id or not isinstance(args, dict):
                return json.dumps(_UNAVAILABLE)
            action = args.get("action")
            if action not in _SCHEMA["parameters"]["properties"]["action"]["enum"]:
                return json.dumps(_INVALID)
            turn, hidden, owner_id = _turn(ctx, session_id, task_id)
            context = hidden or {}
            gid = str(args.get("grant_id") or "").removeprefix("purchase:")
            if context.get("kind") == "status":
                if action not in ("list", "navigate", "observe", "settle"):
                    return json.dumps({"error": "read_only"})
                if gid and context.get("proposal_id") != "purchase:" + gid:
                    return json.dumps(_INVALID)
            if action in ("fill_payment", "submit") and (
                    not gid or context.get("kind") != "action" or context.get("proposal_id") != "purchase:" + gid):
                return json.dumps({"error": "matching_action_required"})

            if action == "list":
                return json.dumps(_masked(wallet_snapshot(ctx)))
            with lock:
                scope = scopes.setdefault((turn.profile, owner_id), _Checkout(owner_id=owner_id))
                scope.owner_id = owner_id
                if session_id:
                    if len(scope.session_ids) >= 32:
                        scope.session_ids.clear()
                    scope.session_ids.add(session_id)
                if task_id:
                    if len(scope.task_ids) >= 32:
                        scope.task_ids.clear()
                    scope.task_ids.add(task_id)
            if not scope.lock.acquire(blocking=False):
                return json.dumps({"error": "checkout_busy"})
            try:
                return json.dumps(asyncio.run(run(scope, args, action, gid, turn, hidden, owner_id, session_id, task_id)))
            finally:
                if not scope.fenced:
                    scope.page.scrubber.clear_temporary_cvc()
                scope.lock.release()
        except Exception:
            return json.dumps(_UNAVAILABLE)

    async def run(scope, args, action, gid, turn, hidden, owner_id, session_id, task_id):
        ledger = _get_ledger()
        owner = dict(profile=turn.profile, session_id=owner_id)
        grant = ledger.get(gid, **owner) if gid else None
        if (gid or action == "settle") and not grant:
            return {"error": "not_found"}
        if action == "settle":
            if (hidden or {}).get("kind") == "status" and grant.state not in ("submit_attempted", "uncertain"):
                return {"error": "read_only"}
            ok, updated, err = ledger.settle(
                gid, str(args.get("status") or ""), order_ref=str(args.get("order_ref") or ""),
                reason=str(args.get("reason") or ""))
            return {"ok": ok, "error": err if not ok else None, "state": updated.state if updated else None}

        def current_items():
            return {i["id"]: i for i in _masked(wallet_snapshot(ctx))["items"]}

        def valid(grant):
            if closed.is_set():
                return False
            try:
                current, now_hidden, now_owner = _turn(ctx, session_id, task_id)
            except Exception:
                return False
            if not turn.matches(current) or hidden != now_hidden or owner_id != now_owner:
                return False
            items = current_items()
            return (items.get(grant.card_id, {}).get("version") == grant.card_version
                    and items.get(grant.address_id, {}).get("version") == grant.address_version)

        page = scope.page

        def _browser_replaced(fresh_url: str) -> bool:
            """Treat ConnectionRefusedError as browser death when Hermes resolved a distinct replacement endpoint."""
            return bool(page.endpoint and fresh_url and fresh_url != page.endpoint)

        def _refresh_or_check_tunnel() -> tuple[bool, bool]:
            """Returns `(process_confirmed_dead, tunnel_currently_offline)`.
            If the same Mac Chromium process reconnected under a fresh tunnel URL, updates `page.endpoint`
            in place so checkout actions and `close` reach the exact same live payment tab."""
            if not page.endpoint:
                return False, False
            try:
                from .mac_browser import (
                    current_url_for_tunnel_process,
                    is_confirmed_dead_tunnel_url,
                    is_retired_tunnel_url,
                )
            except Exception:
                return False, False
            if is_confirmed_dead_tunnel_url(page.endpoint):
                return True, True
            if is_retired_tunnel_url(page.endpoint):
                live = current_url_for_tunnel_process(page.endpoint)
                if live:
                    page.endpoint = live
                    return False, False
                return False, True
            return False, False

        if action == "close":
            resolved_url, _ = _resolve_browser_session(task_id)
            proc_dead, tunnel_offline = _refresh_or_check_tunnel()
            if proc_dead:
                with lock:
                    scope.page = CheckoutPage()
                    scope.proposal = None
                    scope.fenced = False
                return {"ok": True, "closed": True}
            if tunnel_offline:
                # Chromium may still be open on the disconnected Mac with live card data — never
                # claim the tab is closed or drop the fence until the process is confirmed gone!
                if scope.fenced:
                    return {
                        "ok": False,
                        "closed": False,
                        "error": "paired_mac_offline",
                        "next": "The paired Mac hosting this payment tab is currently offline. Reconnect the Mac or stop its browser to close the tab safely.",
                    }
                with lock:
                    scope.page = CheckoutPage()
                    scope.proposal = None
                return {"ok": True, "closed": False}
            url = page.endpoint or resolved_url
            if not page.target_id and not callable(driver_factory) and not scope.fenced:
                with lock:
                    scope.page = CheckoutPage()
                    scope.proposal = scope.submitted = None
                return {"ok": True, "closed": False}
            if callable(driver_factory):
                close_driver = driver_factory(task_id, ledger, page.scrubber)
                if page.target_id:
                    close_driver.target_id = page.target_id
            elif url:
                close_driver = CDPCheckoutDriver(url, ledger, page=page)
            else:
                return {"error": "no_browser"}
            try:
                await close_driver.connect()
                if hasattr(close_driver, "close_tab"):
                    await close_driver.close_tab()
            except TargetClosed:
                pass
            except (ConnectionRefusedError, OSError):
                p_dead, _ = _refresh_or_check_tunnel()
                try:
                    from .mac_browser import is_tunnel_cdp_url as _is_tun
                except Exception:
                    _is_tun = lambda _u: False
                if _is_tun(page.endpoint):
                    if not p_dead:
                        return {
                            "ok": False,
                            "closed": False,
                            "error": "paired_mac_offline",
                            "next": "The paired Mac hosting this payment tab disconnected before the tab could be closed.",
                        }
                elif not _browser_replaced(resolved_url):
                    raise
            finally:
                await close_driver.close()
            with lock:
                scope.page = CheckoutPage()
                scope.proposal = scope.submitted = None
                scope.fenced = False
            return {"ok": True, "closed": True}

        if action in ("fill_payment", "submit"):
            if action == "submit" and grant.state != "payment_filled":
                return {"ok": False, "error": "already_" + grant.state}
            if scope.proposal != gid:
                return {"ok": False, "error": "checkout_changed"}
            if not valid(grant):
                return {"ok": False, "error": "wallet_item_stale"}
        if action in ("fill_shipping", "propose", "fill_payment") and scope.fenced:
            return {"error": "card_live_safe_mode"}

        resolved_url = ""
        preferred_tid = None
        excluded_targets: set[str] = set()
        use_cdp_driver = not callable(driver_factory)
        if callable(driver_factory):
            driver = driver_factory(task_id, ledger, page.scrubber)
            if page.target_id:
                driver.target_id = page.target_id
        else:
            proc_dead, tunnel_offline = _refresh_or_check_tunnel()
            if proc_dead:
                with lock:
                    scope.page = CheckoutPage()
                    scope.proposal = None
                    scope.fenced = False
                return {"error": "checkout_target_closed", "reason": "paired_mac_disconnected"}
            if tunnel_offline:
                if scope.fenced:
                    return {
                        "error": "paired_mac_offline",
                        "next": "The paired Mac hosting this payment tab is currently offline; Card-Live Safe Mode remains active for that browser until it reconnects or closes.",
                    }
                with lock:
                    scope.page = CheckoutPage()
                    scope.proposal = None
                return {"error": "checkout_target_closed", "reason": "paired_mac_disconnected"}
            resolved_url, preferred_tid = _resolve_browser_session(task_id)
            url = page.endpoint or resolved_url
            if not url:
                return {"error": "no_browser", "next": "No browser session is active yet. Open a browser or navigate to the merchant URL first."}
            for _, reg_scopes, reg_lock, reg_closed in _all_fence_registries():
                if reg_closed.is_set():
                    continue
                with reg_lock:
                    for other in reg_scopes.values():
                        if other is scope:
                            continue
                        if other.page.target_id:
                            excluded_targets.add(other.page.target_id)
                        if other.fenced and (not other.page.endpoint or _same_endpoint(other.page.endpoint, url)):
                            return {
                                "error": "card_live_safe_mode",
                                "next": "Another checkout has live payment fields in this browser. Wait for it to finish or close first.",
                            }
            # While unfenced with no active proposal, follow a newly driven tab (unless owned by another scope).
            if (not scope.fenced and scope.proposal is None and preferred_tid
                    and preferred_tid != page.target_id and preferred_tid not in excluded_targets):
                page.target_id = None
                page.context = None
                page.owns_context = False
                page.observed = None
                page.controls.clear()
                page.popup_targets.clear()
            driver = CDPCheckoutDriver(url, ledger, page=page)
        if driver is None:
            return {"error": "no_browser"}
        driver.defer_cleanup = True
        driver.validate_items = valid
        driver.card_live = scope.fenced

        def observation(obs):
            if not isinstance(obs, dict):
                return obs
            obs.pop("screenshot_png", None)
            if obs.get("ok"):
                if scope.submitted and (not gid or gid == scope.submitted):
                    ledger.record_post_submit_observation_for_origin(
                        **owner, merchant_origin=obs["origin"], grant_id=scope.submitted)
                if obs.get("card_live") is False:
                    with lock:
                        scope.fenced = False
            return obs

        try:
            if use_cdp_driver:
                await driver.connect(isolated=False, preferred_target_id=preferred_tid, excluded_targets=excluded_targets)
            else:
                await driver.connect()
            page.target_id = driver.target_id
            if action == "navigate":
                url = str(args.get("url") or "").strip()
                if not normalize_https_origin(url):
                    return {"error": "https_required"}
                scope.proposal = None
                await driver.navigate(url)
                return observation(await driver.observe_page(include_screenshot=False))
            if action == "observe":
                return observation(await driver.observe_page(include_screenshot=False))

            origin = await driver.current_origin()
            if not origin:
                return {"error": "https_required"}
            if action == "interact":
                active = ledger.has_active_checkout_grant(**owner, merchant_origin=origin)
                result = await driver.interact(str(args.get("ref") or ""),
                                               action=args.get("interaction", "click"),
                                               value=args.get("value"), has_active_grant=active)
                obs = observation(await driver.observe_page(include_screenshot=False))
                return {"interact": result, "page": obs}
            if action == "submit":
                try:
                    if use_cdp_driver:
                        result = await driver.submit_order(gid, str(args.get("ref") or ""), include_screenshot=False)
                    else:
                        result = await driver.submit_order(gid, str(args.get("ref") or ""))
                finally:
                    claimed = ledger.get(gid, **owner)
                    if claimed and claimed.state == "submit_attempted":
                        scope.submitted = gid
                observation(result.get("observation"))
                return result
            if action == "fill_payment":
                if scope.proposal != gid or origin != grant.merchant_origin:
                    return {"error": "checkout_changed"}
                fields = {}
                res = wallet_fill(ctx, revision=None, card_id=grant.card_id, card_version=grant.card_version,
                                  address_id=grant.address_id, address_version=grant.address_version,
                                  apply=lambda **values: fields.update(values))
                if res != {"ok": True}:
                    return res
                with lock:
                    scope.fenced = True
                try:
                    result = await driver.fill_payment(
                        gid, fields["card"],
                        request_cvc=lambda orig, lbl, summ: _request_cvc(turn, owner_id, orig, lbl, summ))
                    if not result.get("ok"):
                        ledger.payment_failed(gid, uncertain=driver.injection_started)
                    return result
                except BaseException:
                    ledger.payment_failed(gid, uncertain=driver.injection_started)
                    raise
                finally:
                    fields.clear()
                    with lock:
                        scope.fenced = driver.injection_started or driver.card_live

            items = current_items()
            address = items.get(args.get("address_id"))
            if not address or address["kind"] != "address":
                return _INVALID
            if action == "fill_shipping":
                page.prepared = None
                fields = {}
                res = wallet_fill(ctx, revision=None, address_id=address["id"], address_version=address["version"],
                                  apply=lambda **values: fields.update(values))
                if res != {"ok": True}:
                    return res
                return await driver.fill_shipping(fields["address"])
            card = items.get(args.get("card_id"))
            if not card or card["kind"] != "card":
                return _INVALID
            prop = ledger.propose(
                **owner, merchant_origin=origin, items=str(args.get("items") or ""),
                delivery=str(args.get("delivery") or ""), terms=str(args.get("terms") or ""),
                card_id=card["id"], card_version=card["version"], card_label=card["label"],
                card_summary=card["summary"], address_id=address["id"], address_version=address["version"],
                address_label=address["label"], total_cents=int(args.get("total_cents") or 0),
                currency=str(args.get("currency") or ""), note=str(args.get("note") or ""),
                supersedes_id=args.get("supersedes_id"))
            scope.proposal = prop.id
            scope.submitted = page.submitted = None
            return {"ok": True, "proposal": prop.to_public_dict()}
        except TargetClosed:
            with lock:
                scope.page = CheckoutPage()
                scope.proposal = scope.submitted = None
                scope.fenced = False
            return {"error": "checkout_target_closed"}
        except ConnectionRefusedError:
            p_dead, t_off = _refresh_or_check_tunnel()
            if _browser_replaced(resolved_url) or p_dead:
                with lock:
                    scope.page = CheckoutPage()
                    scope.proposal = None
                    if not p_dead:
                        scope.submitted = None
                    scope.fenced = False
                return {"error": "checkout_target_closed"}
            if t_off:
                if not scope.fenced:
                    with lock:
                        scope.page = CheckoutPage()
                        scope.proposal = None
                    return {"error": "checkout_target_closed", "reason": "paired_mac_disconnected"}
                return {"error": "paired_mac_offline"}
            raise
        except Exception:
            p_dead, t_off = _refresh_or_check_tunnel()
            if p_dead:
                with lock:
                    scope.page = CheckoutPage()
                    scope.proposal = None
                    scope.fenced = False
                return {"error": "checkout_target_closed", "reason": "paired_mac_disconnected"}
            if t_off:
                if not scope.fenced:
                    with lock:
                        scope.page = CheckoutPage()
                        scope.proposal = None
                    return {"error": "checkout_target_closed", "reason": "paired_mac_disconnected"}
                return {"error": "paired_mac_offline"}
            raise
        finally:
            await driver.close()

    registry = (ctx.profile_name, scopes, lock, closed)
    shared_fence_reg = _shared_fence_registry()
    with shared_fence_reg[0]:
        shared_fence_reg[1].append(registry)
    ctx.register_hook("pre_tool_call", _pre_tool_call_fence)
    ctx.register_tool(
        name="hermie_wallet",
        toolset="hermie_wallet",
        schema=_SCHEMA,
        handler=handler,
        default_platforms=("cli",),
    )
    def _unload():
        closed.set()
        with shared_fence_reg[0]:
            shared_fence_reg[1][:] = [r for r in shared_fence_reg[1] if r is not registry]
        with lock:
            scopes.clear()
    ctx.on_unload(_unload)
