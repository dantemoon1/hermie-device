"""Host-enforced Two-Phase Checkout ledger, CDP iframe filler and Card-Live Safe Mode.

Architecture:
1. Phase 1 (Browse & Quote): No card secrets in browser. Agent fills shipping/contact
   details via opaque wallet IDs without extra consent modals, handles unfamiliar layouts,
   and reads real shipping, tax and final total from the merchant page.
2. Phase 2 (One Approval in Chat): A single tap on Place Order atomically authorizes a
   durable SQLite PurchaseGrant bound to exact HTTPS origin, pinned item versions, max
   total and currency. One tap authorizes both payment fill and order submission.
3. Phase 3 (Card-Live Safe Mode): Payment fills over CDP across main document AND
   cross-origin payment iframes (both in-process and OOPIF). While raw card inputs live
   in the tab, arbitrary JS/CDP eval is fenced; the agent observes sanitized page text +
   pre-capture masked screenshots and acts via safe indexed controls. Clicking submit
   atomically claims `submit_attempted` in SQLite BEFORE dispatching the click so retries
   or second devices cannot submit twice. Structured observation stays available
   until a verified fresh document or context disposal releases the browser fence.
"""
from __future__ import annotations

import asyncio
import base64
import hashlib
import json
import re
import secrets
import sqlite3
import threading
import time
from contextlib import closing
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Callable, Optional
from urllib.parse import urlsplit, unquote
from uuid import uuid4

_DEFAULT_PORTS = {"http": 80, "https": 443}
_SAFE_ORIGIN_RE = re.compile(r"^https://[a-z0-9.-]+(?::[0-9]{1,5})?$")
_CARD_TOKENS = ("cc-number", "cc-exp", "cc-exp-month", "cc-exp-year", "cc-name", "cc-csc")
_SHIPPING_TOKENS = (
    "name", "given-name", "family-name", "organization",
    "street-address", "address-line1", "address-line2", "address-level2",
    "address-level1", "postal-code", "country-name", "country", "email", "tel",
)
_NON_CARD_FIELD_RE = re.compile(
    r"\b(?:gift\s*card|giftcard|promo|coupon|voucher|discount|loyalty|reward|membership|club\s*card)\b",
    re.IGNORECASE,
)


def normalize_https_origin(url_or_origin: str) -> Optional[str]:
    """Return canonical https://host[:port] or None if invalid/non-HTTPS."""
    if not isinstance(url_or_origin, str) or "://" not in url_or_origin:
        return None
    parts = urlsplit(url_or_origin.strip())
    scheme = (parts.scheme or "").lower()
    host = (parts.hostname or "").lower()
    if scheme != "https" or not host or parts.username is not None or "\\" in url_or_origin:
        return None
    try:
        port = parts.port
    except ValueError:
        return None
    origin = f"https://{host}" if (port is None or port == 443) else f"https://{host}:{port}"
    return origin if _SAFE_ORIGIN_RE.fullmatch(origin) and len(origin) <= 270 else None


def proposal_digest(
    *,
    merchant_origin: str,
    items: str,
    delivery: str,
    terms: str,
    card_id: str,
    card_version: str,
    address_id: str,
    address_version: str,
    total_cents: int,
    currency: str,
) -> str:
    payload = json.dumps(
        {
            "merchant_origin": merchant_origin,
            "items": items,
            "delivery": delivery,
            "terms": terms,
            "card_id": card_id,
            "card_version": card_version,
            "address_id": address_id,
            "address_version": address_version,
            "total_cents": total_cents,
            "currency": currency,
        },
        sort_keys=True,
        separators=(",", ":"),
    ).encode("utf-8")
    return hashlib.sha256(b"hermie-checkout-v1\0" + payload).hexdigest()


class SecretScrubber:
    """Format-aware PAN and temporary CVC scrubber. Never registers short non-secrets like 'US' or '03'."""

    def __init__(self) -> None:
        self._lock = threading.Lock()
        self._pan_patterns: list[re.Pattern[str]] = []
        self._cvc: str = ""

    def register_pan(self, pan: str) -> None:
        digits = re.sub(r"\D", "", pan or "")
        if len(digits) < 12:
            return
        # Match raw or any separator-grouped form (spaces, hyphens, dots, NBSP).
        pattern = re.compile(r"[\s\-.\u00a0]*".join(re.escape(ch) for ch in digits))
        with self._lock:
            if not any(p.pattern == pattern.pattern for p in self._pan_patterns):
                self._pan_patterns.append(pattern)

    def set_temporary_cvc(self, cvc: str) -> None:
        digits = re.sub(r"\D", "", cvc or "")
        with self._lock:
            self._cvc = digits if 3 <= len(digits) <= 4 else ""

    def clear_temporary_cvc(self) -> None:
        with self._lock:
            self._cvc = ""

    def scrub(self, text: str) -> str:
        if not text:
            return text
        with self._lock:
            patterns = list(self._pan_patterns)
            cvc = self._cvc
        out = text
        for pat in patterns:
            out = pat.sub("«redacted-card»", out)
        if cvc:
            out = out.replace(cvc, "«redacted-cvc»")
        return out


_ZERO_DECIMAL_CURRENCIES = frozenset({
    "BIF", "CLP", "DJF", "GNF", "ISK", "JPY", "KMF", "KRW",
    "PYG", "RWF", "UGX", "VND", "VUV", "XAF", "XOF", "XPF",
})


def format_minor_amount(total_cents: int, currency: str) -> str:
    cur = currency.strip().upper()
    if cur in _ZERO_DECIMAL_CURRENCIES:
        return f"{cur} {total_cents}"
    return f"{cur} {total_cents / 100:.2f}"


@dataclass(frozen=True)
class PurchaseGrant:
    id: str
    profile: str
    session_id: str
    merchant_origin: str
    items: str
    delivery: str
    terms: str
    card_id: str
    card_version: str
    card_label: str
    card_summary: str
    address_id: str
    address_version: str
    address_label: str
    total_cents: int
    currency: str
    note: str
    digest: str
    state: str
    expires_at: float
    order_ref: str
    evidence_url: str
    reason: str
    observed_post_submit: bool
    updated_at: float

    def to_public_dict(self) -> dict[str, Any]:
        return {
            "id": self.id,
            "merchant_origin": self.merchant_origin,
            "items": self.items,
            "delivery": self.delivery,
            "terms": self.terms,
            "card_id": self.card_id,
            "card_version": self.card_version,
            "card_label": self.card_label,
            "card_summary": self.card_summary,
            "address_id": self.address_id,
            "address_version": self.address_version,
            "address_label": self.address_label,
            "total_cents": self.total_cents,
            "currency": self.currency,
            "total_display": format_minor_amount(self.total_cents, self.currency),
            "note": self.note,
            "digest": self.digest,
            "state": self.state,
            "expires_at": self.expires_at,
            "order_ref": self.order_ref,
            "evidence_url": self.evidence_url,
            "reason": self.reason,
        }


class PurchaseLedger:
    """Durable SQLite ledger for checkout proposals, single-use authorizations and write-ahead submit claims."""

    def __init__(self, db_path: Path) -> None:
        self.db_path = Path(db_path)
        self.db_path.parent.mkdir(parents=True, exist_ok=True)
        self._lock = threading.Lock()
        with self._connect() as conn:
            conn.execute(
                """
                CREATE TABLE IF NOT EXISTS grants (
                    id TEXT PRIMARY KEY,
                    profile TEXT NOT NULL,
                    session_id TEXT NOT NULL,
                    merchant_origin TEXT NOT NULL,
                    items TEXT NOT NULL,
                    delivery TEXT NOT NULL,
                    terms TEXT NOT NULL,
                    card_id TEXT NOT NULL,
                    card_version TEXT NOT NULL,
                    card_label TEXT NOT NULL,
                    card_summary TEXT NOT NULL,
                    address_id TEXT NOT NULL,
                    address_version TEXT NOT NULL,
                    address_label TEXT NOT NULL,
                    total_cents INTEGER NOT NULL,
                    currency TEXT NOT NULL,
                    note TEXT NOT NULL,
                    digest TEXT NOT NULL,
                    state TEXT NOT NULL,
                    expires_at REAL NOT NULL,
                    order_ref TEXT NOT NULL DEFAULT '',
                    evidence_url TEXT NOT NULL DEFAULT '',
                    reason TEXT NOT NULL DEFAULT '',
                    observed_post_submit INTEGER NOT NULL DEFAULT 0,
                    updated_at REAL NOT NULL
                )
                """
            )
            conn.commit()

    def _connect(self):
        conn = sqlite3.connect(self.db_path, isolation_level=None)
        conn.row_factory = sqlite3.Row
        return closing(conn)

    @staticmethod
    def _row_to_grant(row: sqlite3.Row) -> PurchaseGrant:
        return PurchaseGrant(
            id=row["id"],
            profile=row["profile"],
            session_id=row["session_id"],
            merchant_origin=row["merchant_origin"],
            items=row["items"],
            delivery=row["delivery"],
            terms=row["terms"],
            card_id=row["card_id"],
            card_version=row["card_version"],
            card_label=row["card_label"],
            card_summary=row["card_summary"],
            address_id=row["address_id"],
            address_version=row["address_version"],
            address_label=row["address_label"],
            total_cents=int(row["total_cents"]),
            currency=row["currency"],
            note=row["note"],
            digest=row["digest"],
            state=row["state"],
            expires_at=float(row["expires_at"]),
            order_ref=row["order_ref"],
            evidence_url=row["evidence_url"],
            reason=row["reason"],
            observed_post_submit=bool(row["observed_post_submit"]),
            updated_at=float(row["updated_at"]),
        )

    def get(self, grant_id: str, *, profile: str, session_id: str) -> Optional[PurchaseGrant]:
        with self._lock, self._connect() as conn:
            row = conn.execute("SELECT * FROM grants WHERE id = ? AND profile = ? AND session_id = ?",
                               (grant_id, profile, session_id)).fetchone()
            return self._row_to_grant(row) if row else None

    def list_for_session(self, session_id: str, *, profile: str, limit: int = 50) -> list[PurchaseGrant]:
        with self._lock, self._connect() as conn:
            rows = conn.execute(
                "SELECT * FROM grants WHERE profile = ? AND session_id = ? ORDER BY updated_at DESC LIMIT ?",
                (profile, session_id, limit),
            ).fetchall()
            return [self._row_to_grant(r) for r in rows]

    def propose(
        self,
        *,
        profile: str,
        session_id: str,
        merchant_origin: str,
        items: str,
        delivery: str,
        terms: str,
        card_id: str,
        card_version: str,
        card_label: str,
        card_summary: str,
        address_id: str,
        address_version: str,
        address_label: str,
        total_cents: int,
        currency: str,
        note: str = "",
        ttl_s: float = 900.0,
        supersedes_id: Optional[str] = None,
    ) -> PurchaseGrant:
        origin = normalize_https_origin(merchant_origin)
        if not profile or not session_id or not origin or not card_id or not address_id or not card_version or not address_version:
            raise ValueError("Invalid checkout binding")
        if total_cents <= 0 or not re.fullmatch(r"[A-Z]{3}", currency):
            raise ValueError("Invalid total or currency")
        now = time.time()
        gid = str(uuid4())
        digest = proposal_digest(
            merchant_origin=origin,
            items=items,
            delivery=delivery,
            terms=terms,
            card_id=card_id,
            card_version=card_version,
            address_id=address_id,
            address_version=address_version,
            total_cents=total_cents,
            currency=currency,
        )
        with self._lock, self._connect() as conn:
            conn.execute("BEGIN IMMEDIATE")
            if supersedes_id:
                changed = conn.execute(
                    "UPDATE grants SET state = 'changed', reason = 'Superseded by updated quote', updated_at = ? "
                    "WHERE id = ? AND profile = ? AND session_id = ? AND state IN ('pending','authorized','payment_filled','cancelled','payment_cancelled','expired','changed')",
                    (now, supersedes_id, profile, session_id),
                )
                if changed.rowcount != 1:
                    raise ValueError("Invalid prior proposal")
            conn.execute(
                """
                INSERT INTO grants (
                    id, profile, session_id, merchant_origin, items, delivery, terms,
                    card_id, card_version, card_label, card_summary,
                    address_id, address_version, address_label,
                    total_cents, currency, note, digest, state, expires_at, updated_at
                ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, 'pending', ?, ?)
                """,
                (
                    gid, profile, session_id, origin, items, delivery, terms,
                    card_id, card_version, card_label, card_summary,
                    address_id, address_version, address_label,
                    total_cents, currency, note, digest, now + ttl_s, now,
                ),
            )
            conn.execute("COMMIT")
            row = conn.execute("SELECT * FROM grants WHERE id = ?", (gid,)).fetchone()
            return self._row_to_grant(row)

    def authorize(self, grant_id: str, expected_digest: str, *, profile: str, session_id: str, ttl_s: float = 900.0) -> tuple[bool, Optional[PurchaseGrant], str]:
        """Atomically approve one pending proposal. Rejects replays, expiry or digest mismatch."""
        with self._lock, self._connect() as conn:
            conn.execute("BEGIN IMMEDIATE")
            now = time.time()
            row = conn.execute("SELECT * FROM grants WHERE id = ? AND profile = ? AND session_id = ?",
                               (grant_id, profile, session_id)).fetchone()
            if not row:
                conn.execute("ROLLBACK")
                return False, None, "not_found"
            grant = self._row_to_grant(row)
            if grant.state != "pending":
                conn.execute("ROLLBACK")
                return False, grant, f"already_{grant.state}"
            if now >= grant.expires_at:
                conn.execute("UPDATE grants SET state = 'expired', updated_at = ? WHERE id = ?", (now, grant_id))
                conn.execute("COMMIT")
                return False, self._row_to_grant(conn.execute("SELECT * FROM grants WHERE id = ? AND profile = ? AND session_id = ?",
                               (grant_id, profile, session_id)).fetchone()), "expired"
            if not secrets.compare_digest(grant.digest, expected_digest):
                conn.execute("ROLLBACK")
                return False, grant, "digest_mismatch"
            conn.execute(
                "UPDATE grants SET state = 'authorized', expires_at = ?, updated_at = ? WHERE id = ?",
                (now + ttl_s, now, grant_id),
            )
            conn.execute("COMMIT")
            updated = self._row_to_grant(conn.execute("SELECT * FROM grants WHERE id = ? AND profile = ? AND session_id = ?",
                               (grant_id, profile, session_id)).fetchone())
            return True, updated, "ok"

    def cancel(self, grant_id: str, *, profile: str, session_id: str) -> tuple[bool, Optional[PurchaseGrant]]:
        with self._lock, self._connect() as conn:
            conn.execute("BEGIN IMMEDIATE")
            now = time.time()
            cur = conn.execute(
                "UPDATE grants SET state = 'cancelled', updated_at = ? WHERE id = ? AND profile = ? AND session_id = ? AND state IN ('pending', 'authorized')",
                (now, grant_id, profile, session_id),
            )
            conn.execute("COMMIT")
            row = conn.execute("SELECT * FROM grants WHERE id = ? AND profile = ? AND session_id = ?",
                               (grant_id, profile, session_id)).fetchone()
            return cur.rowcount == 1, self._row_to_grant(row) if row else None

    def verify_for_payment_fill(self, grant_id: str, current_origin: str) -> tuple[bool, Optional[PurchaseGrant], str]:
        origin = normalize_https_origin(current_origin)
        with self._lock, self._connect() as conn:
            now = time.time()
            row = conn.execute("SELECT * FROM grants WHERE id = ?", (grant_id,)).fetchone()
            if not row:
                return False, None, "not_found"
            grant = self._row_to_grant(row)
            if grant.state != "authorized":
                return False, grant, f"state_{grant.state}"
            if now >= grant.expires_at:
                return False, grant, "expired"
            if not origin or origin != grant.merchant_origin:
                return False, grant, "origin_mismatch"
            return True, grant, "ok"

    def payment_failed(self, grant_id: str, *, uncertain: bool) -> None:
        with self._lock, self._connect() as conn:
            conn.execute("UPDATE grants SET state = ?, updated_at = ? WHERE id = ? AND state = 'authorized'",
                         ("payment_uncertain" if uncertain else "payment_cancelled", time.time(), grant_id))

    def mark_payment_filled(self, grant_id: str) -> Optional[PurchaseGrant]:
        with self._lock, self._connect() as conn:
            now = time.time()
            row = conn.execute(
                "UPDATE grants SET state = 'payment_filled', updated_at = ? "
                "WHERE id = ? AND state = 'authorized' AND expires_at > ? RETURNING *",
                (now, grant_id, now),
            ).fetchone()
            return self._row_to_grant(row) if row else None

    def claim_submit(
        self,
        grant_id: str,
        current_origin: str,
        *,
        observed_total_cents: Optional[int] = None,
        observed_currency: Optional[str] = None,
    ) -> tuple[bool, Optional[PurchaseGrant], str]:
        """Write-ahead atomic claim BEFORE clicking Place Order. Never permits a second submit."""
        origin = normalize_https_origin(current_origin)
        with self._lock, self._connect() as conn:
            conn.execute("BEGIN IMMEDIATE")
            now = time.time()
            row = conn.execute("SELECT * FROM grants WHERE id = ?", (grant_id,)).fetchone()
            if not row:
                conn.execute("ROLLBACK")
                return False, None, "not_found"
            grant = self._row_to_grant(row)
            if grant.state != "payment_filled":
                conn.execute("ROLLBACK")
                return False, grant, f"already_{grant.state}"
            if now >= grant.expires_at:
                conn.execute("UPDATE grants SET state = 'expired', updated_at = ? WHERE id = ?", (now, grant_id))
                conn.execute("COMMIT")
                return False, self._row_to_grant(conn.execute("SELECT * FROM grants WHERE id = ?", (grant_id,)).fetchone()), "expired"
            if not origin or origin != grant.merchant_origin:
                conn.execute("ROLLBACK")
                return False, grant, "origin_mismatch"
            if not observed_currency or observed_currency.strip().upper() != grant.currency:
                conn.execute("ROLLBACK")
                return False, grant, "currency_mismatch"
            if observed_total_cents is None or (observed_total_cents <= 0 or observed_total_cents > grant.total_cents):
                conn.execute("ROLLBACK")
                return False, grant, "amount_mismatch"
            conn.execute(
                "UPDATE grants SET state = 'submit_attempted', updated_at = ? WHERE id = ?",
                (now, grant_id),
            )
            conn.execute("COMMIT")
            updated = self._row_to_grant(conn.execute("SELECT * FROM grants WHERE id = ?", (grant_id,)).fetchone())
            return True, updated, "ok"

    def release_undispatched(self, grant_id: str) -> None:
        with self._lock, self._connect() as conn:
            conn.execute("UPDATE grants SET state='payment_filled', updated_at=? "
                         "WHERE id=? AND state='submit_attempted' AND observed_post_submit=0",
                         (time.time(), grant_id))

    def record_post_submit_observation(
        self,
        grant_id: str,
        *,
        merchant_origin: Optional[str] = None,
    ) -> None:
        now = time.time()
        with self._lock, self._connect() as conn:
            if merchant_origin is not None:
                origin = normalize_https_origin(merchant_origin)
                if not origin:
                    return
                conn.execute(
                    "UPDATE grants SET observed_post_submit = 1, updated_at = ? "
                    "WHERE id = ? AND merchant_origin = ? AND state IN ('submit_attempted', 'uncertain')",
                    (now, grant_id, origin),
                )
            else:
                conn.execute(
                    "UPDATE grants SET observed_post_submit = 1, updated_at = ? "
                    "WHERE id = ? AND state IN ('submit_attempted', 'uncertain')",
                    (now, grant_id),
                )

    def record_post_submit_observation_for_origin(
        self,
        *,
        profile: str,
        session_id: str,
        merchant_origin: str,
        grant_id: Optional[str] = None,
    ) -> int:
        origin = normalize_https_origin(merchant_origin)
        if not grant_id or not origin:
            return 0
        with self._lock, self._connect() as conn:
            return conn.execute(
                "UPDATE grants SET observed_post_submit = 1, updated_at = ? "
                "WHERE id = ? AND profile = ? AND session_id = ? AND merchant_origin = ? "
                "AND state IN ('submit_attempted', 'uncertain')",
                (time.time(), grant_id, profile, session_id, origin),
            ).rowcount

    def has_active_checkout_grant(
        self,
        *,
        profile: str,
        session_id: str,
        merchant_origin: str,
    ) -> bool:
        """Check for an open checkout or unresolved submission on this origin."""
        origin = normalize_https_origin(merchant_origin)
        if not origin:
            return False
        with self._lock, self._connect() as conn:
            row = conn.execute(
                "SELECT 1 FROM grants WHERE profile = ? AND session_id = ? AND merchant_origin = ? "
                "AND state IN ('pending','authorized','payment_filled', 'submit_attempted', 'uncertain') LIMIT 1",
                (profile, session_id, origin),
            ).fetchone()
            return row is not None

    def settle(
        self,
        grant_id: str,
        status: str,
        *,
        order_ref: str = "",
        evidence_url: str = "",
        reason: str = "",
    ) -> tuple[bool, Optional[PurchaseGrant], str]:
        if status not in ("confirmed", "declined", "changed", "uncertain"):
            return False, None, "invalid_status"
        with self._lock, self._connect() as conn:
            conn.execute("BEGIN IMMEDIATE")
            now = time.time()
            row = conn.execute("SELECT * FROM grants WHERE id = ?", (grant_id,)).fetchone()
            if not row:
                conn.execute("ROLLBACK")
                return False, None, "not_found"
            grant = self._row_to_grant(row)
            if status == "confirmed":
                if grant.state not in ("submit_attempted", "uncertain"):
                    conn.execute("ROLLBACK")
                    return False, grant, f"cannot_confirm_from_{grant.state}"
                if not grant.observed_post_submit:
                    conn.execute("ROLLBACK")
                    return False, grant, "missing_post_submit_observation"
            elif status in ("declined", "uncertain"):
                if grant.state not in ("submit_attempted", "uncertain"):
                    conn.execute("ROLLBACK")
                    return False, grant, f"cannot_{status}_from_{grant.state}"
            elif status == "changed":
                if grant.state not in ("pending", "authorized", "payment_filled", "submit_attempted"):
                    conn.execute("ROLLBACK")
                    return False, grant, f"cannot_change_from_{grant.state}"
                if grant.state == "submit_attempted" and not grant.observed_post_submit:
                    conn.execute("ROLLBACK")
                    return False, grant, "missing_post_submit_observation"
            conn.execute(
                "UPDATE grants SET state = ?, order_ref = ?, evidence_url = ?, reason = ?, updated_at = ? WHERE id = ?",
                (status, order_ref[:128], evidence_url[:512], reason[:512], now, grant_id),
            )
            conn.execute("COMMIT")
            updated = self._row_to_grant(conn.execute("SELECT * FROM grants WHERE id = ?", (grant_id,)).fetchone())
            return True, updated, "ok"


# ---------------------------------------------------------------------------
# In-page inspection, adaptive classification, CDP iframe fill & Safe Mode JS
# ---------------------------------------------------------------------------

_INSPECT_INPUTS_JS = r"""(() => {
  const elements = [];
  (function walk(root) {
    for (const e of root.querySelectorAll("*")) {
      if (e.tagName === "INPUT" || e.tagName === "SELECT" || e.tagName === "TEXTAREA") elements.push(e);
      if (e.shadowRoot) walk(e.shadowRoot);
    }
  })(document);
  globalThis.__hermieInputs = new Map();
  const out = [];
  elements.forEach((el, index) => {
    if (el.disabled || el.readOnly) return;
    const type = el.tagName === "SELECT" ? "select"
      : (el.tagName === "TEXTAREA" ? "textarea" : (el.type || "text").toLowerCase());
    if (["hidden", "submit", "button", "reset", "file", "image", "checkbox", "radio"].includes(type)) return;
    const style = getComputedStyle(el);
    if (style.display === "none" || style.visibility === "hidden" || el.getClientRects().length === 0) return;
    const labels = el.labels ? Array.from(el.labels, l => l.textContent || "") : [];
    const ariaText = (el.getAttribute("aria-labelledby") || "").split(/\s+/).filter(Boolean)
      .map(id => { const n = document.getElementById(id); return n ? (n.textContent || "") : ""; }).join(" ");
    globalThis.__hermieInputs.set(index, el);
    out.push({
      index,
      required: el.required || el.getAttribute("aria-required") === "true",
      type,
      autocomplete: el.getAttribute("autocomplete") || "",
      name: [el.name || "", el.id || ""].join(" "),
      label: [...labels, el.getAttribute("aria-label") || "", ariaText,
              el.getAttribute("placeholder") || "", el.getAttribute("title") || ""].join(" "),
    });
  });
  return { origin: window.location.origin, inputs: out };
})()"""

_FILL_FRAME_JS = r"""((expectedOrigin, fills, markSensitive, binding) => {
  "use strict";
  if (window.location.origin !== expectedOrigin) {
    return { __proto__: null, ok: false, error: "origin_changed", found: window.location.origin };
  }
  const find = slot => globalThis.__hermieInputs?.get(slot);
  const norm = (s) => String(s || "").trim().toLowerCase();
  const MONTHS = ["january","february","march","april","may","june","july","august","september","october","november","december"];
  const US_STATES = {
    al:"alabama",ak:"alaska",az:"arizona",ar:"arkansas",ca:"california",co:"colorado",ct:"connecticut",
    de:"delaware",dc:"district of columbia",fl:"florida",ga:"georgia",hi:"hawaii",id:"idaho",il:"illinois",
    in:"indiana",ia:"iowa",ks:"kansas",ky:"kentucky",la:"louisiana",me:"maine",md:"maryland",ma:"massachusetts",
    mi:"michigan",mn:"minnesota",ms:"mississippi",mo:"missouri",mt:"montana",ne:"nebraska",nv:"nevada",
    nh:"new hampshire",nj:"new jersey",nm:"new mexico",ny:"new york",nc:"north carolina",nd:"north dakota",
    oh:"ohio",ok:"oklahoma",or:"oregon",pa:"pennsylvania",ri:"rhode island",sc:"south carolina",sd:"south dakota",
    tn:"tennessee",tx:"texas",ut:"utah",vt:"vermont",va:"virginia",wa:"washington",wv:"west virginia",
    wi:"wisconsin",wy:"wyoming",
  };
  const COUNTRIES = {
    us:"united states",usa:"united states",ca:"canada",gb:"united kingdom",uk:"united kingdom",
    au:"australia",nz:"new zealand",de:"germany",fr:"france",es:"spain",it:"italy",jp:"japan",
    mx:"mexico",br:"brazil",in:"india",sg:"singapore",nl:"netherlands",se:"sweden",ch:"switzerland",
  };
  const verified = [];
  const monthNumber = (raw) => {
    const v = norm(raw);
    const num = v.match(/^0?([1-9]|1[0-2])(?:\b|\s|[-–—/]|$)/);
    if (num) return String(parseInt(num[1], 10));
    for (let i = 0; i < MONTHS.length; i++) {
      if (v === MONTHS[i] || v === MONTHS[i].slice(0, 3) || v.includes(MONTHS[i])) return String(i + 1);
    }
    return v.replace(/^0/, "");
  };
  const normalized = (token, raw) => {
    const v = norm(raw).replace(/\s+/g, " ");
    if (token === "cc-number" || token === "cc-csc") return v.replace(/[ ()+./-]/g, "");
    if (token === "tel") {
      const digits = v.replace(/\D/g, "");
      return digits.length === 11 && digits.startsWith("1") ? digits.slice(1) : digits;
    }
    if (token === "cc-exp") {
      const digits = v.replace(/\D/g, "");
      if (digits.length === 6 && digits.slice(2, 4) === "20") return digits.slice(0, 2) + digits.slice(4);
      return digits;
    }
    if (token === "cc-exp-month") return monthNumber(v);
    if (token === "cc-exp-year") {
      const digits = v.replace(/\D/g, "");
      return digits.length >= 2 ? digits.slice(-2) : digits;
    }
    if (token === "postal-code") return v.replace(/[ -]/g, "");
    if (token === "address-level1") return US_STATES[v] || v;
    if (token === "country-name") return COUNTRIES[v] || v;
    return v;
  };
  const matchOption = (el, token, rawValue) => {
    const want = norm(rawValue);
    const wantNorm = normalized(token, rawValue);
    const opts = Array.from(el.options);
    return opts.find(o => {
      const ov = norm(o.value);
      const ot = norm(o.textContent);
      if (ov === want || ot === want || ov === want.replace(/^0/, "")) return true;
      if (token === "cc-exp-year") {
        const y2 = want.replace(/\D/g, "").slice(-2);
        const y4 = want.replace(/\D/g, "").slice(-4);
        return ov === y2 || ov === y4 || ot === y2 || ot === y4 || ot.endsWith(y4);
      }
      if (token === "cc-exp-month") {
        return normalized("cc-exp-month", ov) === wantNorm || normalized("cc-exp-month", ot) === wantNorm;
      }
      if (token === "address-level1" || token === "country-name") {
        return normalized(token, ov) === wantNorm || normalized(token, ot) === wantNorm;
      }
      return false;
    });
  };
  for (const f of fills) {
    const el = find(f.index);
    if (!el?.isConnected || el.disabled || el.readOnly || !el.getClientRects().length) continue;
    try {
      verified.push({el, f});
      if (markSensitive) el.setAttribute("data-hermie-sensitive", "1");
      if (el.tagName === "SELECT") {
        const want = norm(f.value);
        if (!want) {
          const emptyOpt = Array.from(el.options).find(o => norm(o.value) === "");
          if (emptyOpt) el.value = emptyOpt.value;
          else el.selectedIndex = -1;
          el.dispatchEvent(new Event("change", { bubbles: true, composed: true }));
          continue;
        }
        const opt = matchOption(el, f.token, f.value);
        if (opt) {
          el.value = opt.value;
          el.dispatchEvent(new Event("change", { bubbles: true, composed: true }));
        }
        continue;
      }
      let writeVal = f.value;
      if (f.token === "cc-exp-year" && el.maxLength === 2 && writeVal.length === 4) {
        writeVal = writeVal.slice(-2);
      }
      el.focus();
      const proto = el.tagName === "TEXTAREA" ? HTMLTextAreaElement.prototype : HTMLInputElement.prototype;
      const desc = Object.getOwnPropertyDescriptor(proto, "value");
      if (desc && desc.set) desc.set.call(el, writeVal);
      else el.value = writeVal;
      el.dispatchEvent(new InputEvent("input", {
        bubbles: true,
        composed: true,
        data: writeVal ? writeVal : null,
        inputType: writeVal ? "insertText" : "deleteContentBackward",
      }));
      el.dispatchEvent(new Event("change", { bubbles: true, composed: true }));

    } catch (_) {}
  }
  globalThis.__hermieInputs = null;
  const valid = ({el, f}) => {
    if (!el.isConnected || el.disabled || (el.required && !el.value) || !el.validity.valid) return false;
    const want = normalized(f.token, f.value);
    return normalized(f.token, el.value) === want ||
      (el.tagName === "SELECT" && normalized(f.token, el.selectedOptions[0]?.textContent) === want);
  };
  const filled = verified.filter(valid).map(({f}) => f.token);
  return { __proto__: null, ok: true, filled };
})"""

_HAS_SENSITIVE_MARKER_JS = r"""(() => {
  let found = false;
  (function walk(root) {
    for (const el of root.querySelectorAll("*")) {
      if (el.getAttribute && el.getAttribute("data-hermie-sensitive") === "1") {
        found = true;
        return;
      }
      if (el.shadowRoot) {
        walk(el.shadowRoot);
        if (found) return;
      }
    }
  })(document);
  return found;
})()"""

_OBSERVE_SAFE_JS = r"""((generation) => {
  const isCardInput = (el) => {
    if (!el || (el.tagName !== "INPUT" && el.tagName !== "SELECT" && el.tagName !== "TEXTAREA")) return false;
    if (el.getAttribute("data-hermie-sensitive") === "1") return true;
    const ac = (el.getAttribute("autocomplete") || "").toLowerCase();
    if (/\bcc-(?:number|exp|exp-month|exp-year|csc|name)\b/.test(ac)) return true;
    const labels = el.labels ? Array.from(el.labels, l => l.textContent || "") : [];
    const ariaText = (el.getAttribute("aria-labelledby") || "").split(/\s+/).filter(Boolean)
      .map(id => { const n = document.getElementById(id); return n ? (n.textContent || "") : ""; }).join(" ");
    const meta = [
      ac, el.name || "", el.id || "", el.getAttribute("placeholder") || "",
      el.getAttribute("aria-label") || "", ariaText, el.getAttribute("title") || "", ...labels,
    ].join(" ").toLowerCase().replace(/[^a-z0-9]+/g, " ");
    if (/\b(?:gift\s*card|giftcard|promo|coupon|voucher|discount|loyalty|reward|membership|club\s*card)\b/.test(meta)) return false;
    return /\b(?:card\s*number|cardnumber|ccnumber|cc\s*num|pan|cvc|cvv|csc|security\s*code|card\s*code|exp(?:iry|iration)?\s*(?:date|month|year)?|exp\s*(?:mm|yy(?:yy)?)|ccmonth|ccyear|valid\s*thru|name\s*on\s*card|cardholder|cc\s*name|ccname)\b/.test(meta);
  };
  const isPaymentIframe = (el) => {
    if (!el || el.tagName !== "IFRAME") return false;
    const meta = [el.src || "", el.title || "", el.name || "", el.id || ""].join(" ").toLowerCase();
    return /(?:pay|card|stripe|adyen|braintree|checkout|shopifycs|square|cybersource|billing|3ds)/.test(meta);
  };
  const isSafeInteractive = (el) => {
    const tag = el.tagName;
    if (tag === "BUTTON" || tag === "SELECT" || tag === "TEXTAREA") return true;
    if (tag === "A" && el.hasAttribute("href")) return true;
    if (el.getAttribute("role") === "button") return true;
    if (tag === "INPUT") {
      const t = (el.type || "text").toLowerCase();
      return t !== "hidden" && t !== "file";
    }
    return false;
  };
  const sensitiveBoxes = [];
  const allIframeBoxes = [];
  const candidates = [];
  let hasCardInputs = false;
  (function walk(root) {
    for (const el of root.querySelectorAll("*")) {
      if (el.tagName === "IFRAME") {
        const r = el.getBoundingClientRect();
        const visible = r.width > 20 && r.height > 20;
        if (visible) {
          const box = { kind: "iframe", x: r.x, y: r.y, width: r.width, height: r.height };
          allIframeBoxes.push(box);
          if (isPaymentIframe(el)) {
            sensitiveBoxes.push(box);
            hasCardInputs = true;
          }
        } else if (isPaymentIframe(el)) {
          hasCardInputs = true;
        }
      } else if (isCardInput(el)) {
        const style = getComputedStyle(el);
        const r = el.getBoundingClientRect();
        const visible = style.display !== "none" && style.visibility !== "hidden" && r.width > 0 && r.height > 0;
        if (visible) {
          sensitiveBoxes.push({ kind: "input", x: r.x, y: r.y, width: r.width, height: r.height });
          hasCardInputs = true;
        } else if (el.getAttribute("data-hermie-sensitive") === "1" || (el.value && String(el.value).length > 0)) {
          hasCardInputs = true;
        }
      } else if (isSafeInteractive(el)) {
        candidates.push(el);
      }
      if (el.shadowRoot) walk(el.shadowRoot);
    }
  })(document);
  // Clear stale control references from prior observations (e.g. hidden SPA step controls) before reindexing.
  globalThis.__hermieControls = new Map();
  // Collect safe interactive controls (never card inputs) with stable indices, including shadow DOM and text inputs.
  const controls = [];
  let idx = 0;
  for (const el of candidates) {
    const style = getComputedStyle(el);
    if (isCardInput(el) || style.display === "none" || style.visibility === "hidden" || el.getClientRects().length === 0) continue;
    const ref = "c" + generation + "-" + (idx++);
    globalThis.__hermieControls.set(ref, el);
    const tag = el.tagName.toLowerCase();
    const type = tag === "textarea" ? "textarea" : (el.type || "").toLowerCase();
    const isEditable = (tag === "input" && !["submit", "button", "image", "checkbox", "radio", "reset"].includes(type))
      || tag === "textarea";
    // Never fall back to el.value on editable/password inputs so autofilled or typed secrets never echo back.
    const labelText = isEditable
      ? ((el.labels && el.labels.length ? Array.from(el.labels, l => l.textContent).join(" ") : "")
        || el.getAttribute("aria-label") || el.getAttribute("placeholder") || el.name || el.id || type || "")
      : ((el.labels && el.labels.length ? Array.from(el.labels, l => l.textContent).join(" ") : "")
        || el.getAttribute("aria-label") || el.innerText || el.textContent || el.value || el.getAttribute("alt") || "");
    const entry = {
      ref,
      tag,
      type,
      id: el.id || "",
      text: labelText.replace(/\s+/g, " ").trim().slice(0, 120),
      checked: type === "checkbox" || type === "radio" ? Boolean(el.checked) : undefined,
      disabled: Boolean(el.disabled),
    };
    if (isEditable) entry.editable = true;
    controls.push(entry);
  }
  return {
    url: window.location.origin + window.location.pathname,
    origin: window.location.origin,
    title: document.title || "",
    text: (document.body ? document.body.innerText : "").slice(0, 12000),
    hasCardInputs,
    sensitiveBoxes,
    allIframeBoxes,
    controls,
    dpr: window.devicePixelRatio || 1,
  };
})"""

_APPLY_MASK_OVERLAY_JS = r"""((boxes) => {
  const existing = document.getElementById("__hermie_mask_root__");
  if (existing) existing.remove();
  const root = document.createElement("div");
  root.id = "__hermie_mask_root__";
  root.style.cssText = "position:fixed;inset:0;pointer-events:none;z-index:2147483647;";
  for (const b of boxes) {
    const cover = document.createElement("div");
    cover.style.cssText =
      "position:fixed;background:#e5e7eb;border:none;border-radius:4px;" +
      "left:" + Math.floor(b.x) + "px;top:" + Math.floor(b.y) + "px;" +
      "width:" + Math.ceil(b.width) + "px;height:" + Math.ceil(b.height) + "px;";
    root.appendChild(cover);
  }
  document.documentElement.appendChild(root);
  return boxes.length;
})"""

_REMOVE_MASK_OVERLAY_JS = r"""(() => {
  const el = document.getElementById("__hermie_mask_root__");
  if (el) el.remove();
  return true;
})()"""

_INSPECT_CHECKOUT_TOTAL_JS = r"""((ref) => {
  const btn = ref ? globalThis.__hermieControls?.get(ref) : null;
  const buttonText = btn
    ? ((btn.getAttribute("aria-label") || btn.innerText || btn.textContent || btn.value || btn.getAttribute("alt") || "")
        .replace(/\s+/g, " ").trim().slice(0, 160))
    : "";
  const totalElements = [];
  const shadowText = [];
  (function walk(root, inShadow) {
    for (const el of root.querySelectorAll("*")) {
      const style = getComputedStyle(el);
      const visible = style.display !== "none" && style.visibility !== "hidden" && el.getClientRects().length > 0;
      if (visible) {
        const meta = [
          el.id || "",
          el.getAttribute("data-testid") || "",
          typeof el.className === "string" ? el.className : "",
        ].join(" ").toLowerCase();
        if (/(?:^|[\s_-])(?:order[\s_-]?total|grand[\s_-]?total|checkout[\s_-]?total|final[\s_-]?total|total[\s_-]?amount|amount[\s_-]?due|total[\s_-]?due|balance[\s_-]?due)(?:$|[\s_-])/.test(meta)
            && !/\bsub[\s_-]?total\b/.test(meta)) {
          const text = (el.innerText || el.textContent || "").replace(/\s+/g, " ").trim().slice(0, 160);
          totalElements.push({
            id: el.id || "",
            text,
            finalTotal: true,
            dataCents: el.getAttribute("data-cents") || "",
          });
        }
      }
      if (el.shadowRoot) {
        const srText = (el.shadowRoot.textContent || "").trim();
        if (srText) shadowText.push(srText);
        walk(el.shadowRoot, true);
      }
    }
  })(document, false);
  const bodyText = document.body ? document.body.innerText : "";
  const combined = shadowText.length ? (bodyText + "\n" + shadowText.join("\n")) : bodyText;
  return {
    origin: window.location.origin,
    buttonText,
    totalElements,
    text: combined.slice(0, 12000),
  };
})"""

_ISO_CURRENCIES = (
    "USD|EUR|GBP|CAD|AUD|NZD|CHF|JPY|CNY|MXN|INR|BRL|SGD|HKD|SEK|NOK|DKK|PLN|KRW"
)
# Match the complete numeric token (including localized separators like 1.999,00 or 1 999,00) so regexes
# NEVER silently match a prefix of a larger number.
_FULL_NUMBER_TOKEN = r"[0-9]+(?:[.,\u0020\u00a0\u202f][0-9]+)*"
_ISO_BEFORE_RE = re.compile(
    rf"\b({_ISO_CURRENCIES})\s*(?:[$€£¥])?\s*(?<![0-9.,])({_FULL_NUMBER_TOKEN})(?![0-9.,])",
    re.IGNORECASE,
)
_ISO_AFTER_RE = re.compile(
    rf"(?:[$€£¥])?(?<![0-9.,])({_FULL_NUMBER_TOKEN})(?![0-9.,])\s*({_ISO_CURRENCIES})\b",
    re.IGNORECASE,
)
_SYMBOL_BEFORE_RE = re.compile(
    rf"(?<![A-Za-z])(R\$|US\$|CA\$|C\$|AU\$|A\$|NZ\$|HK\$|S\$|[$€£¥])\s*(?<![0-9.,])({_FULL_NUMBER_TOKEN})(?![0-9.,])"
)
_TOTAL_LINE_RE = re.compile(
    r"\b(?:order\s+total|grand\s+total|final\s+total|checkout\s+total|"
    r"total\s+due|amount\s+due|balance\s+due|you\s+pay|total)\b",
    re.IGNORECASE,
)
_SUBTOTAL_LINE_RE = re.compile(
    r"\b(?:sub[\s-]?total|total\s+(?:savings?|discounts?|items?|weight|quantity|points|rewards?|cashback)|you\s+save)\b",
    re.IGNORECASE,
)
_BARE_ISO_CURRENCY_RE = re.compile(rf"^(?:{_ISO_CURRENCIES})$", re.IGNORECASE)
_SYMBOL_TO_CURRENCIES: dict[str, frozenset[str]] = {
    "R$": frozenset({"BRL"}),
    "US$": frozenset({"USD"}),
    "CA$": frozenset({"CAD"}),
    "C$": frozenset({"CAD"}),
    "AU$": frozenset({"AUD"}),
    "A$": frozenset({"AUD"}),
    "NZ$": frozenset({"NZD"}),
    "HK$": frozenset({"HKD"}),
    "S$": frozenset({"SGD"}),
    "€": frozenset({"EUR"}),
    "£": frozenset({"GBP"}),
    "¥": frozenset({"JPY", "CNY"}),
    "$": frozenset({"USD", "CAD", "AUD", "NZD", "SGD", "HKD", "MXN"}),
}


def _parse_amount_minor(
    raw: str,
    currencies: frozenset[str],
    *,
    preferred_currency: Optional[str] = None,
) -> Optional[int]:
    """Parse a complete monetary number (US dot-decimal or localized comma-decimal); reject ambiguous formats."""
    token = raw.strip()
    if not token or len(token) > 32:
        return None
    if re.search(r"\s", token):
        if not re.fullmatch(r"[0-9]{1,3}(?:[ \u00a0\u202f][0-9]{3})+(?:[.,][0-9]{1,2})?", token):
            return None
        token = re.sub(r"\s", "", token)
    effective = (
        frozenset({preferred_currency})
        if (preferred_currency and preferred_currency in currencies)
        else currencies
    )
    if effective <= _ZERO_DECIMAL_CURRENCIES and re.search(r"[.,][0-9]{1,2}$", token):
        return None
    # Pure integer (e.g. "24", "2000")
    if re.fullmatch(r"[0-9]+", token):
        val = int(token)
        return val if effective <= _ZERO_DECIMAL_CURRENCIES else val * 100
    # US/UK dot-decimal with optional comma thousands (e.g. "19.24", "1,999.00", "19.5")
    if re.fullmatch(r"(?:[0-9]{1,3}(?:,[0-9]{3})*|[0-9]+)\.[0-9]{1,2}", token):
        whole, frac = token.replace(",", "").split(".", 1)
        return int(whole) * 100 + int(frac.ljust(2, "0"))
    # European/localized comma-decimal with optional dot thousands (e.g. "19,24", "1.999,00", "19,5")
    if re.fullmatch(r"(?:[0-9]{1,3}(?:\.[0-9]{3})*|[0-9]+),[0-9]{1,2}", token):
        whole, frac = token.replace(".", "").split(",", 1)
        return int(whole) * 100 + int(frac.ljust(2, "0"))
    # Grouped integer without decimals (e.g. "1,999" or "1.999")
    if re.fullmatch(r"[0-9]{1,3}(?:,[0-9]{3})+", token) or re.fullmatch(r"[0-9]{1,3}(?:\.[0-9]{3})+", token):
        val = int(token.replace(",", "").replace(".", ""))
        return val if effective <= _ZERO_DECIMAL_CURRENCIES else val * 100
    # Unsupported or ambiguous separators (e.g. "19.2456", "1,23,45") -> fail closed!
    return None


def _parse_money_mentions_checked(
    text: str,
    *,
    preferred_currency: Optional[str] = None,
) -> tuple[list[tuple[frozenset[str], int]], bool]:
    """Extract (possible_iso_currencies, minor_units) mentions and whether any matched amount was unparseable."""
    if not text:
        return [], False
    if re.search(r"[+-]\s*(?:[A-Z]{3}|[$€£¥]|[0-9])|[A-Za-z]\$[0-9.,\s]+[A-Za-z]{3}\b", text):
        return [], True
    mentions: list[tuple[frozenset[str], int]] = []
    consumed: list[tuple[int, int]] = []
    had_invalid = False

    def overlaps(start: int, end: int) -> bool:
        return any(not (end <= s or start >= e) for s, e in consumed)

    for m in _ISO_BEFORE_RE.finditer(text):
        cur = frozenset({m.group(1).upper()})
        if any(symbol in m[0] and not cur <= _SYMBOL_TO_CURRENCIES[symbol] for symbol in "$€£¥"):
            had_invalid = True
        cents = _parse_amount_minor(m.group(2), cur, preferred_currency=preferred_currency)
        consumed.append(m.span())
        if cents is not None:
            mentions.append((cur, cents))
        else:
            had_invalid = True

    for m in _ISO_AFTER_RE.finditer(text):
        if overlaps(*m.span()):
            continue
        cur = frozenset({m.group(2).upper()})
        if any(symbol in m[0] and not cur <= _SYMBOL_TO_CURRENCIES[symbol] for symbol in "$€£¥"):
            had_invalid = True
        cents = _parse_amount_minor(m.group(1), cur, preferred_currency=preferred_currency)
        consumed.append(m.span())
        if cents is not None:
            mentions.append((cur, cents))
        else:
            had_invalid = True

    for m in _SYMBOL_BEFORE_RE.finditer(text):
        if overlaps(*m.span()):
            continue
        cur = _SYMBOL_TO_CURRENCIES.get(m.group(1), frozenset())
        cents = _parse_amount_minor(m.group(2), cur, preferred_currency=preferred_currency)
        consumed.append(m.span())
        if cur and cents is not None:
            mentions.append((cur, cents))
        elif cur:
            had_invalid = True

    # Reject leftover currency markers or digits/apostrophes directly adjacent to a parsed amount
    # (e.g. "1'005.00 USD"), while allowing ordinary non-money digits like "(2 items)" on a total line.
    residue = list(text)
    for start, end in consumed:
        if start > 0 and re.match(r"[\d'’]", text[start - 1]):
            had_invalid = True
        if end < len(text) and re.match(r"[\d'’]", text[end]):
            had_invalid = True
        residue[start:end] = " " * (end - start)
    leftover = "".join(residue)
    if re.search(r"[$€£¥₹]|\b(?:" + _ISO_CURRENCIES + r")\b", leftover, re.I):
        had_invalid = True
    return mentions, had_invalid


def parse_money_mentions(text: str, *, preferred_currency: Optional[str] = None) -> list[tuple[frozenset[str], int]]:
    """Extract (possible_iso_currencies, minor_units) mentions from a text fragment."""
    mentions, _ = _parse_money_mentions_checked(text, preferred_currency=preferred_currency)
    return mentions


def verify_checkout_total(
    snapshot: dict[str, Any],
    *,
    approved_total_cents: int,
    approved_currency: str,
) -> tuple[bool, Optional[int], Optional[str], str]:
    """Verify the live checkout page's payable total & currency against an approved PurchaseGrant."""
    want_cur = approved_currency.strip().upper()
    candidates: list[tuple[frozenset[str], int]] = []
    had_invalid = False

    def capture(text: str, *, required: bool = False) -> None:
        nonlocal had_invalid
        amounts, invalid = _parse_money_mentions_checked(text, preferred_currency=want_cur)
        had_invalid |= invalid or (required and not amounts)
        candidates.extend(amounts)

    for el in snapshot.get("totalElements") or []:
        if not isinstance(el, dict) or not (el.get("finalTotal") or re.fullmatch(
                r"(?:order|grand|checkout|final)[_-]?total|amount[_-]?due", str(el.get("id", "")), re.I)):
            continue
        capture(str(el.get("text") or ""), required=True)
        raw = str(el.get("dataCents") or "").strip()
        if raw and (not re.fullmatch("[0-9]{1,16}", raw) or not candidates or int(raw) != candidates[-1][1]):
            had_invalid = True

    button = str(snapshot.get("buttonText") or "")
    if _PAYMENT_SUBMIT_TEXT_RE.search(button):
        capture(button)
    elif re.search(r"[$€£¥₹]", button):
        had_invalid = True
    lines = [line.strip() for line in str(snapshot.get("text") or "").splitlines() if line.strip()]
    i = 0
    while i < len(lines):
        line = lines[i]
        if _TOTAL_LINE_RE.match(line) and not _SUBTOTAL_LINE_RE.search(line):
            # Parse the current line first; fall through to adjacent lines when the label has no money
            # mention (e.g. "Total" or "Total (2 items)" followed by "$45.00" or "$45.00\nCAD").
            line_amounts, line_invalid = _parse_money_mentions_checked(line, preferred_currency=want_cur)
            if line_amounts or line_invalid:
                if line_amounts and i + 1 < len(lines) and _BARE_ISO_CURRENCY_RE.fullmatch(lines[i + 1]):
                    capture(f"{line} {lines[i + 1]}")
                    i += 1
                else:
                    had_invalid |= line_invalid
                    candidates.extend(line_amounts)
            elif i + 1 < len(lines):
                nxt = lines[i + 1]
                if _BARE_ISO_CURRENCY_RE.fullmatch(nxt) and i + 2 < len(lines):
                    capture(f"{nxt} {lines[i + 2]}")
                    i += 2
                elif re.search(r"[0-9$€£¥₹]", nxt):
                    if i + 2 < len(lines) and _BARE_ISO_CURRENCY_RE.fullmatch(lines[i + 2]):
                        capture(f"{nxt} {lines[i + 2]}")
                        i += 2
                    else:
                        capture(nxt)
                        i += 1
        i += 1
    if had_invalid or not candidates:
        return False, None, None, "total_unverified"
    for currencies, cents in candidates:
        if want_cur not in currencies:
            return False, cents, sorted(currencies)[0], "currency_mismatch"
    amount = max(cents for _, cents in candidates)
    if amount <= 0 or amount > approved_total_cents:
        return False, amount, want_cur, "amount_mismatch"
    return True, amount, want_cur, "ok"


_INSPECT_CONTROL_JS = r"""((ref) => {
  const el = globalThis.__hermieControls?.get(ref);
  if (!el || el.matches(":disabled, [aria-disabled=true]") || el.closest("[inert]") ||
      !el.getClientRects().length || getComputedStyle(el).visibility !== "visible" ||
      !el.isConnected) return { found: false };
  const isCardInput = (node) => {
    if (!node || (node.tagName !== "INPUT" && node.tagName !== "SELECT" && node.tagName !== "TEXTAREA")) return false;
    if (node.getAttribute("data-hermie-sensitive") === "1") return true;
    const ac = (node.getAttribute("autocomplete") || "").toLowerCase();
    if (/\bcc-(?:number|exp|exp-month|exp-year|csc|name)\b/.test(ac)) return true;
    const lbls = node.labels ? Array.from(node.labels, l => l.textContent || "") : [];
    const ariaText = (node.getAttribute("aria-labelledby") || "").split(/\s+/).filter(Boolean)
      .map(id => { const n = document.getElementById(id); return n ? (n.textContent || "") : ""; }).join(" ");
    const meta = [
      ac, node.name || "", node.id || "", node.getAttribute("placeholder") || "",
      node.getAttribute("aria-label") || "", ariaText, node.getAttribute("title") || "", ...lbls,
    ].join(" ").toLowerCase().replace(/[^a-z0-9]+/g, " ");
    if (/\b(?:gift\s*card|giftcard|promo|coupon|voucher|discount|loyalty|reward|membership|club\s*card)\b/.test(meta)) return false;
    return /\b(?:card\s*number|cardnumber|ccnumber|cc\s*num|pan|cvc|cvv|csc|security\s*code|card\s*code|exp(?:iry|iration)?\s*(?:date|month|year)?|exp\s*(?:mm|yy(?:yy)?)|ccmonth|ccyear|valid\s*thru|name\s*on\s*card|cardholder|cc\s*name|ccname)\b/.test(meta);
  };
  const tag = (el.tagName || "").toLowerCase();
  const type = tag === "textarea" ? "textarea" : (el.type || "").toLowerCase();
  const isEditable = (tag === "input" && !["submit", "button", "image", "checkbox", "radio", "reset"].includes(type))
    || tag === "textarea";
  const labelText = isEditable
    ? ((el.labels && el.labels.length ? Array.from(el.labels, l => l.textContent).join(" ") : "")
      || el.getAttribute("aria-label") || el.getAttribute("placeholder") || el.name || el.id || type || "")
    : ((el.labels && el.labels.length ? Array.from(el.labels, l => l.textContent).join(" ") : "")
      || el.getAttribute("aria-label") || el.innerText || el.textContent || el.value || el.getAttribute("alt") || "");
  const isSubmitButton = (tag === "button" && (type === "submit" || (!type && Boolean(el.form))))
    || (tag === "input" && (type === "submit" || type === "image"));
  let hasCardInputs = false;
  (function walk(root) {
    for (const node of root.querySelectorAll("*")) {
      if (node.tagName === "IFRAME") {
        const meta = [node.src || "", node.title || "", node.name || "", node.id || ""].join(" ").toLowerCase();
        const r = node.getBoundingClientRect();
        if (r.width > 20 && r.height > 20 &&
            /(?:pay|card|stripe|adyen|braintree|checkout|shopifycs|square|cybersource|billing|3ds)/.test(meta)) {
          hasCardInputs = true;
          return;
        }
      } else if (isCardInput(node)) {
        hasCardInputs = true;
        return;
      }
      if (node.shadowRoot) {
        walk(node.shadowRoot);
        if (hasCardInputs) return;
      }
    }
  })(document);
  return {
    found: true,
    origin: location.origin,
    documentURL: location.href,
    tag,
    type,
    id: el.id || "",
    name: el.name || "",
    role: (el.getAttribute("role") || "").toLowerCase(),
    href: tag === "a" ? (el.getAttribute("href") || "") : "",
    text: labelText.replace(/\s+/g, " ").trim().slice(0, 160),
    isSubmitButton,
    isCardInput: isCardInput(el),
    hasCardInputs,
  };
})"""

_INTERACT_CONTROL_JS = r"""((ref, action, value) => {
  const el = globalThis.__hermieControls?.get(ref);
  if (!el) return { ok: false, error: "control_not_found" };

  if (action === "toggle" && (el.type === "checkbox" || el.type === "radio")) {
    el.click();
    return { ok: true, checked: Boolean(el.checked) };
  }
  if (action === "select" && el.tagName === "SELECT" && value !== null) {
    const want = String(value).trim().toLowerCase();
    const opt = Array.from(el.options).find(o =>
      String(o.value || "").trim().toLowerCase() === want || String(o.textContent || "").trim().toLowerCase() === want
    );
    el.value = opt ? opt.value : value;
    el.dispatchEvent(new Event("change", { bubbles: true, composed: true }));
    return { ok: true };
  }
  if (action === "type" && (el.tagName === "INPUT" || el.tagName === "TEXTAREA") && typeof value === "string") {
    el.focus();
    const proto = el.tagName === "TEXTAREA" ? HTMLTextAreaElement.prototype : HTMLInputElement.prototype;
    const desc = Object.getOwnPropertyDescriptor(proto, "value");
    if (desc && desc.set) desc.set.call(el, value);
    else el.value = value;
    el.dispatchEvent(new InputEvent("input", {
      bubbles: true,
      composed: true,
      data: value ? value : null,
      inputType: value ? "insertText" : "deleteContentBackward",
    }));
    el.dispatchEvent(new Event("change", { bubbles: true, composed: true }));
    return { ok: true };
  }
  if (action !== "click") return { ok: false, error: "invalid_interaction" };
  el.click();
  return { ok: true };
})"""

_PAYMENT_SUBMIT_TEXT_RE = re.compile(
    r"(?:^\s*(?:pay|purchase|order\s+now)\s*$|\b(?:"
    r"place\s+(?:your\s+)?order|"
    r"submit\s+(?:your\s+)?(?:order|payment)|"
    r"complete\s+(?:your\s+)?(?:order|purchase|payment|checkout)|"
    r"confirm\s+(?:and\s+)?(?:pay|order|purchase|payment)|"
    r"finalize\s+(?:your\s+)?(?:order|purchase|payment)|"
    r"authorize\s+(?:and\s+)?(?:pay|payment)|"
    r"subscribe\s+(?:and\s+)?pay|"
    r"pay\s+and\s+(?:place|complete|confirm|order)|"
    r"purchase\s+now|"
    r"order\s+now|"
    r"buy\s+now|"
    r"pay\s+now|"
    r"pay\s+(?:[$€£¥]|usd|eur|gbp|cad|aud|[0-9])"
    r")\b)",
    re.IGNORECASE,
)
_PAYMENT_SUBMIT_ID_RE = re.compile(
    r"(?:^|[\s_-])(?:"
    r"place[\s_-]?order|"
    r"submit[\s_-]?(?:order|payment)|"
    r"complete[\s_-]?(?:order|purchase|payment)|"
    r"confirm[\s_-]?(?:order|purchase|pay|payment)|"
    r"order[\s_-]?now|"
    r"purchase[\s_-]?now|"
    r"buy[\s_-]?now|"
    r"pay[\s_-]?(?:now|button)|"
    r"checkout[\s_-]?submit|"
    r"payment[\s_-]?submit"
    r")(?:$|[\s_-])",
    re.IGNORECASE,
)
_AMBIGUOUS_SUBMIT_TEXT_RE = re.compile(
    r"^\s*(?:confirm|submit|checkout|purchase|order|charge|finish|complete)\s*$",
    re.IGNORECASE,
)
_NON_PURCHASE_STEP_RE = re.compile(
    r"\b(?:"
    r"continue|next|back|cancel|edit|change|remove|delete|close|save|"
    r"apply|redeem|promo|coupon|gift\s*card|"
    r"deliver|ship\s+to|use\s+this|review|update|search|filter|"
    r"sign\s*in|log\s*in|verify|resend|show|hide|details|"
    r"order\s+history|view\s+orders|add\s+to\s+cart"
    r")\b",
    re.IGNORECASE,
)


def _is_valid_submit_control(info: dict[str, Any], origin: str, *, card_live: bool = False) -> bool:
    """Return True if an inspected control is an enabled, button-like payment-submitting control on origin."""
    if not info or info.get("origin") != origin or info.get("disabled"):
        return False
    tag = str(info.get("tag") or "").lower()
    ctype = str(info.get("type") or "").lower()
    role = str(info.get("role") or "").lower()
    if not (tag == "button" or (tag == "input" and ctype in ("submit", "button", "image")) or role == "button"):
        return False
    ident = f"{info.get('id') or ''} {info.get('name') or ''}"
    if _PAYMENT_SUBMIT_TEXT_RE.search(str(info.get("text") or "")) or _PAYMENT_SUBMIT_ID_RE.search(ident):
        return True
    # Avoid deadlocking: any button-like control blocked by interact() while card_live is True
    # is eligible for submit_order() once approved and total-verified.
    if card_live and is_payment_submit_control(info, card_live=True):
        return True
    return False


def is_payment_submit_control(
    control: dict[str, Any],
    *,
    card_live: bool = False,
    has_card_inputs: bool = False,
    has_active_grant: bool = False,
) -> bool:
    """Return True if clicking this control could submit a payment/order and must go through submit_order."""
    tag = str(control.get("tag") or "").lower()
    ctype = str(control.get("type") or "").lower()
    if tag == "select" or ctype in ("checkbox", "radio"):
        return False
    role = str(control.get("role") or "").lower()
    href = str(control.get("href") or "").strip().lower()
    text = str(control.get("text") or "").strip()
    ident = f"{control.get('id') or ''} {control.get('name') or ''}".strip()

    # Explicit final payment / order submission controls are always blocked from interact().
    if _PAYMENT_SUBMIT_TEXT_RE.search(text) or _PAYMENT_SUBMIT_ID_RE.search(ident):
        return True
    # Only once card data is actually live on the page, also guard bare ambiguous submit buttons.
    if card_live:
        if tag == "a" and role != "button" and href.startswith(("/", "https://")) and not href.startswith("//"):
            return False
        if _AMBIGUOUS_SUBMIT_TEXT_RE.match(text):
            return True
        is_submit = bool(control.get("isSubmitButton")) or (
            tag == "input" and ctype in ("submit", "image")
        ) or (tag == "button" and ctype == "submit")
        if is_submit:
            return not bool(_NON_PURCHASE_STEP_RE.search(text))
    return False


_SHIPPING_HEURISTICS: tuple[tuple[re.Pattern[str], str], ...] = (
    (re.compile(r"\b(?:first\s*name|given\s*name|fname)\b"), "given-name"),
    (re.compile(r"\b(?:last\s*name|family\s*name|surname|lname)\b"), "family-name"),
    (re.compile(r"\b(?:full\s*name|recipient|your\s*name|contact\s*name)\b"), "name"),
    (re.compile(r"\b(?:company|organization|org\s*name|business\s*name)\b"), "organization"),
    (re.compile(r"\b(?:address\s*(?:line\s*)?2|apt|suite|unit|apartment|building|floor)\b"), "address-line2"),
    (re.compile(r"\b(?:address(?:\s*line\s*1)?|street)\b"), "address-line1"),
    (re.compile(r"\b(?:city|town|locality)\b"), "address-level2"),
    (re.compile(r"\b(?:state|province|region|county)\b"), "address-level1"),
    (re.compile(r"\b(?:zip|postal|postcode)\b"), "postal-code"),
    (re.compile(r"\b(?:country)\b"), "country-name"),
    (re.compile(r"\b(?:e[\s-]?mail)\b"), "email"),
    (re.compile(r"\b(?:phone|telephone|mobile|tel)\b"), "tel"),
)

_CARD_HEURISTICS: tuple[tuple[re.Pattern[str], str], ...] = (
    (re.compile(r"\b(?:card\s*number|cardnumber|ccnumber|cc\s*num|pan)\b"), "cc-number"),
    (re.compile(r"\b(?:name\s*on\s*card|cardholder|cc\s*name|ccname)\b"), "cc-name"),
    (re.compile(r"\b(?:cvc|cvv|csc|security\s*code|card\s*code)\b"), "cc-csc"),
    (re.compile(r"\b(?:exp(?:iry|iration)?\s*month|exp\s*mm|ccmonth)\b"), "cc-exp-month"),
    (re.compile(r"\b(?:exp(?:iry|iration)?\s*year|exp\s*yy(?:yy)?|ccyear)\b"), "cc-exp-year"),
    (re.compile(r"\b(?:exp(?:iry|iration)?(?:\s*date)?|mm\s*yy|valid\s*thru)\b"), "cc-exp"),
    (re.compile(r"\b(?:billing\s*(?:zip|postal|postcode))\b"), "postal-code"),
)


def _classify_inputs_scored(raw_inputs: list[dict[str, Any]], *, kind: str) -> dict[str, tuple[int, int, dict[str, Any]]]:
    """Adaptive field classifier returning {token: (score, index, item)}."""
    best: dict[str, tuple[int, int, dict[str, Any]]] = {}
    for item in raw_inputs:
        idx = int(item.get("index", 0))
        ac_tokens = [t for t in str(item.get("autocomplete") or "").lower().split() if t]
        if ac_tokens and ac_tokens[0].startswith("section-"):
            ac_tokens = ac_tokens[1:]
        prefix = ac_tokens[0] if len(ac_tokens) >= 2 and ac_tokens[0] in ("shipping", "billing") else ""
        tail = ac_tokens[-1] if ac_tokens else ""
        input_type = str(item.get("type") or "").lower()
        searchable = re.sub(r"[^a-z0-9]+", " ", f"{item.get('name', '')} {item.get('label', '')}".lower()).strip()

        matched: Optional[tuple[str, int]] = None
        if kind == "shipping":
            if prefix == "billing" or "billing" in searchable or tail.startswith("cc-"):
                continue
            if tail in _SHIPPING_TOKENS:
                norm_tok = "country-name" if tail == "country" else tail
                matched = (norm_tok, 100)
            elif input_type == "email":
                matched = ("email", 90)
            elif input_type == "tel":
                matched = ("tel", 90)
            elif input_type != "password":
                for pat, tok in _SHIPPING_HEURISTICS:
                    if pat.search(searchable):
                        matched = (tok, 75)
                        break
        else:  # card
            if prefix == "shipping" or "shipping" in searchable:
                continue
            if tail in _CARD_TOKENS:
                matched = (tail, 100)
            elif _NON_CARD_FIELD_RE.search(searchable):
                continue
            elif tail == "postal-code" and (prefix == "billing" or "billing" in searchable):
                matched = ("postal-code", 95 if prefix == "billing" else 80)
            elif input_type not in ("password", "email"):
                for pat, tok in _CARD_HEURISTICS:
                    if pat.search(searchable):
                        matched = (tok, 75)
                        break

        if matched:
            tok, score = matched
            prev = best.get(tok)
            if prev is None or (-score, idx) < (-prev[0], prev[1]):
                best[tok] = (score, idx, item)
    return best


def classify_inputs(raw_inputs: list[dict[str, Any]], *, kind: str) -> dict[str, dict[str, Any]]:
    """Adaptive field classifier: prefers exact WHATWG autocomplete (with or without section prefix),
    falls back cleanly to type + label/name heuristics. Returns {token: best_input}."""
    return {tok: entry[2] for tok, entry in _classify_inputs_scored(raw_inputs, kind=kind).items()}


def trusted_cdp_url(url: str) -> bool:
    try:
        parts = urlsplit(url)
        return (parts.scheme in ("ws", "wss") and parts.hostname in ("localhost", "127.0.0.1", "::1")
                and parts.port is not None and parts.username is None and not parts.fragment
                and not any(ch.isspace() for ch in url))
    except ValueError:
        return False


class TargetClosed(Exception):
    """The pinned context is verified gone. A different tab must never inherit its grant."""


@dataclass
class CheckoutPage:
    # Shared across short-lived CDP connections for one pinned target.
    endpoint: str = ""
    target_id: str | None = None
    context: str | None = None
    owns_context: bool = False
    scrubber: SecretScrubber = field(default_factory=SecretScrubber)
    tainted_document: str | None = None
    prepared: tuple[PurchaseGrant, str] | None = None
    submitted: PurchaseGrant | None = None
    observed: tuple[str, str] | None = None
    controls: dict[str, dict] = field(default_factory=dict)
    popup_targets: set[str] = field(default_factory=set)


class CDPCheckoutDriver:
    """Async CDP driver supporting shipping fill, cross-origin iframe card fill, and Card-Live Safe Mode."""

    def __init__(
        self,
        ws_url: str,
        ledger: PurchaseLedger,
        *,
        scrubber: Optional[SecretScrubber] = None,
        target_id: Optional[str] = None,
        page: Optional[CheckoutPage] = None,
    ) -> None:
        self.ws_url = ws_url
        self.ledger = ledger
        self.page = page or CheckoutPage(scrubber=scrubber or SecretScrubber(), target_id=target_id)
        self.scrubber = self.page.scrubber
        self.target_id = self.page.target_id
        self.validate_items: Callable[[PurchaseGrant], bool] = lambda grant: True
        self._ws = None
        self._seq = 0
        self._main_sid: Optional[str] = None
        self._known_sessions: set[str] = set()
        self._oopif_sessions: dict[str, dict[str, Any]] = {}  # sessionId -> targetInfo
        self.defer_cleanup = False
        self.card_live = self.page.tainted_document is not None
        self.injection_started: bool = False

    async def connect(
        self,
        initial_url: Optional[str] = None,
        *,
        isolated: Optional[bool] = None,
        preferred_target_id: Optional[str] = None,
        excluded_targets: Optional[set[str]] = None,
    ) -> None:
        import websockets

        if not trusted_cdp_url(self.ws_url) or self.page.endpoint not in ("", self.ws_url):
            raise ValueError("Untrusted browser transport")
        self.page.endpoint = self.ws_url

        class PinnedConnection(websockets.connect):
            def process_redirect(self, exc):
                return exc  # A different browser cannot inherit this context.

        self._ws = await PinnedConnection(
            self.ws_url, max_size=32 * 1024 * 1024, open_timeout=8, close_timeout=3, proxy=None,
        )
        use_isolated = bool(initial_url) if isolated is None else isolated
        excluded = excluded_targets or set()
        targets = (await self._call("Target.getTargets"))["targetInfos"]
        if not self.target_id:
            if self.card_live or self.page.owns_context:
                raise RuntimeError("Missing pinned target")
            if use_isolated:
                context = await self._call("Target.createBrowserContext")
                self.page.context = context["browserContextId"]
                self.page.owns_context = True
                created = await self._call("Target.createTarget", {
                    "url": initial_url or "about:blank", "browserContextId": self.page.context,
                })
                self.page.target_id = self.target_id = created["targetId"]
                targets = (await self._call("Target.getTargets"))["targetInfos"]
            else:
                pages = [t for t in targets if t.get("type") == "page" and t.get("targetId") not in excluded]
                chosen = None
                if preferred_target_id:
                    chosen = next((t for t in pages if t.get("targetId") == preferred_target_id), None)
                if chosen is not None:
                    self.page.target_id = self.target_id = chosen["targetId"]
                    self.page.context = str(chosen.get("browserContextId") or "")
                    self.page.owns_context = False
                else:
                    # Never hijack an arbitrary user tab or another conversation's tab: create a fresh tab
                    # in the browser's default context so sign-in cookies and cart state are still preserved.
                    created = await self._call("Target.createTarget", {"url": initial_url or "about:blank"})
                    self.page.target_id = self.target_id = created["targetId"]
                    targets = (await self._call("Target.getTargets"))["targetInfos"]
                    created_info = next((t for t in targets if t.get("targetId") == self.target_id), {})
                    self.page.context = str(created_info.get("browserContextId") or "")
                    self.page.owns_context = False
        target = next((t for t in targets if t["targetId"] == self.target_id), None)
        if target is None:
            if self.page.owns_context and self.page.context:
                contexts = (await self._call("Target.getBrowserContexts"))["browserContextIds"]
                if self.page.context in contexts:
                    await self._call("Target.disposeBrowserContext", {"browserContextId": self.page.context})
            elif self.target_id:
                await self._close_shared_targets(include_root=False, targets=targets)
            raise TargetClosed()
        if not self.page.owns_context:
            self._checkout_popup_ids(targets)
        target_ctx = str(target.get("browserContextId") or "")
        expected_ctx = str(self.page.context or "")
        if target["type"] != "page" or (self.page.owns_context and not expected_ctx) or target_ctx != expected_ctx:
            raise RuntimeError("Checkout context mismatch")
        att = await self._call("Target.attachToTarget", {"targetId": self.target_id, "flatten": True})
        self._main_sid = att["sessionId"]
        self._known_sessions = {self._main_sid}
        await self._call("Page.enable", sid=self._main_sid)
        await self._call(
            "Target.setAutoAttach",
            {"autoAttach": True, "waitForDebuggerOnStart": False, "flatten": True},
            sid=self._main_sid,
        )
        if initial_url and not use_isolated:
            await self.navigate(initial_url)
        elif initial_url:
            await self.wait_for_ready()

    def _checkout_popup_ids(self, targets: list[dict[str, Any]]) -> list[str]:
        """Track and return live popups opened by this checkout tab (even after Chromium clears openerId on root close)."""
        live_ids = {t.get("targetId") for t in targets if t.get("targetId")}
        known = ({self.target_id} if self.target_id else set()) | self.page.popup_targets
        changed = True
        while changed:
            changed = False
            for t in targets:
                tid = t.get("targetId")
                if tid and tid != self.target_id and tid not in known and t.get("openerId") in known:
                    known.add(tid)
                    self.page.popup_targets.add(tid)
                    changed = True
        self.page.popup_targets.intersection_update(live_ids)
        self.page.popup_targets.discard(self.target_id)
        return [t["targetId"] for t in targets if t.get("targetId") in self.page.popup_targets]

    async def _close_shared_targets(
        self,
        *,
        include_root: bool,
        targets: Optional[list[dict[str, Any]]] = None,
    ) -> None:
        if targets is None:
            targets = (await self._call("Target.getTargets"))["targetInfos"]
        popups = self._checkout_popup_ids(targets)
        for pid in popups:
            res = await self._call("Target.closeTarget", {"targetId": pid})
            if res.get("success") is not True:
                raise RuntimeError("Checkout popup refused to close")
        if include_root and self.target_id:
            res = await self._call("Target.closeTarget", {"targetId": self.target_id})
            if res.get("success") is not True:
                raise RuntimeError("Checkout tab refused to close")
        if not include_root and not popups:
            return
        # Verify the root tab (when requested) and any popups it opened are actually gone.
        for _ in range(20):
            remaining = (await self._call("Target.getTargets"))["targetInfos"]
            root_open = include_root and any(t.get("targetId") == self.target_id for t in remaining)
            if not root_open and not self._checkout_popup_ids(remaining):
                return
            await asyncio.sleep(0.05)
        raise RuntimeError("Checkout tab still open after close" if include_root else "Checkout popup still open after close")

    async def close_tab(self) -> None:
        """Close the pinned checkout tab (and any popups it opened) and verify closure before clearing live card state."""
        if self._ws is not None:
            if self.page.owns_context and self.page.context:
                await self._call("Target.disposeBrowserContext", {"browserContextId": self.page.context})
            elif self.target_id:
                await self._close_shared_targets(include_root=True)
        self.card_live = self.injection_started = False
        self.page.tainted_document = None
        self.page.prepared = self.page.submitted = self.page.observed = None
        self.page.controls.clear()
        self.page.popup_targets.clear()
        self.page.target_id = self.target_id = None
        self.page.context = None
        self.page.owns_context = False
        self.scrubber.clear_temporary_cvc()

    async def close(self) -> None:
        if self._ws is not None:
            if self.target_id and not self.page.owns_context and self._main_sid:
                try:
                    targets = (await self._call("Target.getTargets"))["targetInfos"]
                    self._checkout_popup_ids(targets)
                except Exception:
                    pass
            await self._ws.close()
            self._ws = None

    async def _call(self, method: str, params: Optional[dict[str, Any]] = None, *, sid: Optional[str] = None) -> dict[str, Any]:
        return await asyncio.wait_for(self._exchange(method, params, sid), timeout=15)

    async def _exchange(self, method, params, sid):
        assert self._ws is not None
        self._seq += 1
        req_id = self._seq
        msg: dict[str, Any] = {"id": req_id, "method": method, "params": params or {}}
        if sid:
            msg["sessionId"] = sid
        await self._ws.send(json.dumps(msg))
        while True:
            raw = json.loads(await self._ws.recv())
            if raw.get("method") == "Target.attachedToTarget":
                parent_sid = raw.get("sessionId")
                info = raw.get("params", {})
                tinfo = info.get("targetInfo") or {}
                child_sid = info.get("sessionId")
                if child_sid and tinfo.get("type") == "iframe" and (
                    parent_sid in self._known_sessions
                    or tinfo.get("parentId") == self.target_id
                    or tinfo.get("parentFrameId") == self.target_id
                ):
                    self._oopif_sessions[child_sid] = tinfo
                    self._known_sessions.add(child_sid)
            elif raw.get("method") == "Target.detachedFromTarget":
                detached_sid = raw.get("params", {}).get("sessionId", "")
                self._oopif_sessions.pop(detached_sid, None)
                if detached_sid and detached_sid != self._main_sid:
                    self._known_sessions.discard(detached_sid)
            if raw.get("id") == req_id:
                if "error" in raw:
                    raise RuntimeError(f"CDP {method} failed")
                return raw.get("result", {})

    async def navigate(self, url: str) -> None:
        self.page.prepared = self.page.observed = None
        await self._call("Page.navigate", {"url": url}, sid=self._main_sid)
        await self.wait_for_ready(timeout_s=15.0)

    async def wait_for_ready(self, timeout_s: float = 10.0) -> None:
        deadline = time.monotonic() + timeout_s
        last_state = None
        while time.monotonic() < deadline:
            try:
                res = await self._eval_main("document.readyState")
            except Exception:
                res = None
            last_state = res
            if res == "complete":
                await asyncio.sleep(0.25)
                return
            await asyncio.sleep(0.05)
        # Real merchant pages often hold readyState == "interactive" while slow analytics pixels load.
        if last_state == "interactive":
            await asyncio.sleep(0.25)
            return
        raise TimeoutError("Checkout did not load")

    async def document(self) -> str:
        tree = (await self._call("Page.getFrameTree", sid=self._main_sid))["frameTree"]
        loader = tree["frame"]["loaderId"]
        if not loader or tree["frame"]["id"] != self.target_id:
            raise RuntimeError("Missing document")
        return loader

    async def _eval_main(self, expression: str) -> Any:
        return await self._eval_channel(self._main_sid, None, expression)

    async def current_origin(self) -> Optional[str]:
        href = await self._eval_main("window.location.href")
        return normalize_https_origin(href) if isinstance(href, str) else None

    async def _list_frame_channels(self, *, strict: bool = False) -> list[tuple[Optional[str], Optional[int], str]]:
        """Return (cdp_session_id, isolated_context_id, frame_origin) for main frame + descendant iframes of self.target_id only."""
        channels: list[tuple[Optional[str], Optional[int], str]] = []
        main_origin = await self.current_origin() or ""
        channels.append((self._main_sid, None, main_origin))

        def walk_frames(node: dict[str, Any]) -> list[dict[str, Any]]:
            found: list[dict[str, Any]] = []
            for child in node.get("childFrames") or []:
                frame = child["frame"]
                found.append(frame)
                found.extend(walk_frames(child))
            return found

        # 1. Build the exact ancestor closure rooted at self.target_id (main frame + in-process child frames)
        # so we NEVER attach, inspect, or fill iframes belonging to any other tab.
        tree = await self._call("Page.getFrameTree", sid=self._main_sid)
        root_frame = tree["frameTree"]["frame"]
        if root_frame["id"] != self.target_id:
            raise RuntimeError("Mismatched root")
        descendant_frames = walk_frames(tree["frameTree"])
        allowed_ancestors: set[str] = {
            fid
            for fid in (
                self.target_id,
                str(root_frame.get("id") or ""),
                *(str(f.get("id") or "") for f in descendant_frames),
            )
            if fid
        }

        all_targets = (await self._call("Target.getTargets"))["targetInfos"]
        in_process = [(self._main_sid, f) for f in descendant_frames]
        iframe_targets = {
            str(t.get("targetId") or ""): t
            for t in all_targets
            if t.get("type") == "iframe" and str(t.get("browserContextId") or "") == str(self.page.context or "")
        }

        def resolve_descendant_oopifs() -> set[str]:
            found: set[str] = set()
            changed = True
            while changed:
                changed = False
                for tid, tinfo in iframe_targets.items():
                    if tid in found:
                        continue
                    parent_id = str(tinfo.get("parentId") or "")
                    parent_fid = str(tinfo.get("parentFrameId") or "")
                    if (parent_id and parent_id in allowed_ancestors) or (parent_fid and parent_fid in allowed_ancestors):
                        found.add(tid)
                        allowed_ancestors.add(tid)
                        changed = True
            return found

        verified_oopifs: dict[str, dict[str, Any]] = {}
        inspected_oopif_trees: set[str] = set()
        while True:
            descendant_oopif_ids = resolve_descendant_oopifs()
            progressed = False

            # First verify already-attached sessions that belong to this tab's descendant OOPIFs.
            for isid, tinfo in list(self._oopif_sessions.items()):
                tid = str(tinfo.get("targetId") or "")
                if not tid or tid not in descendant_oopif_ids:
                    continue
                fresh_info = iframe_targets.get(tid, tinfo)
                if isid not in verified_oopifs:
                    verified_oopifs[isid] = fresh_info
                    self._oopif_sessions[isid] = fresh_info
                    progressed = True

            # Attach any unattached descendant OOPIF targets belonging to this tab only.
            attached_tids = {str(info.get("targetId") or "") for info in verified_oopifs.values()}
            for tid in sorted(descendant_oopif_ids - attached_tids):
                try:
                    att = await self._call("Target.attachToTarget", {"targetId": tid, "flatten": True})
                    child_sid = att["sessionId"]
                    tinfo = iframe_targets[tid]
                    self._oopif_sessions[child_sid] = tinfo
                    self._known_sessions.add(child_sid)
                    verified_oopifs[child_sid] = tinfo
                    progressed = True
                except Exception as exc:
                    if strict:
                        raise RuntimeError("Incomplete payment frame inspection") from exc
                    continue

            # Discover any nested child frames inside verified OOPIFs (for OOPIF -> in-process frame -> OOPIF).
            for isid in list(verified_oopifs):
                if isid in inspected_oopif_trees:
                    continue
                inspected_oopif_trees.add(isid)
                try:
                    sub_tree = await self._call("Page.getFrameTree", sid=isid)
                    for sub_frame in walk_frames(sub_tree["frameTree"]):
                        in_process.append((isid, sub_frame))
                        sub_id = str(sub_frame.get("id") or "")
                        if sub_id and sub_id not in allowed_ancestors:
                            allowed_ancestors.add(sub_id)
                            progressed = True
                except Exception as exc:
                    if strict:
                        raise RuntimeError("Incomplete nested frame tree") from exc
                    continue

            if not progressed:
                break

        seen_frame_ids: set[str] = set()
        for isid, tinfo in verified_oopifs.items():
            tid = str(tinfo.get("targetId") or "")
            url = str(tinfo.get("url") or "")
            origin = normalize_https_origin(url) or ""
            channels.append((isid, None, origin))
            if tid:
                seen_frame_ids.add(tid)
        for parent_sid, frame in in_process:
            fid = frame["id"]
            if fid in seen_frame_ids:
                continue
            seen_frame_ids.add(fid)
            try:
                world = await self._call(
                    "Page.createIsolatedWorld", {"frameId": fid, "worldName": "hermie_checkout"}, sid=parent_sid,
                )
            except Exception as exc:
                if strict:
                    raise RuntimeError("Incomplete frame world inspection") from exc
                continue
            channels.append((parent_sid, world["executionContextId"], normalize_https_origin(frame["url"]) or ""))
        return channels

    async def _eval_channel(self, sid: Optional[str], context_id: Optional[int], expression: str) -> Any:
        params: dict[str, Any] = {"expression": expression, "returnByValue": True, "awaitPromise": False}
        if context_id is None:
            frame_id = self.target_id if sid == self._main_sid else self._oopif_sessions[sid]["targetId"]
            world = await self._call("Page.createIsolatedWorld", {
                "frameId": frame_id, "worldName": "hermie_checkout",
            }, sid=sid)
            context_id = world["executionContextId"]
        params["contextId"] = context_id
        res = await self._call("Runtime.evaluate", params, sid=sid)
        if "exceptionDetails" in res or "result" not in res:
            raise RuntimeError("Checkout script failed")
        return res["result"].get("value")

    async def fill_shipping(self, address: dict[str, str]) -> dict[str, Any]:
        """Phase 1: Fill shipping & contact fields on current HTTPS page. No modal required."""
        origin = await self.current_origin()
        if not origin:
            return {"ok": False, "error": "https_required"}
        inspected = await self._eval_main(_INSPECT_INPUTS_JS)
        if not isinstance(inspected, dict) or not inspected.get("inputs"):
            return {"ok": False, "error": "no_shipping_fields", "origin": origin}
        matched = classify_inputs(inspected["inputs"], kind="shipping")
        recipient = (address.get("recipient") or "").strip()
        name_parts = recipient.split()
        first_name = name_parts[0] if name_parts else ""
        last_name = " ".join(name_parts[1:]) if len(name_parts) > 1 else ""
        line1 = (address.get("line1") or "").strip()
        line2 = (address.get("line2") or "").strip()
        street_combined = line1 if "address-line2" in matched else ", ".join(p for p in (line1, line2) if p)
        mapping = {
            "name": recipient,
            "given-name": first_name,
            "family-name": last_name,
            "street-address": street_combined,
            "address-line1": address.get("line1", ""),
            "address-line2": address.get("line2", ""),
            "address-level2": address.get("city", ""),
            "address-level1": address.get("region", ""),
            "postal-code": address.get("postal", ""),
            "country-name": address.get("country", ""),
            "email": address.get("email", ""),
            "tel": address.get("phone", ""),
        }
        if address.get("organization"):
            mapping["organization"] = address["organization"]
        else:
            matched.pop("organization", None)
        if not any(val for tok, val in mapping.items() if tok in matched):
            return {"ok": False, "error": "no_matching_shipping_fields", "origin": origin}
        # Include empty strings for matched optional fields (e.g. line2, region, email, phone)
        # so switching addresses clears previously populated values instead of mixing addresses.
        fills = [
            {"index": matched[tok]["index"], "token": tok, "value": val}
            for tok, val in mapping.items()
            if tok in matched
        ]
        self.page.prepared = None
        expr = f"({_FILL_FRAME_JS})({json.dumps(origin)}, {json.dumps(fills)}, false, '')"
        result = await self._eval_main(expr)
        if not isinstance(result, dict) or not result.get("ok"):
            return {"ok": False, "error": "fill_failed", "origin": origin}
        filled = set(result["filled"])
        missing = set(matched) - filled
        if not filled:
            return {"ok": False, "error": "shipping_incomplete", "origin": origin,
                    "filled_fields": [], "missing_fields": sorted(missing)}
        resolved = {matched[t]["index"] for t in filled if mapping.get(t)}
        unfilled_required = [
            (
                str(i.get("label") or "").strip()
                or str(i.get("name") or "").strip()
                or str(i.get("id") or "").strip()
                or f"input-{i['index']}"
            )
            for i in inspected["inputs"]
            if i.get("required")
            and i["index"] not in resolved
            and not _classify_inputs_scored([i], kind="card")
            and "billing" not in str(i.get("autocomplete") or "")
        ]
        out: dict[str, Any] = {"ok": True, "origin": origin, "filled_fields": sorted(filled)}
        if missing:
            out["unverified_fields"] = sorted(missing)
        if unfilled_required:
            out["unfilled_required"] = unfilled_required
        return out

    async def fill_payment(
        self,
        grant_id: str,
        card: dict[str, str],
        *,
        cvc: str = "",
        request_cvc: Optional[Callable[[str, str, str], str]] = None,
    ) -> dict[str, Any]:
        """Phase 3: Fill card across main document AND/OR separate cross-origin payment iframes using a verified PurchaseGrant."""
        origin = await self.current_origin()
        if not origin:
            return {"ok": False, "error": "https_required"}
        ok, grant, err = self.ledger.verify_for_payment_fill(grant_id, origin)
        if not ok or grant is None:
            return {"ok": False, "error": err, "origin": origin}

        document = await self.document()
        # Never assemble a card out of fields belonging to unrelated recipients.
        recipients = {}
        found_non_https_card_field = False
        for sid, ctx_id, frame_origin in await self._list_frame_channels():
            try:
                inspected = await self._eval_channel(sid, ctx_id, _INSPECT_INPUTS_JS)
            except Exception:
                if sid == self._main_sid and ctx_id is None:
                    raise
                continue
            if not isinstance(inspected, dict) or not isinstance(inspected.get("inputs"), list):
                if sid == self._main_sid and ctx_id is None:
                    raise RuntimeError("Incomplete frame inspection")
                continue
            scored = _classify_inputs_scored(inspected["inputs"], kind="card")
            if not scored:
                continue
            if not frame_origin or normalize_https_origin(inspected["origin"]) != frame_origin:
                found_non_https_card_field = True
                continue
            fields = recipients.setdefault(frame_origin, {})
            for token, (score, _, item) in scored.items():
                if token not in fields or score > fields[token][0]:
                    fields[token] = (score, sid, ctx_id, frame_origin, item)

        merchant = recipients.pop(origin, {})
        if "cc-number" in merchant:
            best_by_token = merchant
        elif len(recipients) == 1 and not (merchant.keys() & {"cc-exp", "cc-exp-month", "cc-exp-year", "cc-csc"}):
            best_by_token = next(iter(recipients.values()))
            # Hosted fields can leave non-secret billing details on the merchant.
            for token in ("cc-name", "postal-code"):
                if token in merchant:
                    best_by_token.setdefault(token, merchant[token])
        elif recipients:
            return {"ok": False, "error": "ambiguous_payment_recipient"}
        else:
            best_by_token = merchant

        has_number = "cc-number" in best_by_token
        has_exp = "cc-exp" in best_by_token or {"cc-exp-month", "cc-exp-year"} <= best_by_token.keys()
        if not (has_number and has_exp):
            if found_non_https_card_field:
                return {"ok": False, "error": "https_required", "origin": origin}
            return {"ok": False, "error": "no_payment_fields", "origin": origin}

        needs_cvc = "cc-csc" in best_by_token
        ephemeral_cvc = re.sub(r"\D", "", cvc or str(card.get("cvc") or ""))
        if needs_cvc and not (3 <= len(ephemeral_cvc) <= 4):
            if request_cvc is not None:
                raw_cvc = await asyncio.to_thread(request_cvc, origin, grant.card_label, grant.card_summary)
                ephemeral_cvc = re.sub(r"\D", "", raw_cvc or "")
            if not (3 <= len(ephemeral_cvc) <= 4):
                self.ledger.payment_failed(grant_id, uncertain=False)
                return {"ok": False, "error": "cvc_required", "origin": origin}

        # Re-verify main page origin right before writing secrets.
        if await self.current_origin() != grant.merchant_origin:
            return {"ok": False, "error": "origin_mismatch"}

        month, year = card["expiry"].split("/")
        values = {
            "cc-number": card["number"],
            "cc-exp": f"{month}/{year}",
            "cc-exp-month": month,
            "cc-exp-year": "20" + year,
            "cc-name": card["name"],
            "postal-code": card["postal"],
        }
        if needs_cvc and ephemeral_cvc:
            values["cc-csc"] = ephemeral_cvc

        fills_by_channel: dict[tuple[Optional[str], Optional[int], str], list[dict[str, Any]]] = {}
        for tok, val in values.items():
            if tok in best_by_token and val:
                if tok in ("cc-exp-month", "cc-exp-year") and "cc-exp" in best_by_token:
                    continue
                _, sid, ctx_id, frame_origin, item = best_by_token[tok]
                fills_by_channel.setdefault((sid, ctx_id, frame_origin), []).append(
                    {"index": item["index"], "token": tok, "value": val}
                )

        # Register ONLY actual financial secrets (format-aware PAN + temporary CVC) BEFORE injecting.
        self.scrubber.register_pan(card["number"])
        if ephemeral_cvc:
            self.scrubber.set_temporary_cvc(ephemeral_cvc)

        self.page.prepared = None
        filled_fields: list[str] = []
        any_iframe = False
        all_ok = True
        try:
            for (sid, ctx_id, frame_origin), channel_fills in fills_by_channel.items():
                if frame_origin != origin or sid != self._main_sid or ctx_id is not None:
                    any_iframe = True
                expr = f"({_FILL_FRAME_JS})({json.dumps(frame_origin)}, {json.dumps(channel_fills)}, true, {json.dumps(grant_id)})"
                if await self.document() != document or not self.validate_items(grant):
                    all_ok = False
                    break
                ok, _, err = self.ledger.verify_for_payment_fill(grant_id, await self.current_origin())
                if not ok:
                    all_ok = False
                    break
                self.page.tainted_document = document
                self.injection_started = self.card_live = True
                res = await self._eval_channel(sid, ctx_id, expr)
                if not isinstance(res, dict) or not res.get("ok"):
                    all_ok = False
                    break
                filled_fields.extend(res.get("filled", []))
                if set(res["filled"]) != {f["token"] for f in channel_fills}:
                    all_ok = False
                    break
        except BaseException:
            self.ledger.payment_failed(grant_id, uncertain=self.injection_started)
            raise
        finally:
            ephemeral_cvc = ""
            for channel_fills in fills_by_channel.values():
                channel_fills.clear()
            fills_by_channel.clear()

        filled_set = set(filled_fields)
        exp_filled = "cc-exp" in filled_set or {"cc-exp-month", "cc-exp-year"} <= filled_set
        cvc_ok = (not needs_cvc) or ("cc-csc" in filled_set)
        if not all_ok or "cc-number" not in filled_set or not exp_filled or not cvc_ok:
            self.ledger.payment_failed(grant_id, uncertain=self.injection_started)
            return {"ok": False, "error": "payment_fill_failed", "origin": origin}

        self.card_live = True
        if (await self.document() != document or await self.current_origin() != origin
                or not self.validate_items(grant) or not self.ledger.mark_payment_filled(grant_id)):
            self.ledger.payment_failed(grant_id, uncertain=True)
            return {"ok": False, "error": "payment_uncertain"}
        self.page.submitted = None
        self.page.prepared = (grant, document)
        return {
            "ok": True,
            "origin": origin,
            "card_live": True,
            "filled_fields": filled_fields,
            "in_iframe": any_iframe,
        }

    async def _has_live_card_fields_in_descendants(self) -> tuple[bool, bool]:
        """Verify across main frame + descendant frames whether any filled or classified card fields still exist.
        Returns (has_any_card_field, found_in_iframe)."""
        try:
            channels = await self._list_frame_channels(strict=True)
        except Exception:
            return True, True
        found_any = False
        found_in_iframe = False
        for sid, ctx_id, _ in channels:
            is_iframe = sid != self._main_sid or ctx_id is not None
            try:
                marked = await self._eval_channel(sid, ctx_id, _HAS_SENSITIVE_MARKER_JS)
                if type(marked) is not bool:
                    raise RuntimeError("Incomplete marker inspection")
                if marked:
                    found_any = True
                    if is_iframe:
                        found_in_iframe = True
                    continue
                inspected = await self._eval_channel(sid, ctx_id, _INSPECT_INPUTS_JS)
                if not isinstance(inspected, dict) or not isinstance(inspected.get("inputs"), list):
                    raise RuntimeError("Incomplete input inspection")
                if inspected["inputs"]:
                    matched = classify_inputs(inspected["inputs"], kind="card")
                    if matched.keys() & {"cc-number", "cc-csc", "cc-exp", "cc-exp-month", "cc-exp-year"}:
                        found_any = True
                        if is_iframe:
                            found_in_iframe = True
            except Exception:
                return True, is_iframe
        return found_any, found_in_iframe

    async def observe_page(self, *, include_screenshot: bool = True) -> dict[str, Any]:
        """Safe structured page observation: sanitized text/controls + pre-capture masked screenshot."""
        document = await self.document()
        generation = secrets.token_hex(8)
        obs = await self._eval_main(f'({_OBSERVE_SAFE_JS})("{generation}")')
        if not isinstance(obs, dict):
            return {"ok": False, "error": "observe_failed"}
        if await self.document() != document or not normalize_https_origin(obs["origin"]):
            return {"ok": False, "error": "document_changed"}
        self.page.observed = (document, obs["origin"])
        boxes = list(obs.get("sensitiveBoxes") or [])
        has_card_inputs = bool(obs.get("hasCardInputs"))

        # Before releasing Card-Live Safe Mode, verify across the main frame and all verified descendant frames
        # that no filled (data-hermie-sensitive) or classified card fields remain (including label-only or unhinted iframes).
        if self.card_live and not has_card_inputs:
            desc_has_card, desc_in_iframe = await self._has_live_card_fields_in_descendants()
            if desc_has_card:
                has_card_inputs = True
                if desc_in_iframe:
                    for ibox in (obs.get("allIframeBoxes") or []):
                        if ibox not in boxes:
                            boxes.append(ibox)
            elif self.page.tainted_document and self.page.tainted_document != document:
                # A SPA hiding/removing inputs is not proof that card data left JS memory.
                targets = (await self._call("Target.getTargets"))["targetInfos"]
                if self.page.owns_context:
                    others = [t for t in targets if str(t.get("browserContextId") or "") == str(self.page.context or "")
                              and t["type"] != "iframe" and t["targetId"] != self.target_id]
                else:
                    # On a shared browser context, only block release for popups opened by this checkout tab.
                    others = self._checkout_popup_ids(targets)
                if not others and await self.document() == document:
                    self.card_live = self.injection_started = False
                    self.page.tainted_document = None
                    if self.page.prepared and (
                        self.page.submitted is not None
                        or obs["origin"] != self.page.prepared[0].merchant_origin
                    ):
                        self.page.prepared = None
        if self.page.submitted:
            self.ledger.record_post_submit_observation(
                self.page.submitted.id,
                merchant_origin=str(obs.get("origin") or ""),
            )

        screenshot_b64: Optional[str] = None
        if self.card_live:
            for box in obs["allIframeBoxes"]:
                if box not in boxes:
                    boxes.append(box)
        # Text echoed outside a field cannot safely be covered with field boxes.
        # Suppress that screenshot instead of returning the reflected secret.
        if include_screenshot and self.scrubber.scrub(obs["text"]) == obs["text"]:
            should_mask = bool(boxes) and (self.card_live or has_card_inputs)
            if should_mask:
                await self._eval_main(f"({_APPLY_MASK_OVERLAY_JS})({json.dumps(boxes)})")
                await asyncio.sleep(0.05)
            try:
                shot = await self._call("Page.captureScreenshot", {"format": "png"}, sid=self._main_sid)
                screenshot_b64 = shot.get("data")
            finally:
                if should_mask:
                    await self._eval_main(_REMOVE_MASK_OVERLAY_JS)

        clean_text = self.scrubber.scrub(str(obs.get("text") or ""))
        clean_controls = [
            {k: self.scrubber.scrub(v) if isinstance(v, str) and k != "ref" else v for k, v in c.items()}
            for c in obs["controls"]
        ]
        self.page.controls = {c["ref"]: c for c in clean_controls}
        result = {
            "ok": True,
            "url": self.scrubber.scrub(unquote(obs["url"])),
            "origin": self.scrubber.scrub(obs["origin"]),
            "title": self.scrubber.scrub(obs["title"]),
            "text": clean_text,
            "controls": clean_controls,
            "card_live": self.card_live,
            "masked_boxes": boxes if (self.card_live or has_card_inputs) else [],
            "dpr": float(obs.get("dpr") or 1.0),
            "screenshot_png": base64.b64decode(screenshot_b64) if screenshot_b64 else None,
        }

        if not self.card_live and not self.defer_cleanup:
            self.scrubber.clear_temporary_cvc()
        return result

    async def _inspect_ref(self, ref: str) -> dict:
        control = self.page.controls.get(ref)
        if not control or not re.fullmatch(r"c[0-9a-f]{16}-[0-9]{1,4}", ref):
            return {}
        info = await self._eval_main(f"({_INSPECT_CONTROL_JS})({json.dumps(ref)})")
        if (not info or not info.get("found") or self.page.observed != (await self.document(), info["origin"])
                or any(info[k] != control[k] for k in ("tag", "type", "id", "text"))):
            return {}
        return info

    async def _dispatch(self, info, ref, action, value=None, total=None):
        # Re-read the button and payable total synchronously in the same JS
        # task that dispatches the click. Ignore unrelated page text ticks
        # (e.g. cart countdown timers or toasts) when re-checking the total.
        expr = f"""(() => {{
            const ref = {json.dumps(ref)};
            const expected = {json.dumps(info)};
            const liveCtrl = ({_INSPECT_CONTROL_JS})(ref);
            if (!liveCtrl || !liveCtrl.found ||
                liveCtrl.origin !== expected.origin || liveCtrl.tag !== expected.tag ||
                liveCtrl.type !== expected.type || liveCtrl.id !== expected.id ||
                liveCtrl.name !== expected.name || liveCtrl.role !== expected.role ||
                liveCtrl.text !== expected.text || liveCtrl.isSubmitButton !== expected.isSubmitButton)
                return {{ok:false, error:"control_changed"}};
            if ({json.dumps(action)} === "type" && liveCtrl.isCardInput)
                return {{ok:false, error:"card_field_blocked"}};
            const total = {json.dumps(total)};
            if (total) {{
                const live = ({_INSPECT_CHECKOUT_TOTAL_JS})(ref);
                const totalLines = (t) => {{
                    const raw = String(t || "").split(/\\r?\\n/).map(l => l.trim()).filter(Boolean);
                    const out = [];
                    const totalRe = /^\\s*(?:order\\s+total|grand\\s+total|final\\s+total|checkout\\s+total|total\\s+due|amount\\s+due|balance\\s+due|you\\s+pay|total)\\b/i;
                    const skipRe = /\\b(?:sub[\\s-]?total|total\\s+(?:savings?|discounts?|items?|weight|quantity|points|rewards?|cashback)|you\\s+save)\\b/i;
                    const isoRe = /^(?:USD|EUR|GBP|CAD|AUD|NZD|CHF|JPY|CNY|MXN|INR|BRL|SGD|HKD|SEK|NOK|DKK|PLN|KRW)$/i;
                    const moneyRe = /(?:\\b(?:USD|EUR|GBP|CAD|AUD|NZD|CHF|JPY|CNY|MXN|INR|BRL|SGD|HKD|SEK|NOK|DKK|PLN|KRW)\\b\\s*[$€£¥]?\\s*[0-9]|[$€£¥₹]\\s*[0-9]|[0-9]\\s*(?:USD|EUR|GBP|CAD|AUD|NZD|CHF|JPY|CNY|MXN|INR|BRL|SGD|HKD|SEK|NOK|DKK|PLN|KRW)\\b)/i;
                    for (let i = 0; i < raw.length; i++) {{
                        const l = raw[i];
                        if (totalRe.test(l) && !skipRe.test(l)) {{
                            if (moneyRe.test(l)) {{
                                if (i + 1 < raw.length && isoRe.test(raw[i + 1])) {{
                                    out.push(l + " " + raw[i + 1]);
                                    i += 1;
                                }} else {{
                                    out.push(l);
                                }}
                            }} else if (i + 1 < raw.length) {{
                                if (isoRe.test(raw[i + 1]) && i + 2 < raw.length) {{
                                    out.push(l + " " + raw[i + 1] + " " + raw[i + 2]);
                                    i += 2;
                                }} else if (/[0-9$€£¥₹]/.test(raw[i + 1])) {{
                                    if (i + 2 < raw.length && isoRe.test(raw[i + 2])) {{
                                        out.push(l + " " + raw[i + 1] + " " + raw[i + 2]);
                                        i += 2;
                                    }} else {{
                                        out.push(l + " " + raw[i + 1]);
                                        i += 1;
                                    }}
                                }}
                            }}
                        }}
                    }}
                    return out;
                }};
                if (!live || live.origin !== total.origin || live.buttonText !== total.buttonText ||
                    JSON.stringify(live.totalElements) !== JSON.stringify(total.totalElements) ||
                    JSON.stringify(totalLines(live.text)) !== JSON.stringify(totalLines(total.text)))
                    return {{ok:false, error:"total_changed"}};
            }}
            return ({_INTERACT_CONTROL_JS})(ref, {json.dumps(action)}, {json.dumps(value)});
        }})()"""
        res = await self._eval_main(expr)
        await asyncio.sleep(0.2)
        return res if isinstance(res, dict) else {"ok": False, "error": "interact_failed"}

    async def interact(
        self,
        ref: str,
        *,
        action: str = "click",
        value: Optional[str] = None,
        has_active_grant: bool = False,
    ) -> dict[str, Any]:
        """Safe control interaction (buttons, checkboxes, radios, dropdowns, and non-card text inputs)."""
        info = await self._inspect_ref(ref)
        if not info:
            return {"ok": False, "error": "control_not_found"}
        if action == "type":
            if info.get("isCardInput"):
                return {"ok": False, "error": "card_field_blocked"}
            if (info["tag"] not in ("input", "textarea")
                    or info["type"] in ("submit", "button", "image", "checkbox", "radio", "file", "hidden", "reset")
                    or not isinstance(value, str)):
                return {"ok": False, "error": "invalid_interaction"}
        elif (action not in ("click", "toggle", "select")
                or (action == "toggle" and info["type"] not in ("checkbox", "radio"))
                or (action == "select" and (info["tag"] != "select" or not isinstance(value, str)))):
            return {"ok": False, "error": "invalid_interaction"}
        payment_ready = self.card_live or (self.page.prepared is not None)
        if action != "type" and is_payment_submit_control(
            info,
            card_live=payment_ready,
            has_card_inputs=bool(info.get("hasCardInputs")),
            has_active_grant=has_active_grant,
        ):
            return {
                "ok": False,
                "error": "use_submit_action",
                "next": "Final order submission must go through hermie_wallet(action='submit', grant_id=..., ref=...).",
            }
        result = await self._dispatch(info, ref, action, value)
        if result.get("ok") and action == "click":
            try:
                await self.wait_for_ready(timeout_s=5.0)
            except TimeoutError:
                pass
        return result

    async def submit_order(
        self,
        grant_id: str,
        ref: str,
        *,
        settle_wait_s: float = 0.8,
        include_screenshot: bool = True,
    ) -> dict[str, Any]:
        """Verify live amount/currency, atomically claim `submit_attempted` in SQLite BEFORE clicking Place Order, then return fresh observation."""
        origin = await self.current_origin()
        if not origin:
            return {"ok": False, "error": "https_required"}
        if self.page.submitted and self.page.submitted.id == grant_id:
            return {"ok": False, "error": "already_submit_attempted", "state": "submit_attempted"}
        prepared = self.page.prepared
        if not prepared or prepared[0].id != grant_id:
            return {"ok": False, "error": "payment_not_prepared"}
        pin, _ = prepared
        existing = self.ledger.get(grant_id, profile=pin.profile, session_id=pin.session_id)
        if not existing or existing.state != "payment_filled":
            return {"ok": False, "error": "already_" + (existing.state if existing else "missing")}
        if origin != existing.merchant_origin:
            return {"ok": False, "error": "document_changed"}
        cur_doc = await self.document()
        info = await self._inspect_ref(ref)
        if not _is_valid_submit_control(info, origin, card_live=(self.card_live or self.page.prepared is not None)):
            return {"ok": False, "error": "invalid_submit_control"}

        total_snap = await self._eval_main(f"({_INSPECT_CHECKOUT_TOTAL_JS})({json.dumps(ref or '')})")
        if not isinstance(total_snap, dict) or total_snap.get("origin") != origin:
            return {"ok": False, "error": "total_unverified", "state": existing.state}
        total_ok, obs_cents, obs_currency, total_err = verify_checkout_total(
            total_snap,
            approved_total_cents=existing.total_cents,
            approved_currency=existing.currency,
        )
        if not total_ok:
            return {
                "ok": False,
                "error": total_err,
                "state": existing.state,
                "approved_total_cents": existing.total_cents,
                "approved_currency": existing.currency,
                "observed_total_cents": obs_cents,
                "observed_currency": obs_currency,
                "next": "Checkout total or currency no longer matches the approved terms. Settle as 'changed' and request fresh approval.",
            }

        if (
            info != await self._inspect_ref(ref)
            or cur_doc != await self.document()
            or origin != await self.current_origin()
            or not self.validate_items(existing)
        ):
            return {"ok": False, "error": "checkout_changed"}
        ok, grant, err = self.ledger.claim_submit(
            grant_id,
            origin,
            observed_total_cents=obs_cents,
            observed_currency=obs_currency,
        )
        if not ok or grant is None:
            return {"ok": False, "error": err, "state": grant.state if grant else None}
        clicked = await self._dispatch(info, ref, "click", total=total_snap)
        if not clicked.get("ok"):
            if clicked.get("error") in ("control_changed", "total_changed"):
                # The isolated script returned before dispatch. Never undo a
                # claim on a transport error, timeout or ambiguous click.
                self.ledger.release_undispatched(grant_id)
                return {"ok": False, "error": clicked["error"], "state": "payment_filled"}
            return {"ok": False, "error": "click_failed", "state": "submit_attempted"}
        self.page.submitted = grant
        await asyncio.sleep(settle_wait_s)
        await self.wait_for_ready(timeout_s=10.0)
        obs = await self.observe_page(include_screenshot=include_screenshot)
        return {"ok": True, "state": "submit_attempted", "observation": obs}
