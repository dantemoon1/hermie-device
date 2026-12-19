"""Hermie's optional profile wallet. Only sealed management traffic crosses RPC."""

from __future__ import annotations

import base64
import hashlib
import json
import os
import re
import secrets
import threading
from datetime import datetime, timezone
from uuid import uuid4

from cryptography.hazmat.primitives import hashes
from cryptography.hazmat.primitives.asymmetric.x25519 import X25519PrivateKey, X25519PublicKey
from cryptography.hazmat.primitives.ciphers.aead import AESGCM
from cryptography.hazmat.primitives.kdf.hkdf import HKDF

_CARD = {"number", "expiry", "name", "postal", "brand", "cvc"}
_ADDRESS = {"recipient", "line1", "line2", "city", "region", "postal", "country", "email", "phone"}
_MAX_ITEMS = 128
_MAX_KEYS = 65536


class Invalid(Exception):
    pass


def _require(condition):
    if not condition:
        raise Invalid()


def _text(value, *, optional=False, limit=128):
    _require(isinstance(value, str) and len(value) <= limit and value.isprintable())
    value = value.strip()
    _require(value or optional)
    return value


def _public_text(value, limit):
    # Don't accidentally publish a pasted card number as a label or city.
    value = _text(value, limit=limit)
    _require(sum(c.isdigit() for c in value) < 12)
    return value


def _brand(number):
    if number.startswith("4"):
        return "Visa"
    if number.startswith(("34", "37")):
        return "Amex"
    if 51 <= int(number[:2]) <= 55 or 2221 <= int(number[:4]) <= 2720:
        return "Mastercard"
    if number.startswith(("6011", "65")) or 644 <= int(number[:3]) <= 649:
        return "Discover"
    return "Card"


def _require_current(expiry):
    _require(re.fullmatch(r"(0[1-9]|1[0-2])/[0-9]{2}", expiry))
    now = datetime.now(timezone.utc)
    _require((2000 + int(expiry[3:]), int(expiry[:2])) >= (now.year, now.month))


def _email(value):
    _require(len(value) <= 128 and value.isprintable() and not any(c.isspace() for c in value))
    local, at, domain = value.partition("@")
    _require(at == "@" and value.count("@") == 1 and local and "." in domain and all(domain.split(".")))


def _phone(value):
    _require(len(value) <= 32 and value.isprintable() and sum(c.isdigit() for c in value) >= 7
             and all(c.isascii() and (c.isdigit() or c in " +-().") for c in value))


def _fields(kind, raw):
    _require(isinstance(raw, dict))
    if kind == "address":
        _require(raw.keys() <= _ADDRESS)
        optional = ("line2", "region", "email", "phone")
        fields = {k: _text(raw.get(k, ""), optional=k in optional) for k in _ADDRESS}
        fields["city"] = _public_text(fields["city"], 128)
        if fields["email"]:
            _email(fields["email"])
        if fields["phone"]:
            _phone(fields["phone"])
        return fields

    _require(kind == "card" and raw.keys() <= _CARD)
    if "brand" in raw:
        _text(raw["brand"], optional=True)
    number = _text(raw.get("number")).replace(" ", "").replace("-", "")
    _require(re.fullmatch(r"[0-9]{12,19}", number) and len(set(number)) > 1)
    # Luhn doubles every other digit starting just left of the check digit.
    total = 0
    for i, digit in enumerate(reversed(number)):
        n = int(digit) * (2 if i % 2 else 1)
        total += n - 9 if n > 9 else n
    _require(total % 10 == 0)
    expiry = _text(raw.get("expiry"))
    _require_current(expiry)
    cvc = _text(raw.get("cvc", ""), optional=True, limit=8)
    if cvc:
        _require(re.fullmatch(r"[0-9]{3,4}", cvc))
    out = dict(number=number, expiry=expiry, name=_text(raw.get("name")),
               postal=_text(raw.get("postal")), brand=_brand(number))
    if cvc:
        out["cvc"] = cvc
    return out


def _summary(item):
    fields = item["fields"]
    if item["kind"] == "card":
        return _brand(fields["number"]) + " " + fields["number"][-4:]
    return fields["city"][:48]


def _item_version(item):
    return item["version"]


def _snapshot(state):
    return {"revision": state["revision"], "items": [
        {k: item[k] for k in ("id", "kind", "label", "isDefault")}
        | {"summary": _summary(item), "version": _item_version(item)}
        for item in state["items"]
    ]}


def _match(items, reference, kind=None):
    _require(isinstance(reference, str) and reference)
    for item in items:
        if item["id"] == reference and (kind is None or item["kind"] == kind):
            return item
    raise Invalid()


def _change(items, request):
    op = request["op"]
    kind = request.get("kind")
    if "kind" in request:
        _require(kind in ("card", "address"))
    keys = {"op", "revision", "id", "kind"}
    if op == "save":
        _require(request.keys() <= keys | {"label", "makeDefault", "fields"})
        _require(type(request.get("makeDefault", False)) is bool)
        label = _public_text(request.get("label"), 64)
        _require(kind and ("id" in request or "fields" in request))
        fields = _fields(kind, request["fields"]) if "fields" in request else None
        if "id" in request:
            item = _match(items, request["id"], kind)
        else:
            _require(len(items) < _MAX_ITEMS)
            item = dict(id=str(uuid4()), kind=kind, isDefault=not any(i["kind"] == kind for i in items))
            items.append(item)
        if item.get("label") != label or (fields is not None and fields != item.get("fields")):
            item["version"] = secrets.token_hex(8)
        item["label"] = label
        if fields is not None:
            item["fields"] = fields
        if not request.get("makeDefault"):
            return
    else:
        _require(op in ("default", "remove") and request.keys() <= keys)
        item = _match(items, request.get("id"), kind)
        kind = item["kind"]
        if op == "remove":
            items.remove(item)
            remaining = [i for i in items if i["kind"] == kind]
            if len(remaining) == 1:
                remaining[0]["isDefault"] = True
            return
    for other in items:
        if other["kind"] == kind:
            other["isDefault"] = other is item


class Wallet:
    def __init__(self, home, profile):
        from agent.vault_store import VaultStore

        self.profile = profile
        # Hermes's browser payment schema requires a CVC. Keep both kinds in
        # one separately keyed vault, never visible to browser_vault tools.
        base = home / "vault" / "hermie-wallet"
        if (not home.is_absolute() or not home.is_dir() or base.parent.is_symlink() or base.is_symlink()
                or any((base / name).is_symlink() for name in
                       ("vault.json.enc", "vault.key", "vault.keyref", ".vault.lock"))):
            raise ValueError()
        self.store = VaultStore(base)

    def _read(self):
        path = self.store._vault_path
        if not path.exists():
            return None
        # A truncated, foreign or unreadable file must never become an empty wallet.
        blob = path.read_bytes()
        if not blob:
            raise ValueError()
        state = json.loads(self.store._fernet().decrypt(blob))
        if (state["version"] != 1 or state["profile"] != self.profile
                or not isinstance(state["items"], list) or not state["revision"]):
            raise ValueError()
        # Assign existing encrypted records an opaque revision once under the vault lock.
        if any("version" not in item for item in state["items"]):
            for item in state["items"]:
                item.setdefault("version", secrets.token_hex(8))
            self._write(state)
        return state

    def _write(self, state):
        from utils import atomic_write_bytes

        state["revision"] = str(uuid4())
        blob = self.store._fernet().encrypt(json.dumps(state).encode())
        atomic_write_bytes(self.store._vault_path, blob, mode=0o600, fsync_dir=True)

    def manage(self, request):
        try:
            _require(isinstance(request, dict) and "op" in request)
            op = request["op"]
            listing = op == "list"
            reading = op == "get"
            if listing:
                _require(set(request) == {"op"})
            elif reading:
                _require(set(request) == {"op", "id"})
                _require(isinstance(request["id"], str) and request["id"])
            else:
                _require(op in ("save", "default", "remove")
                         and isinstance(request.get("revision"), str) and request["revision"])
            with self.store._locked():
                state = self._read()
                if listing:
                    if state is None:
                        state = {"version": 1, "profile": self.profile, "items": []}
                        self._write(state)
                elif reading:
                    if state is None:
                        return {"error": "invalid"}
                    # Only a saved address may be inspected. Card fields never leave the vault.
                    item = _match(state["items"], request["id"], "address")
                    return {"id": item["id"], "kind": "address", "label": item["label"],
                            "version": _item_version(item), "fields": dict(item["fields"])}
                else:
                    if state is None or request["revision"] != state["revision"]:
                        return {"error": "stale"}
                    _change(state["items"], request)
                    self._write(state)
                return _snapshot(state)
        except Invalid:
            return {"error": "invalid"}
        except Exception:
            return {"error": "unavailable"}

    def fill(self, revision, card_id, address_id, apply, *, card_version=None, address_version=None):
        """Only an authorized synchronous checkout adapter may see the selected fields."""
        with self.store._locked():
            state = self._read()
            if state is None or (revision is not None and revision != state["revision"]):
                return {"error": "stale"}
            try:
                _require(card_id is not None or address_id is not None)
                # Without a whole-wallet revision, each requested item carries its own version.
                if revision is None:
                    _require(card_id is None or (isinstance(card_version, str) and card_version))
                    _require(address_id is None or (isinstance(address_version, str) and address_version))
                card_item = _match(state["items"], card_id, "card") if card_id is not None else None
                address_item = _match(state["items"], address_id, "address") if address_id is not None else None
                if card_item is not None and card_version is not None and _item_version(card_item) != card_version:
                    return {"error": "stale"}
                if address_item is not None and address_version is not None \
                        and _item_version(address_item) != address_version:
                    return {"error": "stale"}
                card = card_item["fields"] if card_item is not None else None
                if card is not None:
                    _require_current(card["expiry"])
                address = address_item["fields"] if address_item is not None else None
            except Invalid:
                return {"error": "invalid"}
        # Browser I/O and human prompts run outside the vault lock. The checkout
        # adapter rechecks both pins before injection and before the submit claim.
        apply(card=card, address=address)
        return {"ok": True}


def _decode(value, limit):
    _require(isinstance(value, str) and 0 < len(value) <= limit)
    raw = base64.b64decode(value, validate=True)
    _require(base64.b64encode(raw).decode() == value)
    return raw


class Channel:
    """One server key per plugin registration. Each authenticated client key is spent once."""

    def __init__(self):
        self.private = X25519PrivateKey.generate()
        self.used = set()
        self.lock = threading.Lock()

    def handle(self, wallet, params):
        if params["action"] == "hello" and set(params) == {"profile", "action"}:
            public = self.private.public_key().public_bytes_raw()
            return {"version": 1, "key": base64.b64encode(public).decode()}
        _require(params["action"] == "box" and set(params) == {"profile", "action", "client", "box"})
        client = X25519PublicKey.from_public_bytes(_decode(params["client"], 44))
        data = _decode(params["box"], 16384)
        secret = self.private.exchange(client)
        key = HKDF(algorithm=hashes.SHA256(), length=32, salt=b"",
                   info=("hermie-wallet-v1:" + wallet.profile).encode()).derive(secret)
        cipher = AESGCM(key)
        plain = cipher.decrypt(data[:12], data[12:], b"request")
        fingerprint = hashlib.sha256(secret).digest()
        with self.lock:
            if fingerprint in self.used or len(self.used) >= _MAX_KEYS:
                return {}
            self.used.add(fingerprint)
        try:
            request = json.loads(plain.decode("utf-8"))
        except (ValueError, RecursionError):
            response = {"error": "invalid"}
        else:
            response = wallet.manage(request)
        nonce = os.urandom(12)
        box = nonce + cipher.encrypt(nonce, json.dumps(response).encode(), b"response")
        return {"box": base64.b64encode(box).decode()}
