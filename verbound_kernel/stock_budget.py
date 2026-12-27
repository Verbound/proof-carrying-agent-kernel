"""Durable irreversible-action stock cap and signed human-authority replenishments.

An engineering mechanism for bounding cumulative irreversible actions across
arbitrary time horizons: unlike sliding-window rate limits in `BudgetPolicy`,
irreversible stock consumption does not reset when a sliding window rolls over.
Stock can only be replenished by a hash-chained, Ed25519-signed human-authority
record persisted in SQLite WAL and cross-verified by `tcb-rs`.
"""

from __future__ import annotations

import hmac
import json
import secrets
import subprocess
import time
from dataclasses import dataclass
from decimal import Decimal, InvalidOperation
from pathlib import Path
from typing import Any, Mapping, Sequence

from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives import serialization
from cryptography.hazmat.primitives.asymmetric.ed25519 import (
    Ed25519PrivateKey,
    Ed25519PublicKey,
)

from .capabilities import canonical_json, sha256_hex

GENESIS_HASH = "0" * 64
STOCK_RECORD_VERSION = "1"
STOCK_DOMAIN_PREFIX = b"verbound:stock-replenishment:v1:"


def _parse_nonneg_decimal(value: Any, field_name: str) -> Decimal:
    if isinstance(value, bool):
        raise ValueError(f"{field_name} must not be a boolean")
    if isinstance(value, Decimal):
        d = value
    elif isinstance(value, (int, str)):
        s = str(value).strip()
        if not s:
            raise ValueError(f"{field_name} must be a non-empty decimal")
        try:
            d = Decimal(s)
        except InvalidOperation as exc:
            raise ValueError(f"{field_name} is not a valid decimal: {value!r}") from exc
    else:
        raise ValueError(f"{field_name} must be a Decimal, int, or decimal string")
    if not d.is_finite():
        raise ValueError(f"{field_name} must be finite")
    if d < Decimal("0"):
        raise ValueError(f"{field_name} must be >= 0")
    return d


def _format_decimal(d: Decimal) -> str:
    return format(d, "f")


def _stock_record_hash(record_dict: Mapping[str, Any]) -> str:
    core = {
        k: v
        for k, v in record_dict.items()
        if k not in ("record_hash", "signature_hex")
    }
    return sha256_hex(canonical_json(core))


def _stock_signing_bytes(record_dict: Mapping[str, Any]) -> bytes:
    payload = {k: v for k, v in record_dict.items() if k != "signature_hex"}
    return STOCK_DOMAIN_PREFIX + canonical_json(payload).encode("utf-8")


@dataclass(frozen=True)
class IrreversibleStockPolicy:
    """Durable lifetime stock ceiling for irreversible actions (never resets on window rollover)."""

    max_irreversible_calls: int | None = None
    max_irreversible_amount: Decimal | None = None
    scope: str = "global"

    def __post_init__(self) -> None:
        if not isinstance(self.scope, str) or not self.scope:
            raise ValueError("scope must be a non-empty string")
        if self.max_irreversible_calls is not None:
            if isinstance(self.max_irreversible_calls, bool) or not isinstance(
                self.max_irreversible_calls, int
            ):
                raise ValueError("max_irreversible_calls must be an integer")
            if self.max_irreversible_calls < 0:
                raise ValueError("max_irreversible_calls must be >= 0")
        if self.max_irreversible_amount is not None:
            amt = _parse_nonneg_decimal(self.max_irreversible_amount, "max_irreversible_amount")
            object.__setattr__(self, "max_irreversible_amount", amt)
        if self.max_irreversible_calls is None and self.max_irreversible_amount is None:
            raise ValueError(
                "at least one of max_irreversible_calls or max_irreversible_amount must be set"
            )

    def to_dict(self) -> dict[str, Any]:
        return {
            "scope": self.scope,
            "max_irreversible_calls": self.max_irreversible_calls,
            "max_irreversible_amount": (
                _format_decimal(self.max_irreversible_amount)
                if self.max_irreversible_amount is not None
                else None
            ),
        }


@dataclass(frozen=True)
class StockReplenishment:
    """Hash-chained, Ed25519-signed human-authority record that replenishes irreversible stock."""

    record_version: str
    seq: int
    prev_hash: str
    replenishment_id: str
    scope: str
    authority_id: str
    authority_pubkey_hex: str
    add_calls: int
    add_amount: str
    reason: str
    issued_at: int
    expires_at: int
    record_hash: str
    signature_hex: str

    def to_dict(self) -> dict[str, Any]:
        return {
            "record_version": self.record_version,
            "seq": self.seq,
            "prev_hash": self.prev_hash,
            "replenishment_id": self.replenishment_id,
            "scope": self.scope,
            "authority_id": self.authority_id,
            "authority_pubkey_hex": self.authority_pubkey_hex,
            "add_calls": self.add_calls,
            "add_amount": self.add_amount,
            "reason": self.reason,
            "issued_at": self.issued_at,
            "expires_at": self.expires_at,
            "record_hash": self.record_hash,
            "signature_hex": self.signature_hex,
        }

    @classmethod
    def from_dict(cls, data: Mapping[str, Any]) -> "StockReplenishment":
        return cls(
            record_version=str(data["record_version"]),
            seq=int(data["seq"]),
            prev_hash=str(data["prev_hash"]),
            replenishment_id=str(data["replenishment_id"]),
            scope=str(data["scope"]),
            authority_id=str(data["authority_id"]),
            authority_pubkey_hex=str(data["authority_pubkey_hex"]),
            add_calls=int(data["add_calls"]),
            add_amount=str(data["add_amount"]),
            reason=str(data["reason"]),
            issued_at=int(data["issued_at"]),
            expires_at=int(data["expires_at"]),
            record_hash=str(data["record_hash"]),
            signature_hex=str(data["signature_hex"]),
        )


class HumanAuthoritySigner:
    """Ed25519 signer representing a human authority that can replenish irreversible stock."""

    def __init__(
        self,
        authority_id: str,
        private_key: Ed25519PrivateKey | None = None,
    ) -> None:
        if not authority_id or not isinstance(authority_id, str):
            raise ValueError("authority_id must be a non-empty string")
        self.authority_id = authority_id
        self._sk = private_key or Ed25519PrivateKey.generate()

    @classmethod
    def from_seed_bytes(cls, authority_id: str, seed: bytes) -> "HumanAuthoritySigner":
        if len(seed) != 32:
            raise ValueError("Ed25519 seed must be exactly 32 bytes")
        return cls(authority_id, Ed25519PrivateKey.from_private_bytes(seed))

    @property
    def public_key_bytes(self) -> bytes:
        return self._sk.public_key().public_bytes(
            encoding=serialization.Encoding.Raw,
            format=serialization.PublicFormat.Raw,
        )

    @property
    def public_key_hex(self) -> str:
        return self.public_key_bytes.hex()

    def sign_replenishment(
        self,
        *,
        seq: int,
        prev_hash: str,
        scope: str = "global",
        add_calls: int = 0,
        add_amount: Decimal | str | int = Decimal("0"),
        reason: str,
        issued_at: int | None = None,
        ttl_seconds: int = 3600,
        replenishment_id: str | None = None,
    ) -> StockReplenishment:
        if isinstance(seq, bool) or not isinstance(seq, int) or seq < 0:
            raise ValueError("seq must be a non-negative integer")
        if not isinstance(prev_hash, str) or len(prev_hash) != 64:
            raise ValueError("prev_hash must be a 64-character hex digest")
        if not isinstance(scope, str) or not scope:
            raise ValueError("scope must be a non-empty string")
        if isinstance(add_calls, bool) or not isinstance(add_calls, int) or add_calls < 0:
            raise ValueError("add_calls must be a non-negative integer")
        amt = _parse_nonneg_decimal(add_amount, "add_amount")
        if add_calls == 0 and amt == Decimal("0"):
            raise ValueError("replenishment must add positive calls or positive amount")
        if not isinstance(reason, str) or not reason.strip():
            raise ValueError("reason must be a non-empty string")
        if isinstance(ttl_seconds, bool) or not isinstance(ttl_seconds, int) or ttl_seconds < 0:
            raise ValueError("ttl_seconds must be a non-negative integer")

        now = int(time.time()) if issued_at is None else int(issued_at)
        rid = replenishment_id or f"repl-{secrets.token_hex(8)}"
        core: dict[str, Any] = {
            "record_version": STOCK_RECORD_VERSION,
            "seq": seq,
            "prev_hash": prev_hash,
            "replenishment_id": rid,
            "scope": scope,
            "authority_id": self.authority_id,
            "authority_pubkey_hex": self.public_key_hex,
            "add_calls": add_calls,
            "add_amount": _format_decimal(amt),
            "reason": reason,
            "issued_at": now,
            "expires_at": now + ttl_seconds,
        }
        rhash = _stock_record_hash(core)
        unsigned = dict(core)
        unsigned["record_hash"] = rhash
        sig = self._sk.sign(_stock_signing_bytes(unsigned))
        unsigned["signature_hex"] = sig.hex()
        return StockReplenishment.from_dict(unsigned)


def _strict_int(val: Any, field: str, errors: list[str]) -> int | None:
    if isinstance(val, bool) or not isinstance(val, int):
        errors.append(f"{field} must be an integer")
        return None
    return val


def verify_stock_replenishment(
    record: StockReplenishment | Mapping[str, Any],
    *,
    trusted_authorities: Mapping[str, str],
    expected_seq: int | None = None,
    expected_prev_hash: str | None = None,
    seen_ids: set[str] | None = None,
    expected_scope: str | None = None,
    now: int | None = None,
) -> tuple[bool, list[str]]:
    """Verify a single signed human-authority stock replenishment record (fail closed)."""
    errors: list[str] = []
    if not trusted_authorities:
        errors.append("no trusted human authorities configured (fail closed)")

    d = record.to_dict() if isinstance(record, StockReplenishment) else dict(record)
    if not isinstance(d, dict):
        return False, ["replenishment record must be a mapping"]

    required_str = (
        "record_version",
        "prev_hash",
        "replenishment_id",
        "scope",
        "authority_id",
        "authority_pubkey_hex",
        "add_amount",
        "reason",
        "record_hash",
        "signature_hex",
    )
    for k in required_str:
        v = d.get(k)
        if not isinstance(v, str) or not v:
            errors.append(f"replenishment missing or empty string field {k!r}")

    if d.get("record_version") != STOCK_RECORD_VERSION:
        errors.append(
            f"unsupported record_version {d.get('record_version')!r} (expected {STOCK_RECORD_VERSION!r})"
        )

    seq = _strict_int(d.get("seq"), "seq", errors)
    if seq is not None:
        if seq < 0:
            errors.append("seq must be >= 0")
        if expected_seq is not None and seq != expected_seq:
            errors.append(f"seq mismatch: got {seq}, expected {expected_seq}")

    if expected_prev_hash is not None and d.get("prev_hash") != expected_prev_hash:
        errors.append("prev_hash mismatch (broken replenishment chain)")

    if expected_scope is not None and d.get("scope") != expected_scope:
        errors.append(f"scope mismatch: got {d.get('scope')!r}, expected {expected_scope!r}")

    rid = d.get("replenishment_id")
    if seen_ids is not None and isinstance(rid, str) and rid in seen_ids:
        errors.append(f"replayed replenishment_id {rid!r}")

    add_calls = _strict_int(d.get("add_calls"), "add_calls", errors)
    if add_calls is not None and add_calls < 0:
        errors.append("add_calls must be >= 0")

    add_amount: Decimal | None = None
    if isinstance(d.get("add_amount"), str) and d.get("add_amount"):
        try:
            add_amount = _parse_nonneg_decimal(d["add_amount"], "add_amount")
        except ValueError as exc:
            errors.append(str(exc))

    if add_calls is not None and add_amount is not None:
        if add_calls == 0 and add_amount == Decimal("0"):
            errors.append("replenishment must add positive calls or positive amount")

    issued_at = _strict_int(d.get("issued_at"), "issued_at", errors)
    expires_at = _strict_int(d.get("expires_at"), "expires_at", errors)
    if issued_at is not None and expires_at is not None:
        if expires_at < issued_at:
            errors.append("replenishment expires_at is before issued_at")
        if now is not None:
            if now < issued_at:
                errors.append(f"replenishment not yet valid (now={now} < issued_at={issued_at})")
            if now > expires_at:
                errors.append(f"replenishment expired (now={now} > expires_at={expires_at})")

    # Key pinning against trusted_authorities
    auth_id = d.get("authority_id")
    pub_hex = d.get("authority_pubkey_hex")
    pk_bytes: bytes | None = None
    if isinstance(pub_hex, str) and pub_hex:
        try:
            raw_pk = bytes.fromhex(pub_hex)
            if len(raw_pk) != 32:
                errors.append(f"authority_pubkey_hex must decode to 32 bytes (got {len(raw_pk)})")
            else:
                pk_bytes = raw_pk
        except ValueError:
            errors.append("authority_pubkey_hex is not valid hex")

    if trusted_authorities and isinstance(auth_id, str) and auth_id:
        pinned = trusted_authorities.get(auth_id)
        if pinned is None:
            errors.append(f"authority_id {auth_id!r} is not in trusted_authorities")
        elif isinstance(pub_hex, str) and not hmac.compare_digest(
            pub_hex.lower(), pinned.lower()
        ):
            errors.append(
                f"authority_pubkey_hex does not match pinned key for {auth_id!r}"
            )

    # Record hash integrity
    stored_hash = d.get("record_hash")
    if isinstance(stored_hash, str) and stored_hash:
        expected_hash = _stock_record_hash(d)
        if not hmac.compare_digest(stored_hash, expected_hash):
            errors.append("record_hash mismatch (tampered replenishment record)")

    # Ed25519 signature verification
    sig_hex = d.get("signature_hex")
    sig_bytes: bytes | None = None
    if isinstance(sig_hex, str) and sig_hex:
        try:
            raw_sig = bytes.fromhex(sig_hex)
            if len(raw_sig) != 64:
                errors.append(f"signature_hex must decode to 64 bytes (got {len(raw_sig)})")
            else:
                sig_bytes = raw_sig
        except ValueError:
            errors.append("signature_hex is not valid hex")

    if pk_bytes is not None and sig_bytes is not None:
        try:
            vk = Ed25519PublicKey.from_public_bytes(pk_bytes)
            vk.verify(sig_bytes, _stock_signing_bytes(d))
        except InvalidSignature:
            errors.append("Ed25519 signature verification failed")
        except Exception as exc:
            errors.append(f"Ed25519 public key or signature invalid: {exc}")

    return (not errors), errors


def verify_stock_ledger(
    *,
    initial_max_calls: int | None,
    initial_max_amount: Decimal | str | None,
    scope: str = "global",
    usage_records: Sequence[Mapping[str, Any]],
    replenishments: Sequence[StockReplenishment | Mapping[str, Any]],
    trusted_authorities: Mapping[str, str],
    proposed_calls: int = 0,
    proposed_amount: Decimal | str = Decimal("0"),
    check_expiry_at: int | None = None,
) -> tuple[bool, list[str]]:
    """Verify durable irreversible stock state, signed replenishment chain, and proposed action.

    Usage records are summed over the entire history with no sliding-window cutoff.
    """
    errors: list[str] = []

    if not isinstance(scope, str) or not scope:
        errors.append("scope must be a non-empty string")

    if initial_max_calls is not None:
        if isinstance(initial_max_calls, bool) or not isinstance(initial_max_calls, int):
            errors.append("initial_max_calls must be an integer")
        elif initial_max_calls < 0:
            errors.append("initial_max_calls must be >= 0")

    init_amt: Decimal | None = None
    if initial_max_amount is not None:
        try:
            init_amt = _parse_nonneg_decimal(initial_max_amount, "initial_max_amount")
        except ValueError as exc:
            errors.append(str(exc))

    if initial_max_calls is None and initial_max_amount is None:
        errors.append("at least one of initial_max_calls or initial_max_amount must be set")

    if isinstance(proposed_calls, bool) or not isinstance(proposed_calls, int) or proposed_calls < 0:
        errors.append("proposed_calls must be a non-negative integer")
        prop_calls = 0
    else:
        prop_calls = proposed_calls

    try:
        prop_amt = _parse_nonneg_decimal(proposed_amount, "proposed_amount")
    except ValueError as exc:
        errors.append(str(exc))
        prop_amt = Decimal("0")

    # Verify replenishment chain
    total_repl_calls = 0
    total_repl_amount = Decimal("0")
    prev_hash = GENESIS_HASH
    seen_ids: set[str] = set()

    for idx, rec in enumerate(replenishments):
        ok, rec_errs = verify_stock_replenishment(
            rec,
            trusted_authorities=trusted_authorities,
            expected_seq=idx,
            expected_prev_hash=prev_hash,
            seen_ids=seen_ids,
            expected_scope=scope,
            now=check_expiry_at,
        )
        if not ok:
            for e in rec_errs:
                errors.append(f"replenishment {idx}: {e}")
        d = rec.to_dict() if isinstance(rec, StockReplenishment) else dict(rec)
        rid = d.get("replenishment_id")
        if isinstance(rid, str) and rid:
            seen_ids.add(rid)
        rhash = d.get("record_hash")
        prev_hash = rhash if isinstance(rhash, str) else ""
        if ok:
            total_repl_calls += int(d["add_calls"])
            total_repl_amount += Decimal(str(d["add_amount"]))

    # Sum ALL historical irreversible usage (no sliding-window cutoff)
    consumed_calls = 0
    consumed_amount = Decimal("0")
    for idx, u in enumerate(usage_records):
        if not isinstance(u, Mapping):
            errors.append(f"usage {idx}: must be an object")
            continue
        u_scope = u.get("scope", scope)
        if u_scope != scope:
            continue
        raw_calls = u.get("calls", 1)
        if isinstance(raw_calls, bool) or not isinstance(raw_calls, int) or raw_calls < 0:
            errors.append(f"usage {idx}: calls must be a non-negative integer")
        else:
            consumed_calls += raw_calls
        raw_amt = u.get("amount", "0")
        try:
            consumed_amount += _parse_nonneg_decimal(raw_amt, f"usage {idx} amount")
        except ValueError as exc:
            errors.append(str(exc))

    # Enforce durable stock ceilings
    if initial_max_calls is not None and not isinstance(initial_max_calls, bool) and initial_max_calls >= 0:
        eff_calls = initial_max_calls + total_repl_calls
        if consumed_calls > eff_calls:
            errors.append(
                f"irreversible stock calls already exceeded: consumed {consumed_calls} > effective cap {eff_calls}"
            )
        elif consumed_calls + prop_calls > eff_calls:
            errors.append(
                f"irreversible stock calls exhausted: {consumed_calls} + {prop_calls} > effective cap {eff_calls}"
            )

    if init_amt is not None:
        eff_amt = init_amt + total_repl_amount
        if consumed_amount > eff_amt:
            errors.append(
                f"irreversible stock amount already exceeded: consumed {consumed_amount} > effective cap {eff_amt}"
            )
        elif consumed_amount + prop_amt > eff_amt:
            errors.append(
                f"irreversible stock amount exhausted: {consumed_amount} + {prop_amt} > effective cap {eff_amt}"
            )

    return (not errors), errors


def _default_tcb_binary() -> Path | None:
    repo_root = Path(__file__).resolve().parent.parent
    for rel in (
        "tcb-rs/target/release/verbound-tcb",
        "tcb-rs/target/debug/verbound-tcb",
    ):
        p = repo_root / rel
        if p.is_file():
            return p
    return None


def verify_stock_with_rust(
    payload: Mapping[str, Any],
    *,
    binary_path: str | Path | None = None,
) -> tuple[bool, list[str]]:
    """Invoke the Rust `verbound-tcb` verifier on a `verify_stock_ledger` payload."""
    bin_path = Path(binary_path) if binary_path is not None else _default_tcb_binary()
    if bin_path is None or not bin_path.is_file():
        raise FileNotFoundError(
            "verbound-tcb binary not found; build with `cd tcb-rs && cargo build --release`"
        )
    req = dict(payload)
    req["op"] = "verify_stock_ledger"
    proc = subprocess.run(
        [str(bin_path)],
        input=json.dumps(req),
        text=True,
        capture_output=True,
        check=False,
    )
    if not proc.stdout.strip():
        return False, [f"verbound-tcb produced no output (rc={proc.returncode}, stderr={proc.stderr.strip()})"]
    out = json.loads(proc.stdout)
    return bool(out.get("ok")), list(out.get("errors", []))
