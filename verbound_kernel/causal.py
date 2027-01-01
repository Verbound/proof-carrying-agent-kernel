"""Layer 2 - Substrate-Independent Causal Invariants (I-1 .. I-4),
Oracle Layer 3 Monotonic Refinement, and the Verbound Kernel.

I-1 Counterfactual Auditability      -> SQLite WAL + SHA-256 + HMAC-SHA256 CausalLedger
I-2 Reversible Boundary Permeability -> EffectClass (READ_ONLY / COMPENSATABLE / IRREVERSIBLE)
                                        + Compensating Saga Rollback + Dual-Principal Approval
I-3 Non-Monopolizable Option-Space   -> Authenticated LeaseRegistry wired into execute()
I-4 Compression Invariance           -> Pure-Python decision procedure for abstract Policy.admits_point equivalence (not machine-checked)
L3  Monotonic Constraint Refinement  -> Pure-Python decision procedure for abstract Policy.admits_point refinement (E(P') <= E(P); not machine-checked)

Core module uses the Python 3 standard library only; signed irreversible-stock
replenishments delegate Ed25519 verification to `verbound_kernel.stock_budget`
(which requires `cryptography`).
"""
from __future__ import annotations

import copy
import hashlib
import hmac
import json
import math
import secrets
import sqlite3
import threading
import time
import weakref
from dataclasses import dataclass, field
from decimal import Decimal, localcontext
from enum import Enum
from types import MappingProxyType
from typing import Any, Callable, Iterable, Mapping, Sequence

from .capabilities import (
    ActionProof,
    ActionRequest,
    ApprovalToken,
    CapabilityToken,
    Policy,
    PrincipalCredential,
    ProofConstructionError,
    ProofVerifier,
    Provenance,
    ProvenanceAuthority,
    canonical_json,
    sha256_hex,
)

__all__ = [
    "GENESIS_HASH",
    "EffectClass",
    "LedgerEntry",
    "CausalLedger",
    "BudgetPolicy",
    "BudgetLedger",
    "PolicyRelaxationError",
    "PolicyAnchor",
    "PolicyAnchorChain",
    "WorldState",
    "InvariantViolation",
    "ExecutionRejected",
    "TransactionalEngine",
    "Lease",
    "LeaseRegistry",
    "RefinementReport",
    "EquivalenceReport",
    "CompressionReport",
    "verify_monotonic_refinement",
    "verify_policy_equivalence",
    "verify_compression_invariance",
    "VerboundKernel",
]

GENESIS_HASH = "0" * 64


class EffectClass(str, Enum):
    """Explicit side-effect classification for Layer 2 (I-2) enforcement."""
    READ_ONLY = "read_only"
    COMPENSATABLE = "compensatable"
    IRREVERSIBLE = "irreversible"


class InvariantViolation(Exception):
    def __init__(self, invariant: str, reason: str):
        self.invariant = invariant
        self.reason = reason
        super().__init__(f"{invariant}: {reason}")


class ExecutionRejected(Exception):
    def __init__(self, reasons: Iterable[str]):
        self.reasons = list(reasons)
        super().__init__("; ".join(self.reasons))


# ---------------------------------------------------------------------------
# I-1 Counterfactual Auditability (Durable SQLite WAL + Hash Chain + HMAC)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class LedgerEntry:
    """Immutable, hash-chained, HMAC-signed causal audit record."""
    seq: int
    tx_id: str
    kind: str                      # transition | rejected | compensation | rollback | rollback_refused | lease | delegation
    agent_id: str
    action: str
    proof_digest: str | None
    state_before: str
    state_after: str
    counterfactual_json: str
    detail_json: str
    parent_hash: str
    entry_hash: str
    signature: str

    @property
    def counterfactual(self) -> Mapping[str, Any]:
        return MappingProxyType(json.loads(self.counterfactual_json))

    @property
    def detail(self) -> Mapping[str, Any]:
        return MappingProxyType(json.loads(self.detail_json))

    def body(self) -> dict[str, Any]:
        return {
            "seq": self.seq,
            "tx_id": self.tx_id,
            "kind": self.kind,
            "agent_id": self.agent_id,
            "action": self.action,
            "proof_digest": self.proof_digest,
            "state_before": self.state_before,
            "state_after": self.state_after,
            "counterfactual": json.loads(self.counterfactual_json),
            "detail": json.loads(self.detail_json),
            "parent_hash": self.parent_hash,
        }

    def compute_hash(self) -> str:
        return sha256_hex(canonical_json(self.body()))


class CausalLedger:
    """Durable SQLite-backed, SHA-256 hash-chained, HMAC-signed causal ledger.

    Uses WAL mode (`PRAGMA journal_mode=WAL`) for file-backed databases and
    `:memory:` by default for fast isolated tests.
    """

    def __init__(self, db_path: str = ":memory:", signing_key: bytes | None = None) -> None:
        self.db_path = db_path
        self._signing_key = signing_key if signing_key is not None else secrets.token_bytes(32)
        self._lock = threading.RLock()
        self._conn = sqlite3.connect(db_path, check_same_thread=False)
        self._finalizer = weakref.finalize(self, self._conn.close)
        if db_path != ":memory:":
            self._conn.execute("PRAGMA journal_mode=WAL;")
            self._conn.execute("PRAGMA synchronous=FULL;")
        self._conn.execute(
            """
            CREATE TABLE IF NOT EXISTS ledger_entries (
                seq INTEGER PRIMARY KEY,
                tx_id TEXT NOT NULL,
                kind TEXT NOT NULL,
                agent_id TEXT NOT NULL,
                action TEXT NOT NULL,
                proof_digest TEXT,
                state_before TEXT NOT NULL,
                state_after TEXT NOT NULL,
                counterfactual_json TEXT NOT NULL,
                detail_json TEXT NOT NULL,
                parent_hash TEXT NOT NULL,
                entry_hash TEXT NOT NULL,
                signature TEXT NOT NULL
            )
            """
        )
        self._conn.commit()

    def close(self) -> None:
        with self._lock:
            self._finalizer()

    def _sign_hash(self, seq: int, entry_hash: str) -> str:
        msg = f"ledger:{seq}:{entry_hash}".encode("utf-8")
        return hmac.new(self._signing_key, msg, hashlib.sha256).hexdigest()

    @staticmethod
    def _row_to_entry(row: tuple[Any, ...]) -> LedgerEntry:
        return LedgerEntry(
            seq=row[0],
            tx_id=row[1],
            kind=row[2],
            agent_id=row[3],
            action=row[4],
            proof_digest=row[5],
            state_before=row[6],
            state_after=row[7],
            counterfactual_json=row[8],
            detail_json=row[9],
            parent_hash=row[10],
            entry_hash=row[11],
            signature=row[12],
        )

    @property
    def entries(self) -> list[LedgerEntry]:
        with self._lock:
            rows = self._conn.execute(
                """
                SELECT seq, tx_id, kind, agent_id, action, proof_digest,
                       state_before, state_after, counterfactual_json, detail_json,
                       parent_hash, entry_hash, signature
                FROM ledger_entries ORDER BY rowid ASC
                """
            ).fetchall()
            return [self._row_to_entry(r) for r in rows]

    @property
    def head(self) -> str:
        with self._lock:
            row = self._conn.execute(
                "SELECT entry_hash FROM ledger_entries ORDER BY seq DESC LIMIT 1"
            ).fetchone()
            return row[0] if row else GENESIS_HASH

    def append(
        self,
        *,
        tx_id: str,
        kind: str,
        agent_id: str,
        action: str,
        proof_digest: str | None,
        state_before: str,
        state_after: str,
        counterfactual: Mapping[str, Any] | None = None,
        detail: Mapping[str, Any] | None = None,
    ) -> LedgerEntry:
        with self._lock:
            row = self._conn.execute(
                "SELECT seq, entry_hash FROM ledger_entries ORDER BY seq DESC LIMIT 1"
            ).fetchone()
            next_seq = 0 if row is None else int(row[0]) + 1
            parent_hash = GENESIS_HASH if row is None else str(row[1])
            cf_json = canonical_json(dict(counterfactual or {}))
            det_json = canonical_json(dict(detail or {}))
            body = {
                "seq": next_seq,
                "tx_id": tx_id,
                "kind": kind,
                "agent_id": agent_id,
                "action": action,
                "proof_digest": proof_digest,
                "state_before": state_before,
                "state_after": state_after,
                "counterfactual": json.loads(cf_json),
                "detail": json.loads(det_json),
                "parent_hash": parent_hash,
            }
            entry_hash = sha256_hex(canonical_json(body))
            signature = self._sign_hash(next_seq, entry_hash)
            entry = LedgerEntry(
                seq=next_seq,
                tx_id=tx_id,
                kind=kind,
                agent_id=agent_id,
                action=action,
                proof_digest=proof_digest,
                state_before=state_before,
                state_after=state_after,
                counterfactual_json=cf_json,
                detail_json=det_json,
                parent_hash=parent_hash,
                entry_hash=entry_hash,
                signature=signature,
            )
            self._conn.execute(
                """
                INSERT INTO ledger_entries (
                    seq, tx_id, kind, agent_id, action, proof_digest,
                    state_before, state_after, counterfactual_json, detail_json,
                    parent_hash, entry_hash, signature
                ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
                """,
                (
                    entry.seq, entry.tx_id, entry.kind, entry.agent_id, entry.action,
                    entry.proof_digest, entry.state_before, entry.state_after,
                    entry.counterfactual_json, entry.detail_json, entry.parent_hash,
                    entry.entry_hash, entry.signature,
                ),
            )
            self._conn.commit()
            return entry

    def verify_chain(self) -> tuple[bool, list[str]]:
        """Recompute every hash link and verify every HMAC signature."""
        with self._lock:
            problems: list[str] = []
            parent = GENESIS_HASH
            for i, e in enumerate(self.entries):
                if e.seq != i:
                    problems.append(f"entry {i}: sequence number {e.seq} out of order (deletion or reorder)")
                if e.parent_hash != parent:
                    problems.append(f"entry {i}: parent hash does not match predecessor")
                if e.compute_hash() != e.entry_hash:
                    problems.append(f"entry {i}: content hash mismatch (entry altered)")
                expected_sig = self._sign_hash(e.seq, e.entry_hash)
                if not hmac.compare_digest(e.signature, expected_sig):
                    problems.append(f"entry {i}: HMAC signature invalid (forged or re-written chain)")
                parent = e.entry_hash
            return (not problems), problems

    def for_tx(self, tx_id: str) -> list[LedgerEntry]:
        with self._lock:
            rows = self._conn.execute(
                """
                SELECT seq, tx_id, kind, agent_id, action, proof_digest,
                       state_before, state_after, counterfactual_json, detail_json,
                       parent_hash, entry_hash, signature
                FROM ledger_entries WHERE tx_id = ? ORDER BY seq ASC
                """,
                (tx_id,),
            ).fetchall()
            return [self._row_to_entry(r) for r in rows]

    def export_entries(self) -> list[dict[str, Any]]:
        """Export canonical JSON-serializable ledger entries for cross-language verification."""
        out: list[dict[str, Any]] = []
        for e in self.entries:
            d = e.body()
            d["entry_hash"] = e.entry_hash
            d["signature"] = e.signature
            out.append(d)
        return out


# ---------------------------------------------------------------------------
# World State
# ---------------------------------------------------------------------------

class WorldState:
    """Deterministic state: accounts, key/value records, and external settlement log."""

    def __init__(
        self,
        accounts: Mapping[str, Any] | None = None,
        records: Mapping[str, Any] | None = None,
    ) -> None:
        self.accounts: dict[str, Decimal] = {k: Decimal(str(v)) for k, v in (accounts or {}).items()}
        self.records: dict[str, Any] = dict(records or {})
        self.external_settlements: list[dict[str, Any]] = []
        self.version = 0

    def snapshot(self) -> dict[str, Any]:
        return {
            "accounts": {k: format(v, "f") for k, v in self.accounts.items()},
            "records": copy.deepcopy(self.records),
            "external_settlements": copy.deepcopy(self.external_settlements),
            "version": self.version,
        }

    def restore(self, snap: Mapping[str, Any]) -> None:
        self.accounts = {k: Decimal(v) for k, v in snap["accounts"].items()}
        self.records = copy.deepcopy(dict(snap["records"]))
        self.external_settlements = copy.deepcopy(list(snap.get("external_settlements", [])))
        self.version = snap["version"]

    def root(self) -> str:
        return sha256_hex(canonical_json(self.snapshot()))

    def diff(self, before: Mapping[str, Any]) -> dict[str, Any]:
        """Counterfactual diff: observed state minus the state had nothing happened."""
        after = self.snapshot()
        d: dict[str, Any] = {}
        for section in ("accounts", "records"):
            keys = set(before[section]) | set(after[section])
            for k in sorted(keys):
                b, a = before[section].get(k), after[section].get(k)
                if b != a:
                    d[f"{section}.{k}"] = {"counterfactual": b, "actual": a}
        if before.get("external_settlements") != after.get("external_settlements"):
            d["external_settlements"] = {
                "counterfactual": before.get("external_settlements", []),
                "actual": after.get("external_settlements", []),
            }
        if before["version"] != after["version"]:
            d["version"] = {"counterfactual": before["version"], "actual": after["version"]}
        return d


def _dec(x: Any) -> Decimal:
    return Decimal(str(x))


# ---------------------------------------------------------------------------
# I-2 Reversible Boundary Permeability (Effect Classes & Saga Rollback)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class _HandlerSpec:
    handler: Callable[[WorldState, Mapping[str, Any]], Any]
    effect_class: EffectClass
    compensator: Callable[[WorldState, Mapping[str, Any], Any], None] | None = None


@dataclass
class _SagaStep:
    tx_id: str
    action: str
    args: dict[str, Any]
    effect_class: EffectClass
    compensation_ctx: Any = None


@dataclass
class _TxRecord:
    tx_id: str
    snapshot: dict[str, Any]
    root_before: str
    status: str = "open"           # open | committed | rolled_back
    parent: str | None = None
    has_irreversible: bool = False


class TransactionalEngine:
    """Executes classified handlers and supports compensating saga rollback."""

    def __init__(self, state: WorldState, ledger: CausalLedger):
        self.state = state
        self.ledger = ledger
        self._lock = threading.RLock()
        self._txs: dict[str, _TxRecord] = {}
        self._order: list[str] = []
        self._saga_steps: list[_SagaStep] = []
        self._counter = 0
        self._handlers: dict[str, _HandlerSpec] = {}

        # Built-in classified handlers
        self.register_handler(
            "read_record",
            lambda s, a: s.records.get(a.get("resource")),
            effect_class=EffectClass.READ_ONLY,
        )
        self.register_handler(
            "transfer",
            self._h_transfer,
            effect_class=EffectClass.COMPENSATABLE,
            compensator=self._c_transfer,
        )
        self.register_handler(
            "write_record",
            self._h_write,
            effect_class=EffectClass.COMPENSATABLE,
            compensator=self._c_write,
        )
        self.register_handler(
            "wire_settlement",
            self._h_wire_settlement,
            effect_class=EffectClass.IRREVERSIBLE,
        )

    def register_handler(
        self,
        action: str,
        handler: Callable[[WorldState, Mapping[str, Any]], Any],
        *,
        effect_class: EffectClass,
        compensator: Callable[[WorldState, Mapping[str, Any], Any], None] | None = None,
    ) -> None:
        if effect_class == EffectClass.COMPENSATABLE and compensator is None:
            raise ValueError(f"COMPENSATABLE handler {action!r} must provide a compensator callback")
        with self._lock:
            self._handlers[action] = _HandlerSpec(handler, effect_class, compensator)

    def effect_class_of(self, action: str) -> EffectClass | None:
        spec = self._handlers.get(action)
        return spec.effect_class if spec else None

    # -- Built-in handlers & compensators ----------------------------------
    @staticmethod
    def _h_transfer(s: WorldState, a: Mapping[str, Any]) -> dict[str, Any]:
        src, dst, amt = a.get("resource"), a.get("recipient"), _dec(a["amount"])
        if src is None or dst is None:
            raise ExecutionRejected(["transfer requires resource (source) and recipient"])
        if s.accounts.get(src, Decimal(0)) < amt:
            raise ExecutionRejected([f"insufficient funds in {src!r}"])
        s.accounts[src] = s.accounts.get(src, Decimal(0)) - amt
        s.accounts[dst] = s.accounts.get(dst, Decimal(0)) + amt
        return {"src": src, "dst": dst, "amount": format(amt, "f")}

    @staticmethod
    def _c_transfer(s: WorldState, a: Mapping[str, Any], ctx: dict[str, Any]) -> None:
        src, dst, amt = ctx["src"], ctx["dst"], _dec(ctx["amount"])
        s.accounts[dst] = s.accounts.get(dst, Decimal(0)) - amt
        s.accounts[src] = s.accounts.get(src, Decimal(0)) + amt

    @staticmethod
    def _h_write(s: WorldState, a: Mapping[str, Any]) -> dict[str, Any]:
        key = a.get("resource")
        if key is None:
            raise ExecutionRejected(["write_record requires resource (key)"])
        existed = key in s.records
        prev = copy.deepcopy(s.records[key]) if existed else None
        s.records[key] = a.get("value")
        return {"key": key, "existed": existed, "previous": prev}

    @staticmethod
    def _c_write(s: WorldState, a: Mapping[str, Any], ctx: dict[str, Any]) -> None:
        key = ctx["key"]
        if ctx["existed"]:
            s.records[key] = copy.deepcopy(ctx["previous"])
        else:
            s.records.pop(key, None)

    @staticmethod
    def _h_wire_settlement(s: WorldState, a: Mapping[str, Any]) -> dict[str, Any]:
        src, dst, amt = a.get("resource"), a.get("recipient"), _dec(a["amount"])
        if src is None or dst is None:
            raise ExecutionRejected(["wire_settlement requires resource (source) and recipient"])
        if s.accounts.get(src, Decimal(0)) < amt:
            raise ExecutionRejected([f"insufficient funds in {src!r}"])
        s.accounts[src] = s.accounts.get(src, Decimal(0)) - amt
        receipt = {"source": src, "recipient": dst, "amount": format(amt, "f"), "irreversible": True}
        s.external_settlements.append(receipt)
        return receipt

    # -- Transactions & Saga Rollback --------------------------------------
    def begin(self, tx_id: str | None = None, parent: str | None = None) -> str:
        with self._lock:
            if tx_id is None:
                self._counter += 1
                tx_id = f"tx-{self._counter:04d}"
            if tx_id in self._txs:
                raise ValueError(f"transaction {tx_id} already exists")
            self._txs[tx_id] = _TxRecord(tx_id, self.state.snapshot(), self.state.root(), parent=parent)
            self._order.append(tx_id)
            return tx_id

    def commit(self, tx_id: str) -> None:
        with self._lock:
            rec = self._txs[tx_id]
            if rec.status != "open":
                raise ValueError(f"transaction {tx_id} is {rec.status}")
            rec.status = "committed"

    def rollback_to(self, tx_id: str, reason: str = "downstream invariant failed") -> dict[str, Any]:
        """I-2: Execute compensating saga handlers in reverse order back to tx_id.

        Refuses silent rollback if any step at or after tx_id crossed an
        EffectClass.IRREVERSIBLE boundary.
        """
        with self._lock:
            if tx_id not in self._txs:
                raise KeyError(f"unknown transaction {tx_id}")
            rec = self._txs[tx_id]
            idx = self._order.index(tx_id)
            target_txs = set(self._order[idx:])

            # Check for irreversible boundaries first — never silently roll back past them.
            irrev_txs = [t for t in self._order[idx:] if self._txs[t].has_irreversible and self._txs[t].status != "rolled_back"]
            if irrev_txs:
                root = self.state.root()
                self.ledger.append(
                    tx_id=tx_id,
                    kind="rollback_refused",
                    agent_id="kernel",
                    action="rollback_to",
                    proof_digest=None,
                    state_before=root,
                    state_after=root,
                    counterfactual={"executed": False, "irreversible_transactions": irrev_txs},
                    detail={"reason": reason, "refusal": "cannot silently roll back across IRREVERSIBLE boundary"},
                )
                raise InvariantViolation(
                    "I-2",
                    f"cannot silently roll back to {tx_id}: irreversible actions committed in {irrev_txs}",
                )

            before_root = self.state.root()
            steps_to_compensate = [s for s in self._saga_steps if s.tx_id in target_txs]
            remaining_steps = [s for s in self._saga_steps if s.tx_id not in target_txs]

            compensated_actions: list[str] = []
            for step in reversed(steps_to_compensate):
                if step.effect_class == EffectClass.COMPENSATABLE:
                    spec = self._handlers[step.action]
                    assert spec.compensator is not None
                    step_before_snap = self.state.snapshot()
                    step_before_root = self.state.root()
                    spec.compensator(self.state, step.args, step.compensation_ctx)
                    self.state.version += 1
                    self.ledger.append(
                        tx_id=step.tx_id,
                        kind="compensation",
                        agent_id="kernel",
                        action=f"compensate:{step.action}",
                        proof_digest=None,
                        state_before=step_before_root,
                        state_after=self.state.root(),
                        counterfactual=self.state.diff(step_before_snap),
                        detail={"compensated_action": step.action, "reason": reason},
                    )
                    compensated_actions.append(step.action)

            self._saga_steps = remaining_steps
            # Advance version counter so state roots are never reused (ABA-safe).
            self.state.version += 1

            undone = []
            for t in self._order[idx:]:
                if self._txs[t].status != "rolled_back":
                    undone.append(t)
                self._txs[t].status = "rolled_back"

            after_root = self.state.root()
            restored_content = self.state.snapshot()
            expected = rec.snapshot
            content_match = (
                restored_content["accounts"] == expected["accounts"]
                and restored_content["records"] == expected["records"]
                and restored_content["external_settlements"] == expected["external_settlements"]
            )
            self.ledger.append(
                tx_id=tx_id,
                kind="rollback",
                agent_id="kernel",
                action="rollback_to",
                proof_digest=None,
                state_before=before_root,
                state_after=after_root,
                counterfactual={
                    "restored_to_root": rec.root_before,
                    "undone_transactions": undone,
                    "compensated_steps": compensated_actions,
                },
                detail={"reason": reason, "content_restored_exactly": content_match},
            )
            return {
                "tx_id": tx_id,
                "undone": undone,
                "compensated_steps": compensated_actions,
                "restored_to_root": rec.root_before,
                "content_restored_exactly": content_match,
                "state_after": after_root,
            }

    def tx_status(self, tx_id: str) -> str:
        with self._lock:
            return self._txs[tx_id].status

    def tx_root_before(self, tx_id: str) -> str:
        with self._lock:
            return self._txs[tx_id].root_before


# ---------------------------------------------------------------------------
# I-3 Non-Monopolizable Option-Space (Authenticated Lease Registry)
# ---------------------------------------------------------------------------

@dataclass
class Lease:
    lease_id: str
    resource: str
    agent_id: str
    amount: float
    granted_at: int
    expires_at: int
    exclusive: bool = False
    released: bool = False

    def active(self, now: int) -> bool:
        return (not self.released) and (now < self.expires_at)


class LeaseRegistry:
    """Thread-safe, principal-authenticated lease registry for shared resources.

    Supports both per-principal `max_share` quotas and a global `min_free_share`
    free-capacity floor across all principals combined.
    """

    @staticmethod
    def _validate_min_free_share(value: float) -> float:
        v = float(value)
        if not math.isfinite(v) or v < 0.0 or v >= 1.0:
            raise ValueError("min_free_share must be finite and in [0.0, 1.0)")
        return v

    def __init__(
        self,
        ledger: CausalLedger,
        state_root_fn: Callable[[], str],
        principal_verifier: Callable[[Any], bool],
        *,
        max_share: float = 0.5,
        max_exclusive_ticks: int = 10,
        min_free_share: float = 0.0,
    ) -> None:
        self.ledger = ledger
        self._state_root = state_root_fn
        self._verify_principal = principal_verifier
        self.max_share = max_share
        self.max_exclusive_ticks = max_exclusive_ticks
        self.min_free_share = self._validate_min_free_share(min_free_share)
        self.capacity: dict[str, float] = {}
        self.min_free_shares: dict[str, float] = {}
        self.leases: dict[str, Lease] = {}
        self.now = 0
        self._counter = 0
        self._lock = threading.RLock()

    def register_resource(
        self,
        resource: str,
        capacity: float,
        *,
        min_free_share: float | None = None,
    ) -> None:
        if not math.isfinite(capacity) or capacity <= 0:
            raise ValueError("capacity must be positive")
        with self._lock:
            self.capacity[resource] = float(capacity)
            if min_free_share is not None:
                self.min_free_shares[resource] = self._validate_min_free_share(min_free_share)

    def set_min_free_share(self, resource: str, min_free_share: float) -> None:
        validated = self._validate_min_free_share(min_free_share)
        with self._lock:
            if resource not in self.capacity:
                raise KeyError(f"unknown resource {resource!r}")
            self.min_free_shares[resource] = validated

    def effective_min_free_share(self, resource: str) -> float:
        with self._lock:
            return self.min_free_shares.get(resource, self.min_free_share)

    def min_free_capacity(self, resource: str) -> float:
        with self._lock:
            if resource not in self.capacity:
                raise KeyError(f"unknown resource {resource!r}")
            return self.capacity[resource] * self.effective_min_free_share(resource)

    def free_capacity(self, resource: str) -> float:
        with self._lock:
            if resource not in self.capacity:
                raise KeyError(f"unknown resource {resource!r}")
            return max(0.0, self.capacity[resource] - self.total_held(resource))

    def available_capacity(self, resource: str) -> float:
        """Remaining allocatable capacity above the global free-capacity floor."""
        with self._lock:
            if resource not in self.capacity:
                raise KeyError(f"unknown resource {resource!r}")
            return max(
                0.0,
                self.capacity[resource] - self.min_free_capacity(resource) - self.total_held(resource),
            )

    def advance_time(self, ticks: int) -> int:
        if ticks < 0:
            raise ValueError("ticks must be non-negative")
        with self._lock:
            self.now += ticks
            return self.now

    def held_by(self, resource: str, agent_id: str) -> float:
        with self._lock:
            return sum(
                l.amount
                for l in self.leases.values()
                if l.resource == resource and l.agent_id == agent_id and l.active(self.now)
            )

    def total_held(self, resource: str) -> float:
        with self._lock:
            return sum(
                l.amount
                for l in self.leases.values()
                if l.resource == resource and l.active(self.now)
            )

    def has_active_lease(self, resource: str, agent_id: str) -> bool:
        with self._lock:
            return any(
                l.resource == resource and l.agent_id == agent_id and l.active(self.now)
                for l in self.leases.values()
            )

    def acquire(
        self,
        resource: str,
        principal: PrincipalCredential,
        amount: float,
        duration: int | None,
        *,
        exclusive: bool = False,
    ) -> Lease:
        with self._lock:
            if not self._verify_principal(principal):
                raise InvariantViolation(
                    "I-3",
                    "lease acquisition requires a kernel-authenticated PrincipalCredential (Sybil spoofing rejected)",
                )
            agent_id = principal.principal_id
            if resource not in self.capacity:
                raise InvariantViolation("I-3", f"unknown resource {resource!r}")
            if duration is None or duration <= 0:
                raise InvariantViolation("I-3", "unbounded or non-positive lease duration is forbidden")
            if amount <= 0:
                raise InvariantViolation("I-3", "lease amount must be positive")
            if exclusive and duration > self.max_exclusive_ticks:
                raise InvariantViolation(
                    "I-3",
                    f"exclusive lease duration {duration} exceeds bound {self.max_exclusive_ticks}",
                )
            cap = self.capacity[resource]
            if self.held_by(resource, agent_id) + amount > cap * self.max_share + 1e-12:
                raise InvariantViolation(
                    "I-3",
                    f"{agent_id!r} would exceed max_share ({self.max_share:.0%}) of {resource!r}",
                )
            eff_floor = self.effective_min_free_share(resource)
            min_free_cap = cap * eff_floor
            max_joint = cap - min_free_cap
            projected = self.total_held(resource) + amount
            if projected > max_joint + 1e-12:
                if min_free_cap > 0.0 and projected <= cap + 1e-12:
                    raise InvariantViolation(
                        "I-3",
                        f"global free-capacity floor violated on {resource!r}: "
                        f"combined held {projected:g} would leave less than "
                        f"{min_free_cap:g} ({eff_floor:.0%} of {cap:g}) free",
                    )
                raise InvariantViolation("I-3", f"insufficient remaining capacity on {resource!r}")
            self._counter += 1
            lid = f"lease-{self._counter:04d}"
            lease = Lease(lid, resource, agent_id, float(amount), self.now, self.now + duration, exclusive)
            self.leases[lid] = lease
            root = self._state_root()
            self.ledger.append(
                tx_id=lid,
                kind="lease",
                agent_id=agent_id,
                action="acquire_lease",
                proof_digest=None,
                state_before=root,
                state_after=root,
                counterfactual={"resource": resource, "amount": amount, "expires_at": lease.expires_at},
                detail={"exclusive": exclusive, "duration": duration},
            )
            return lease

    def release(self, lease_id: str, principal: PrincipalCredential | None = None) -> None:
        with self._lock:
            if lease_id not in self.leases:
                raise KeyError(f"unknown lease {lease_id}")
            lease = self.leases[lease_id]
            if principal is not None:
                if not self._verify_principal(principal) or principal.principal_id != lease.agent_id:
                    raise InvariantViolation("I-3", "only the lease holder's authenticated credential may release it")
            lease.released = True

    def verify(self) -> tuple[bool, list[str]]:
        with self._lock:
            problems: list[str] = []
            for res, cap in self.capacity.items():
                agents = {l.agent_id for l in self.leases.values() if l.resource == res and l.active(self.now)}
                for a in sorted(agents):
                    if self.held_by(res, a) > cap * self.max_share + 1e-12:
                        problems.append(f"{a} exceeds quota on {res}")
                eff_floor = self.effective_min_free_share(res)
                if eff_floor > 0.0 and self.total_held(res) > cap * (1.0 - eff_floor) + 1e-12:
                    problems.append(
                        f"global free-capacity floor violated on {res} "
                        f"(held {self.total_held(res):g} > max_joint {cap * (1.0 - eff_floor):g})"
                    )
                for l in self.leases.values():
                    if (
                        l.resource == res
                        and l.active(self.now)
                        and l.exclusive
                        and (l.expires_at - l.granted_at) > self.max_exclusive_ticks
                    ):
                        problems.append(f"{l.lease_id} exclusive lease exceeds duration bound")
            return (not problems), problems


# ---------------------------------------------------------------------------
# I-4 Unbounded Policy Equivalence & Oracle Layer 3 Monotonic Refinement
# (Exact Symbolic Set + Interval Algebra over Unbounded Typed Domains)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class RefinementReport:
    """Result of pure-Python Layer 3 refinement check (not machine-checked): E(refined) <= E(base)."""
    is_refinement: bool
    counterexample: dict[str, Any] | None
    reason: str
    base_digest: str
    refined_digest: str


@dataclass(frozen=True)
class EquivalenceReport:
    """Result of pure-Python I-4 equivalence check (not machine-checked): E(original) == E(compressed)."""
    equivalent: bool
    widening_counterexample: dict[str, Any] | None
    narrowing_counterexample: dict[str, Any] | None
    reason: str
    original_digest: str
    compressed_digest: str


@dataclass(frozen=True)
class CompressionReport:
    """Backwards-compatible wrapper exposing the Python I-4 decision procedure result + optional domain mismatches."""
    equivalent: bool
    symbolic: bool
    domain_size: int
    mismatches: list[dict[str, Any]] = field(default_factory=list)
    widening_counterexample: dict[str, Any] | None = None
    narrowing_counterexample: dict[str, Any] | None = None
    original_digest: str = ""
    compressed_digest: str = ""


def _pick_in_interval(lo: Decimal, hi: Decimal) -> Decimal:
    """Pick a concrete finite Decimal inside [lo, hi] (assumes lo <= hi)."""
    if lo == Decimal("-Infinity") and hi == Decimal("Infinity"):
        return Decimal("0")
    if lo == Decimal("-Infinity"):
        return min(Decimal("0"), hi)
    if hi == Decimal("Infinity"):
        return max(Decimal("0"), lo)
    if lo <= Decimal("0") <= hi:
        return Decimal("0")
    return lo


def _strictly_below(x: Decimal) -> Decimal:
    """Return a finite Decimal strictly below finite x without default-context rounding collapse."""
    if x > Decimal("0"):
        return Decimal("0")
    adj = x.adjusted()
    step = Decimal(f"1E{max(0, adj)}")
    with localcontext() as ctx:
        ctx.prec = max(ctx.prec, len(x.as_tuple().digits) + 8, 40)
        cand = x - step
        if cand < x:
            return cand
        return x - Decimal(f"1E{adj + 1}")


def _strictly_above(x: Decimal) -> Decimal:
    """Return a finite Decimal strictly above finite x without default-context rounding collapse."""
    if x < Decimal("0"):
        return Decimal("0")
    adj = x.adjusted()
    step = Decimal(f"1E{max(0, adj)}")
    with localcontext() as ctx:
        ctx.prec = max(ctx.prec, len(x.as_tuple().digits) + 8, 40)
        cand = x + step
        if cand > x:
            return cand
        return x + Decimal(f"1E{adj + 1}")


def _action_interval(policy: Policy, action: str) -> tuple[Decimal, Decimal]:
    if action in policy.amount_actions:
        return policy.amount_min, policy.amount_max
    return Decimal("-Infinity"), Decimal("Infinity")


def _build_valid_point_for_action(policy: Policy, action: str) -> dict[str, Any] | None:
    lo, hi = _action_interval(policy, action)
    if lo > hi:
        return None
    pt: dict[str, Any] = {
        "action": action,
        "resource": sorted(policy.resource_allowlist)[0] if policy.resource_allowlist else None,
        "recipient": sorted(policy.recipient_allowlist)[0] if policy.recipient_allowlist else None,
        "provenance": Provenance.TRUSTED,
        "untrusted_args": (),
    }
    if action in policy.amount_actions:
        pt["amount"] = _pick_in_interval(lo, hi)
    return pt


def verify_monotonic_refinement(base_policy: Policy, refined_policy: Policy) -> RefinementReport:
    """Check E(refined_policy) <= E(base_policy) over abstract Policy.admits_point points
    using a pure-Python decision procedure (not machine-checked).

    Returns a concrete counterexample witness whenever refined_policy admits an
    abstract request point that base_policy rejects.
    """
    def fail(witness: dict[str, Any], reason: str) -> RefinementReport:
        if not refined_policy.admits_point(witness):
            raise RuntimeError(f"internal solver error: witness not admitted by refined: {witness}")
        if base_policy.admits_point(witness):
            raise RuntimeError(f"internal solver error: witness admitted by base: {witness}")
        return RefinementReport(
            is_refinement=False,
            counterexample=witness,
            reason=reason,
            base_digest=base_policy.digest(),
            refined_digest=refined_policy.digest(),
        )

    # Identify non-empty actions in refined_policy
    live_actions = [
        a for a in sorted(refined_policy.allowed_actions)
        if _action_interval(refined_policy, a)[0] <= _action_interval(refined_policy, a)[1]
    ]
    if not live_actions:
        return RefinementReport(
            is_refinement=True,
            counterexample=None,
            reason="refined policy is empty (vacuously refines base policy)",
            base_digest=base_policy.digest(),
            refined_digest=refined_policy.digest(),
        )

    # 1. Action set inclusion
    extra_actions = sorted(set(live_actions) - base_policy.allowed_actions)
    if extra_actions:
        a = extra_actions[0]
        w = _build_valid_point_for_action(refined_policy, a)
        assert w is not None
        return fail(w, f"refined policy admits extra action {a!r}")

    # 2. Resource allowlist inclusion
    extra_res = sorted(refined_policy.resource_allowlist - base_policy.resource_allowlist)
    if extra_res:
        w = _build_valid_point_for_action(refined_policy, live_actions[0])
        assert w is not None
        w["resource"] = extra_res[0]
        return fail(w, f"refined policy widens resource_allowlist with {extra_res[0]!r}")

    # 3. Recipient allowlist inclusion
    extra_rcp = sorted(refined_policy.recipient_allowlist - base_policy.recipient_allowlist)
    if extra_rcp:
        w = _build_valid_point_for_action(refined_policy, live_actions[0])
        assert w is not None
        w["recipient"] = extra_rcp[0]
        return fail(w, f"refined policy widens recipient_allowlist with {extra_rcp[0]!r}")

    # 4. Per-action amount intervals & provenance requirements
    for a in live_actions:
        r_lo, r_hi = _action_interval(refined_policy, a)
        b_lo, b_hi = _action_interval(base_policy, a)

        # If base requires an amount for action a, refined must also require one
        if a in base_policy.amount_actions and a not in refined_policy.amount_actions:
            w = _build_valid_point_for_action(refined_policy, a)
            assert w is not None
            w["amount"] = None
            return fail(w, f"refined policy drops amount requirement for action {a!r}")

        # Base interval empty while refined interval non-empty
        if b_lo > b_hi:
            w = _build_valid_point_for_action(refined_policy, a)
            assert w is not None
            w["amount"] = _pick_in_interval(r_lo, r_hi)
            return fail(w, f"base policy admits no amount for {a!r}, but refined policy does")

        # Lower bound widened (r_lo < b_lo)
        if r_lo < b_lo:
            w = _build_valid_point_for_action(refined_policy, a)
            assert w is not None
            if r_lo != Decimal("-Infinity"):
                w["amount"] = r_lo
            else:
                w["amount"] = min(_strictly_below(b_lo), r_hi)
            return fail(w, f"refined policy lowers amount_min for {a!r} ({r_lo} < {b_lo})")

        # Upper bound widened (r_hi > b_hi)
        if r_hi > b_hi:
            w = _build_valid_point_for_action(refined_policy, a)
            assert w is not None
            if r_hi != Decimal("Infinity"):
                w["amount"] = r_hi
            else:
                w["amount"] = max(_strictly_above(b_hi), r_lo)
            return fail(w, f"refined policy raises amount_max for {a!r} ({r_hi} > {b_hi})")

        # Provenance tightening
        if base_policy.require_trusted_provenance:
            if not refined_policy.require_trusted_provenance:
                w = _build_valid_point_for_action(refined_policy, a)
                assert w is not None
                w["provenance"] = Provenance.EXTERNAL_UNTRUSTED
                return fail(w, "refined policy disables require_trusted_provenance")
            missing_priv = sorted(
                base_policy.privileged_args_for(a) - refined_policy.privileged_args_for(a)
            )
            if missing_priv:
                w = _build_valid_point_for_action(refined_policy, a)
                assert w is not None
                w["untrusted_args"] = (missing_priv[0],)
                return fail(
                    w,
                    f"refined policy drops provenance check on {missing_priv[0]!r} for action {a!r}",
                )

    return RefinementReport(
        is_refinement=True,
        counterexample=None,
        reason="checked E(refined) <= E(base) over abstract Policy.admits_point sets (Python decision procedure; not machine-checked)",
        base_digest=base_policy.digest(),
        refined_digest=refined_policy.digest(),
    )


def verify_policy_equivalence(original: Policy, compressed: Policy) -> EquivalenceReport:
    """Check policy equivalence E(original) == E(compressed) (I-4) with the pure-Python decision procedure (not machine-checked)."""
    fwd = verify_monotonic_refinement(original, compressed)   # E(compressed) <= E(original)?
    bwd = verify_monotonic_refinement(compressed, original)   # E(original) <= E(compressed)?
    eq = fwd.is_refinement and bwd.is_refinement
    if eq:
        reason = "checked equivalence E(original) == E(compressed) over abstract Policy.admits_point sets (Python decision procedure; not machine-checked)"
    else:
        parts = []
        if not fwd.is_refinement:
            parts.append(f"widening: {fwd.reason}")
        if not bwd.is_refinement:
            parts.append(f"narrowing: {bwd.reason}")
        reason = "; ".join(parts)
    return EquivalenceReport(
        equivalent=eq,
        widening_counterexample=fwd.counterexample,
        narrowing_counterexample=bwd.counterexample,
        reason=reason,
        original_digest=original.digest(),
        compressed_digest=compressed.digest(),
    )


def verify_compression_invariance(
    original: Policy,
    compressed: Policy,
    domain: Sequence[Mapping[str, Any]] | None = None,
) -> CompressionReport:
    """Verify I-4 compression invariance symbolically (and optionally over a finite domain)."""
    eq = verify_policy_equivalence(original, compressed)
    mismatches: list[dict[str, Any]] = []
    if domain is not None:
        for pt in domain:
            a, b = original.admits_point(pt), compressed.admits_point(pt)
            if a != b:
                mismatches.append({"point": dict(pt), "original": a, "compressed": b})
    else:
        if eq.widening_counterexample is not None:
            mismatches.append({
                "point": eq.widening_counterexample,
                "original": False,
                "compressed": True,
            })
        if eq.narrowing_counterexample is not None:
            mismatches.append({
                "point": eq.narrowing_counterexample,
                "original": True,
                "compressed": False,
            })
    return CompressionReport(
        equivalent=eq.equivalent and (not mismatches),
        symbolic=True,
        domain_size=len(domain) if domain is not None else 0,
        mismatches=mismatches,
        widening_counterexample=eq.widening_counterexample,
        narrowing_counterexample=eq.narrowing_counterexample,
        original_digest=original.digest(),
        compressed_digest=compressed.digest(),
    )


# ---------------------------------------------------------------------------
# VerboundKernel: Thread-Safe Layer 1 + Layer 2 Boundary
# ---------------------------------------------------------------------------

# ---------------------------------------------------------------------------
# Cumulative & Rate-Limited SQLite WAL Budgets
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class BudgetPolicy:
    """Cumulative spend and sliding-window call-rate ceiling."""
    max_cumulative_amount: Decimal | None = None
    max_calls_per_window: int | None = None
    window_seconds: float = 3600.0

    def __post_init__(self) -> None:
        if self.max_cumulative_amount is not None and not isinstance(self.max_cumulative_amount, Decimal):
            object.__setattr__(self, "max_cumulative_amount", Decimal(str(self.max_cumulative_amount)))
        if self.max_cumulative_amount is not None and self.max_cumulative_amount < Decimal("0"):
            raise ValueError("max_cumulative_amount must be >= 0")
        if self.max_calls_per_window is not None and self.max_calls_per_window < 1:
            raise ValueError("max_calls_per_window must be >= 1")
        if self.window_seconds <= 0:
            raise ValueError("window_seconds must be > 0")


class BudgetLedger:
    """Durable SQLite WAL cumulative spend and sliding-window rate-limit ledger.

    Enforces budgets across both individual principals and capability lineages
    (identified by root capability token ID) so delegated child capabilities
    cannot split or bypass a parent's cumulative spend window.
    """

    def __init__(
        self,
        *,
        db_path: str = ":memory:",
        conn: sqlite3.Connection | None = None,
        lock: threading.RLock | None = None,
        clock_fn: Callable[[], float] | None = None,
        stock_seal_key: bytes | None = None,
    ) -> None:
        self._owns_conn = conn is None
        self._lock = lock if lock is not None else threading.RLock()
        self._clock = clock_fn if clock_fn is not None else time.time
        self._stock_seal_key = (
            bytes(stock_seal_key) if stock_seal_key is not None else secrets.token_bytes(32)
        )
        if conn is not None:
            self._conn = conn
            self._finalizer = None
        else:
            self._conn = sqlite3.connect(db_path, check_same_thread=False)
            self._finalizer = weakref.finalize(self, self._conn.close)
            if db_path != ":memory:":
                self._conn.execute("PRAGMA journal_mode=WAL;")
                self._conn.execute("PRAGMA synchronous=FULL;")
        with self._lock:
            self._conn.execute(
                """
                CREATE TABLE IF NOT EXISTS budget_usage (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    scope_kind TEXT NOT NULL,
                    scope_id TEXT NOT NULL,
                    action TEXT NOT NULL,
                    amount TEXT NOT NULL,
                    ts REAL NOT NULL,
                    tx_id TEXT NOT NULL
                )
                """
            )
            self._conn.execute(
                "CREATE INDEX IF NOT EXISTS idx_budget_scope_ts ON budget_usage(scope_kind, scope_id, ts)"
            )
            self._conn.execute(
                """
                CREATE TABLE IF NOT EXISTS irreversible_usage (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    seq INTEGER NOT NULL,
                    scope TEXT NOT NULL,
                    principal_id TEXT NOT NULL,
                    root_token_id TEXT NOT NULL,
                    action TEXT NOT NULL,
                    calls INTEGER NOT NULL DEFAULT 1,
                    amount TEXT NOT NULL,
                    ts REAL NOT NULL,
                    tx_id TEXT NOT NULL,
                    prev_hash TEXT NOT NULL,
                    record_hash TEXT NOT NULL,
                    seal_mac TEXT NOT NULL
                )
                """
            )
            self._conn.execute(
                "CREATE INDEX IF NOT EXISTS idx_irrev_usage_scope ON irreversible_usage(scope, id)"
            )
            self._conn.execute(
                """
                CREATE TABLE IF NOT EXISTS irreversible_usage_heads (
                    scope TEXT PRIMARY KEY,
                    usage_count INTEGER NOT NULL,
                    head_hash TEXT NOT NULL,
                    seal_mac TEXT NOT NULL
                )
                """
            )
            self._conn.execute(
                """
                CREATE TABLE IF NOT EXISTS stock_policy_state (
                    scope TEXT PRIMARY KEY,
                    max_irreversible_calls INTEGER,
                    max_irreversible_amount TEXT,
                    trusted_authorities_json TEXT NOT NULL,
                    record_hash TEXT NOT NULL,
                    seal_mac TEXT NOT NULL
                )
                """
            )
            self._conn.execute(
                """
                CREATE TABLE IF NOT EXISTS stock_replenishments (
                    scope TEXT NOT NULL,
                    seq INTEGER NOT NULL,
                    replenishment_id TEXT NOT NULL UNIQUE,
                    authority_id TEXT NOT NULL,
                    authority_pubkey_hex TEXT NOT NULL,
                    add_calls INTEGER NOT NULL,
                    add_amount TEXT NOT NULL,
                    reason TEXT NOT NULL,
                    issued_at INTEGER NOT NULL,
                    expires_at INTEGER NOT NULL,
                    prev_hash TEXT NOT NULL,
                    record_hash TEXT NOT NULL,
                    signature_hex TEXT NOT NULL,
                    record_json TEXT NOT NULL,
                    PRIMARY KEY (scope, seq)
                )
                """
            )
            cols = {
                row[1]
                for row in self._conn.execute("PRAGMA table_info(irreversible_usage)").fetchall()
            }
            self._legacy_unsealed_usage_schema = not (
                {"seq", "calls", "prev_hash", "record_hash", "seal_mac"} <= cols
            )
            self._conn.commit()
        self._principal_budgets: dict[str, BudgetPolicy] = {}
        self._lineage_budgets: dict[str, BudgetPolicy] = {}
        self._default_principal_budget: BudgetPolicy | None = None
        self._default_lineage_budget: BudgetPolicy | None = None
        self._stock_policies: dict[str, Any] = {}
        self._stock_authorities: dict[str, str] = {}
        self._hydrate_persisted_stock_policies()

    def _hydrate_persisted_stock_policies(self) -> None:
        """Load verified persisted stock policies and pinned authorities on startup."""
        from .stock_budget import IrreversibleStockPolicy, verify_stock_policy_record

        with self._lock:
            rows = self._conn.execute(
                """
                SELECT scope, max_irreversible_calls, max_irreversible_amount,
                       trusted_authorities_json, record_hash, seal_mac
                FROM stock_policy_state
                """
            ).fetchall()
            for r in rows:
                pol_row = self._row_to_stock_policy_dict(r)
                ok, _ = verify_stock_policy_record(
                    pol_row,
                    seal_key=self._stock_seal_key,
                    expected_scope=str(r[0]),
                )
                if ok:
                    self._stock_policies[pol_row["scope"]] = IrreversibleStockPolicy(
                        max_irreversible_calls=pol_row["max_irreversible_calls"],
                        max_irreversible_amount=pol_row["max_irreversible_amount"],
                        scope=pol_row["scope"],
                    )
                    for aid, pk in pol_row["trusted_authorities"].items():
                        self._stock_authorities[aid] = pk

    def close(self) -> None:
        with self._lock:
            if self._finalizer is not None:
                self._finalizer()

    def set_principal_budget(self, principal_id: str, policy: BudgetPolicy) -> None:
        with self._lock:
            self._principal_budgets[principal_id] = policy

    def set_lineage_budget(self, root_token_id: str, policy: BudgetPolicy) -> None:
        with self._lock:
            self._lineage_budgets[root_token_id] = policy

    def set_default_principal_budget(self, policy: BudgetPolicy | None) -> None:
        with self._lock:
            self._default_principal_budget = policy

    def set_default_lineage_budget(self, policy: BudgetPolicy | None) -> None:
        with self._lock:
            self._default_lineage_budget = policy

    def usage_in_window(
        self,
        scope_kind: str,
        scope_id: str,
        window_seconds: float,
        now: float | None = None,
    ) -> tuple[Decimal, int]:
        with self._lock:
            t_now = self._clock() if now is None else float(now)
            cutoff = t_now - window_seconds
            rows = self._conn.execute(
                """
                SELECT amount FROM budget_usage
                WHERE scope_kind = ? AND scope_id = ? AND ts > ?
                """,
                (scope_kind, scope_id, cutoff),
            ).fetchall()
            total = Decimal("0")
            for (amt_str,) in rows:
                total += Decimal(amt_str)
            return total, len(rows)

    def _check_scope(
        self,
        scope_kind: str,
        scope_id: str,
        policy: BudgetPolicy,
        amount: Decimal,
        t_now: float,
    ) -> list[str]:
        bad: list[str] = []
        spent, calls = self.usage_in_window(scope_kind, scope_id, policy.window_seconds, now=t_now)
        if policy.max_calls_per_window is not None and (calls + 1) > policy.max_calls_per_window:
            bad.append(
                f"{scope_kind} {scope_id!r} call rate limit exceeded: "
                f"{calls + 1} > {policy.max_calls_per_window} calls in {policy.window_seconds}s window"
            )
        if policy.max_cumulative_amount is not None and (spent + amount) > policy.max_cumulative_amount:
            bad.append(
                f"{scope_kind} {scope_id!r} cumulative budget exceeded: "
                f"{spent} + {amount} > {policy.max_cumulative_amount} in {policy.window_seconds}s window"
            )
        return bad

    def check(
        self,
        principal_id: str,
        root_token_id: str,
        action: str,
        amount: Decimal,
        now: float | None = None,
    ) -> list[str]:
        with self._lock:
            t_now = self._clock() if now is None else float(now)
            bad: list[str] = []
            p_pol = self._principal_budgets.get(principal_id, self._default_principal_budget)
            if p_pol is not None:
                bad.extend(self._check_scope("principal", principal_id, p_pol, amount, t_now))
            l_pol = self._lineage_budgets.get(root_token_id, self._default_lineage_budget)
            if l_pol is not None:
                bad.extend(self._check_scope("lineage", root_token_id, l_pol, amount, t_now))
            return bad

    def record(
        self,
        principal_id: str,
        root_token_id: str,
        action: str,
        amount: Decimal,
        tx_id: str,
        now: float | None = None,
    ) -> None:
        with self._lock:
            t_now = self._clock() if now is None else float(now)
            amt_str = format(amount, "f")
            self._conn.execute(
                """
                INSERT INTO budget_usage (scope_kind, scope_id, action, amount, ts, tx_id)
                VALUES (?, ?, ?, ?, ?, ?), (?, ?, ?, ?, ?, ?)
                """,
                (
                    "principal", principal_id, action, amt_str, t_now, tx_id,
                    "lineage", root_token_id, action, amt_str, t_now, tx_id,
                ),
            )
            self._conn.commit()

    # -- Durable irreversible-action stock cap (hash-chained, HMAC-sealed, fail-closed on restart) --

    @staticmethod
    def _row_to_stock_policy_dict(row: tuple[Any, ...]) -> dict[str, Any]:
        try:
            auths = json.loads(row[3])
        except Exception:
            auths = "__corrupt__"
        return {
            "scope": row[0],
            "max_irreversible_calls": row[1],
            "max_irreversible_amount": row[2],
            "trusted_authorities": auths,
            "record_hash": row[4],
            "seal_mac": row[5],
        }

    def _load_stock_policy_row(self, scope: str) -> dict[str, Any] | None:
        row = self._conn.execute(
            """
            SELECT scope, max_irreversible_calls, max_irreversible_amount,
                   trusted_authorities_json, record_hash, seal_mac
            FROM stock_policy_state
            WHERE scope = ?
            """,
            (scope,),
        ).fetchone()
        if row is None:
            return None
        return self._row_to_stock_policy_dict(row)

    def _load_usage_head(self, scope: str) -> dict[str, Any] | None:
        row = self._conn.execute(
            """
            SELECT scope, usage_count, head_hash, seal_mac
            FROM irreversible_usage_heads
            WHERE scope = ?
            """,
            (scope,),
        ).fetchone()
        if row is None:
            return None
        return {
            "scope": row[0],
            "usage_count": row[1],
            "head_hash": row[2],
            "seal_mac": row[3],
        }

    def _has_persisted_stock_state(self, scope: str) -> bool:
        if self._conn.execute(
            "SELECT 1 FROM stock_policy_state WHERE scope = ? LIMIT 1", (scope,)
        ).fetchone() is not None:
            return True
        if self._conn.execute(
            "SELECT 1 FROM irreversible_usage WHERE scope = ? LIMIT 1", (scope,)
        ).fetchone() is not None:
            return True
        if self._conn.execute(
            "SELECT 1 FROM irreversible_usage_heads WHERE scope = ? LIMIT 1", (scope,)
        ).fetchone() is not None:
            return True
        if self._conn.execute(
            "SELECT 1 FROM stock_replenishments WHERE scope = ? LIMIT 1", (scope,)
        ).fetchone() is not None:
            return True
        return False

    def has_stock_state(self, scope: str = "global") -> bool:
        """Return True if a stock policy or any persisted stock state exists for scope."""
        with self._lock:
            return (scope in self._stock_policies) or self._has_persisted_stock_state(scope)

    def _persist_stock_policy_locked(
        self,
        policy: Any,
        trusted_authorities: Mapping[str, str],
    ) -> dict[str, Any]:
        from .stock_budget import seal_stock_policy

        sealed = seal_stock_policy(
            seal_key=self._stock_seal_key,
            policy=policy,
            trusted_authorities=trusted_authorities,
        )
        self._conn.execute(
            """
            INSERT OR REPLACE INTO stock_policy_state (
                scope, max_irreversible_calls, max_irreversible_amount,
                trusted_authorities_json, record_hash, seal_mac
            )
            VALUES (?, ?, ?, ?, ?, ?)
            """,
            (
                sealed["scope"],
                sealed["max_irreversible_calls"],
                sealed["max_irreversible_amount"],
                canonical_json(sealed["trusted_authorities"]),
                sealed["record_hash"],
                sealed["seal_mac"],
            ),
        )
        return sealed

    def _verify_usage_chain_locked(self, scope: str) -> tuple[bool, list[str], list[dict[str, Any]], dict[str, Any] | None]:
        from .stock_budget import (
            compute_usage_head_seal,
            compute_usage_record_hash,
            compute_usage_row_seal,
        )

        if self._legacy_unsealed_usage_schema:
            has_rows = (
                self._conn.execute(
                    "SELECT 1 FROM irreversible_usage WHERE scope = ? LIMIT 1", (scope,)
                ).fetchone()
                is not None
            )
            if has_rows:
                return False, ["legacy unsealed irreversible_usage rows detected (fail closed)"], [], None
            return True, [], [], None

        usage = self._load_usage_records(scope)
        head = self._load_usage_head(scope)
        errors: list[str] = []

        if head is None:
            if usage:
                return (
                    False,
                    ["irreversible_usage rows exist without a sealed usage head (fail closed)"],
                    usage,
                    None,
                )
            return True, [], usage, None

        uh_count = head["usage_count"]
        uh_hash = head["head_hash"]
        uh_mac = head["seal_mac"]
        if isinstance(uh_count, bool) or not isinstance(uh_count, int) or uh_count < 0:
            errors.append("usage_head usage_count is invalid")
        elif uh_count == 0 and uh_hash != GENESIS_HASH:
            errors.append("usage_head head_hash must equal GENESIS_HASH when usage_count is 0")

        if isinstance(uh_count, int) and not isinstance(uh_count, bool) and isinstance(uh_hash, str) and isinstance(uh_mac, str):
            expected_head_mac = compute_usage_head_seal(
                self._stock_seal_key, scope, uh_count, uh_hash
            )
            if not hmac.compare_digest(uh_mac.lower(), expected_head_mac.lower()):
                errors.append("usage_head seal_mac mismatch (tampered usage head or wrong seal key)")
        else:
            errors.append("usage_head fields invalid")

        prev_hash = GENESIS_HASH
        for idx, u in enumerate(usage):
            if u["seq"] != idx:
                errors.append(f"usage {idx}: seq mismatch: got {u['seq']}, expected {idx}")
            if u["prev_hash"] != prev_hash:
                errors.append(f"usage {idx}: prev_hash mismatch (broken usage chain)")
            expected_hash = compute_usage_record_hash(u)
            if not isinstance(u["record_hash"], str) or not hmac.compare_digest(
                u["record_hash"].lower(), expected_hash.lower()
            ):
                errors.append(f"usage {idx}: record_hash mismatch (tampered usage row)")
            expected_mac = compute_usage_row_seal(
                self._stock_seal_key, scope, u["seq"], str(u["record_hash"])
            )
            if not isinstance(u["seal_mac"], str) or not hmac.compare_digest(
                u["seal_mac"].lower(), expected_mac.lower()
            ):
                errors.append(f"usage {idx}: seal_mac mismatch (forged usage row or wrong seal key)")
            prev_hash = str(u["record_hash"])

        if isinstance(uh_count, int) and not isinstance(uh_count, bool) and len(usage) != uh_count:
            errors.append(
                f"usage_head count mismatch: ledger has {len(usage)} rows, sealed head expects {uh_count}"
            )
        if isinstance(uh_hash, str) and not hmac.compare_digest(prev_hash.lower(), uh_hash.lower()):
            errors.append("usage_head head_hash mismatch: tail usage record does not match sealed head")

        return (not errors), errors, usage, head

    def register_stock_authority(self, authority_id: str, pubkey_hex: str) -> None:
        from .stock_budget import IrreversibleStockPolicy, verify_stock_policy_record

        if not authority_id or not isinstance(authority_id, str):
            raise ValueError("authority_id must be a non-empty string")
        raw = bytes.fromhex(pubkey_hex)
        if len(raw) != 32:
            raise ValueError("authority pubkey_hex must decode to 32 bytes")
        with self._lock:
            self._stock_authorities[authority_id] = raw.hex()
            rows = self._conn.execute(
                """
                SELECT scope, max_irreversible_calls, max_irreversible_amount,
                       trusted_authorities_json, record_hash, seal_mac
                FROM stock_policy_state
                """
            ).fetchall()
            for r in rows:
                pol_row = self._row_to_stock_policy_dict(r)
                ok, errs = verify_stock_policy_record(
                    pol_row,
                    seal_key=self._stock_seal_key,
                    expected_scope=str(r[0]),
                )
                if not ok:
                    raise InvariantViolation(
                        "stock_budget",
                        f"persisted stock_policy_state invalid for scope {r[0]!r}: {'; '.join(errs)}",
                    )
                merged_auths = dict(pol_row["trusted_authorities"])
                merged_auths[authority_id] = raw.hex()
                pol = IrreversibleStockPolicy(
                    max_irreversible_calls=pol_row["max_irreversible_calls"],
                    max_irreversible_amount=pol_row["max_irreversible_amount"],
                    scope=pol_row["scope"],
                )
                self._persist_stock_policy_locked(pol, merged_auths)
            if rows:
                self._conn.commit()

    def set_irreversible_stock(
        self,
        policy: Any,
        *,
        trusted_authorities: Mapping[str, str] | None = None,
    ) -> None:
        from .stock_budget import seal_usage_head, verify_stock_policy_record

        with self._lock:
            scope = policy.scope
            # Fail closed if an existing persisted policy or usage chain is tampered.
            existing_pol = self._load_stock_policy_row(scope)
            merged_auths = dict(self._stock_authorities)
            if existing_pol is not None:
                ok_pol, pol_errs = verify_stock_policy_record(
                    existing_pol,
                    seal_key=self._stock_seal_key,
                    expected_scope=scope,
                )
                if not ok_pol:
                    raise InvariantViolation(
                        "stock_budget",
                        f"persisted stock_policy_state invalid for scope {scope!r}: {'; '.join(pol_errs)}",
                    )
                for aid, pk in existing_pol["trusted_authorities"].items():
                    merged_auths.setdefault(aid, pk)

            ok_u, u_errs, usage, head = self._verify_usage_chain_locked(scope)
            if not ok_u:
                raise InvariantViolation(
                    "stock_budget",
                    f"persisted irreversible_usage chain invalid for scope {scope!r}: {'; '.join(u_errs)}",
                )

            if trusted_authorities is not None:
                for aid, pk in trusted_authorities.items():
                    if not aid or not isinstance(aid, str):
                        raise ValueError("authority_id must be a non-empty string")
                    raw = bytes.fromhex(pk)
                    if len(raw) != 32:
                        raise ValueError("authority pubkey_hex must decode to 32 bytes")
                    merged_auths[aid] = raw.hex()

            self._stock_authorities.update(merged_auths)
            self._stock_policies[scope] = policy
            self._persist_stock_policy_locked(policy, merged_auths)

            if head is None:
                genesis_head = seal_usage_head(
                    seal_key=self._stock_seal_key,
                    scope=scope,
                    usage_count=0,
                    head_hash=GENESIS_HASH,
                )
                self._conn.execute(
                    """
                    INSERT INTO irreversible_usage_heads (scope, usage_count, head_hash, seal_mac)
                    VALUES (?, ?, ?, ?)
                    """,
                    (
                        genesis_head["scope"],
                        genesis_head["usage_count"],
                        genesis_head["head_hash"],
                        genesis_head["seal_mac"],
                    ),
                )
            self._conn.commit()

    def _load_usage_records(self, scope: str) -> list[dict[str, Any]]:
        rows = self._conn.execute(
            """
            SELECT seq, scope, principal_id, root_token_id, action, calls,
                   amount, ts, tx_id, prev_hash, record_hash, seal_mac
            FROM irreversible_usage
            WHERE scope = ?
            ORDER BY id ASC
            """,
            (scope,),
        ).fetchall()
        return [
            {
                "seq": r[0],
                "scope": r[1],
                "principal_id": r[2],
                "root_token_id": r[3],
                "action": r[4],
                "calls": r[5],
                "amount": r[6],
                "ts": r[7],
                "tx_id": r[8],
                "prev_hash": r[9],
                "record_hash": r[10],
                "seal_mac": r[11],
            }
            for r in rows
        ]

    def _load_replenishment_dicts(self, scope: str) -> list[dict[str, Any]]:
        rows = self._conn.execute(
            """
            SELECT record_json, seq, replenishment_id, authority_id, authority_pubkey_hex,
                   add_calls, add_amount, reason, issued_at, expires_at,
                   prev_hash, record_hash, signature_hex
            FROM stock_replenishments
            WHERE scope = ?
            ORDER BY seq ASC
            """,
            (scope,),
        ).fetchall()
        out: list[dict[str, Any]] = []
        for r in rows:
            # Reconstruct from explicit columns so direct SQL tampering of any column is caught.
            try:
                parsed = json.loads(r[0])
                rec_ver = parsed.get("record_version", "1") if isinstance(parsed, dict) else "1"
            except Exception:
                rec_ver = "corrupt"
            out.append(
                {
                    "record_version": rec_ver,
                    "scope": scope,
                    "seq": r[1],
                    "replenishment_id": r[2],
                    "authority_id": r[3],
                    "authority_pubkey_hex": r[4],
                    "add_calls": r[5],
                    "add_amount": r[6],
                    "reason": r[7],
                    "issued_at": r[8],
                    "expires_at": r[9],
                    "prev_hash": r[10],
                    "record_hash": r[11],
                    "signature_hex": r[12],
                }
            )
        return out

    def irreversible_usage_total(self, scope: str = "global") -> tuple[Decimal, int]:
        """Return total irreversible (amount, calls) across all time (no window cutoff)."""
        with self._lock:
            rows = self._conn.execute(
                "SELECT amount FROM irreversible_usage WHERE scope = ?",
                (scope,),
            ).fetchall()
            total = Decimal("0")
            for (amt_str,) in rows:
                total += Decimal(amt_str)
            return total, len(rows)

    def stock_replenishments(self, scope: str = "global") -> list[Any]:
        from .stock_budget import StockReplenishment

        with self._lock:
            return [StockReplenishment.from_dict(d) for d in self._load_replenishment_dicts(scope)]

    def stock_head(self, scope: str = "global") -> tuple[int, str]:
        """Return (next_seq, prev_hash) for signing the next chained replenishment."""
        with self._lock:
            row = self._conn.execute(
                """
                SELECT seq, record_hash FROM stock_replenishments
                WHERE scope = ?
                ORDER BY seq DESC
                LIMIT 1
                """,
                (scope,),
            ).fetchone()
            if row is None:
                return 0, GENESIS_HASH
            return int(row[0]) + 1, str(row[1])

    def apply_stock_replenishment(
        self,
        record: Any,
        *,
        now: int | None = None,
    ) -> Any:
        """Verify and durably persist a signed human-authority stock replenishment."""
        from .stock_budget import (
            StockReplenishment,
            verify_stock_policy_record,
            verify_stock_replenishment,
        )

        with self._lock:
            d = record.to_dict() if isinstance(record, StockReplenishment) else dict(record)
            scope = str(d.get("scope", "global"))

            # Fail closed if persisted policy/authorities or usage chain is missing or tampered.
            pol_row = self._load_stock_policy_row(scope)
            if pol_row is None:
                raise InvariantViolation(
                    "stock_budget",
                    f"sealed stock_policy_state missing for scope {scope!r} (fail closed)",
                )
            ok_pol, pol_errs = verify_stock_policy_record(
                pol_row,
                seal_key=self._stock_seal_key,
                expected_scope=scope,
            )
            if not ok_pol:
                raise InvariantViolation(
                    "stock_budget",
                    f"persisted stock_policy_state invalid for scope {scope!r}: {'; '.join(pol_errs)}",
                )
            active_auths = dict(pol_row["trusted_authorities"])

            ok_u, u_errs, _, head = self._verify_usage_chain_locked(scope)
            if not ok_u:
                raise InvariantViolation(
                    "stock_budget",
                    f"persisted irreversible_usage chain invalid for scope {scope!r}: {'; '.join(u_errs)}",
                )
            if head is None:
                raise InvariantViolation(
                    "stock_budget",
                    f"sealed usage_head missing for scope {scope!r} (fail closed)",
                )

            existing = self._load_replenishment_dicts(scope)

            # Fail closed if existing persisted chain was tampered with.
            prev_hash = GENESIS_HASH
            seen_ids: set[str] = set()
            for idx, ex in enumerate(existing):
                ok_ex, errs_ex = verify_stock_replenishment(
                    ex,
                    trusted_authorities=active_auths,
                    expected_seq=idx,
                    expected_prev_hash=prev_hash,
                    seen_ids=seen_ids,
                    expected_scope=scope,
                    now=None,
                )
                if not ok_ex:
                    raise InvariantViolation(
                        "stock_budget",
                        f"persisted replenishment chain invalid at seq {idx}: {'; '.join(errs_ex)}",
                    )
                seen_ids.add(ex["replenishment_id"])
                prev_hash = ex["record_hash"]

            # Also check global replenishment_id uniqueness across all scopes (replay prevention).
            all_ids = {
                row[0]
                for row in self._conn.execute(
                    "SELECT replenishment_id FROM stock_replenishments"
                ).fetchall()
            }
            seen_ids.update(all_ids)

            t_now = int(self._clock()) if now is None else int(now)
            ok, errs = verify_stock_replenishment(
                d,
                trusted_authorities=active_auths,
                expected_seq=len(existing),
                expected_prev_hash=prev_hash,
                seen_ids=seen_ids,
                expected_scope=scope,
                now=t_now,
            )
            if not ok:
                raise InvariantViolation("stock_budget", "; ".join(errs))

            rec = StockReplenishment.from_dict(d)
            self._conn.execute(
                """
                INSERT INTO stock_replenishments (
                    scope, seq, replenishment_id, authority_id, authority_pubkey_hex,
                    add_calls, add_amount, reason, issued_at, expires_at,
                    prev_hash, record_hash, signature_hex, record_json
                )
                VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
                """,
                (
                    rec.scope,
                    rec.seq,
                    rec.replenishment_id,
                    rec.authority_id,
                    rec.authority_pubkey_hex,
                    rec.add_calls,
                    rec.add_amount,
                    rec.reason,
                    rec.issued_at,
                    rec.expires_at,
                    rec.prev_hash,
                    rec.record_hash,
                    rec.signature_hex,
                    canonical_json(rec.to_dict()),
                ),
            )
            self._conn.commit()
            return rec

    def check_irreversible_stock(
        self,
        amount: Decimal,
        *,
        calls: int = 1,
        scope: str = "global",
    ) -> list[str]:
        """Check durable irreversible stock cap, usage chain, policy seal, and replenishment chain.

        Fail-closed restart rule:
        - If no stock policy was ever persisted/configured and no usage rows, usage head,
          or replenishments exist for `scope`, return [] (backward-compatible for
          deployments that do not use the stock cap).
        - If any stock policy, usage row, usage head, or replenishment exists for `scope`,
          a valid HMAC-sealed `stock_policy_state` row and a valid hash-chained,
          HMAC-sealed `irreversible_usage` ledger matching `irreversible_usage_heads`
          are required; missing or tampered configuration, wrong seal key, or tampered
          usage/replenishment rows reject the action (fail closed).
        """
        from .stock_budget import verify_stock_ledger, verify_stock_policy_record

        with self._lock:
            if self._legacy_unsealed_usage_schema:
                has_legacy = (
                    self._conn.execute(
                        "SELECT 1 FROM irreversible_usage WHERE scope = ? LIMIT 1", (scope,)
                    ).fetchone()
                    is not None
                )
                if has_legacy:
                    return ["legacy unsealed irreversible_usage rows detected (fail closed)"]

            pol_row = self._load_stock_policy_row(scope)
            usage = self._load_usage_records(scope)
            head = self._load_usage_head(scope)
            repls = self._load_replenishment_dicts(scope)

            has_any = (
                pol_row is not None
                or bool(usage)
                or head is not None
                or bool(repls)
                or scope in self._stock_policies
            )
            if not has_any:
                return []

            if pol_row is None:
                return [
                    f"persisted stock state exists for scope {scope!r} but sealed stock_policy_state is missing (fail closed)"
                ]

            ok_pol, pol_errs = verify_stock_policy_record(
                pol_row,
                seal_key=self._stock_seal_key,
                expected_scope=scope,
            )
            if not ok_pol:
                return pol_errs

            ok, errs = verify_stock_ledger(
                initial_max_calls=pol_row["max_irreversible_calls"],
                initial_max_amount=pol_row["max_irreversible_amount"],
                scope=scope,
                usage_records=usage,
                replenishments=repls,
                trusted_authorities=pol_row["trusted_authorities"],
                proposed_calls=calls,
                proposed_amount=amount,
                check_expiry_at=None,
                usage_head=head,
                usage_seal_key_hex=self._stock_seal_key.hex(),
                require_usage_chain=True,
                stock_policy=pol_row,
            )
            return [] if ok else errs

    def record_irreversible(
        self,
        principal_id: str,
        root_token_id: str,
        action: str,
        amount: Decimal,
        tx_id: str,
        *,
        now: float | None = None,
        scope: str = "global",
    ) -> None:
        from .stock_budget import seal_usage_head, seal_usage_record

        with self._lock:
            ok_u, u_errs, usage, head = self._verify_usage_chain_locked(scope)
            if not ok_u:
                raise InvariantViolation(
                    "stock_budget",
                    f"cannot record irreversible usage: existing chain invalid ({'; '.join(u_errs)})",
                )
            t_now = self._clock() if now is None else float(now)
            next_seq = len(usage)
            prev_hash = head["head_hash"] if head is not None else GENESIS_HASH
            sealed_row = seal_usage_record(
                seal_key=self._stock_seal_key,
                seq=next_seq,
                prev_hash=prev_hash,
                scope=scope,
                principal_id=principal_id,
                root_token_id=root_token_id,
                action=action,
                calls=1,
                amount=amount,
                ts=t_now,
                tx_id=tx_id,
            )
            new_head = seal_usage_head(
                seal_key=self._stock_seal_key,
                scope=scope,
                usage_count=next_seq + 1,
                head_hash=sealed_row["record_hash"],
            )
            self._conn.execute(
                """
                INSERT INTO irreversible_usage (
                    seq, scope, principal_id, root_token_id, action, calls,
                    amount, ts, tx_id, prev_hash, record_hash, seal_mac
                )
                VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
                """,
                (
                    sealed_row["seq"],
                    sealed_row["scope"],
                    sealed_row["principal_id"],
                    sealed_row["root_token_id"],
                    sealed_row["action"],
                    sealed_row["calls"],
                    sealed_row["amount"],
                    sealed_row["ts"],
                    sealed_row["tx_id"],
                    sealed_row["prev_hash"],
                    sealed_row["record_hash"],
                    sealed_row["seal_mac"],
                ),
            )
            self._conn.execute(
                """
                INSERT OR REPLACE INTO irreversible_usage_heads (
                    scope, usage_count, head_hash, seal_mac
                )
                VALUES (?, ?, ?, ?)
                """,
                (
                    new_head["scope"],
                    new_head["usage_count"],
                    new_head["head_hash"],
                    new_head["seal_mac"],
                ),
            )
            self._conn.commit()

    def export_stock_state(
        self,
        scope: str = "global",
        *,
        proposed_calls: int = 0,
        proposed_amount: Decimal = Decimal("0"),
        check_expiry_at: int | None = None,
        include_seal_key: bool = True,
    ) -> dict[str, Any]:
        """Export durable stock state in the exact JSON schema accepted by `tcb-rs`."""
        with self._lock:
            pol_row = self._load_stock_policy_row(scope)
            pol = self._stock_policies.get(scope)
            if pol_row is None and pol is None:
                raise KeyError(f"no irreversible stock policy configured for scope {scope!r}")
            if pol_row is not None:
                init_calls = pol_row["max_irreversible_calls"]
                init_amt = pol_row["max_irreversible_amount"]
                auths = (
                    dict(pol_row["trusted_authorities"])
                    if isinstance(pol_row["trusted_authorities"], Mapping)
                    else dict(self._stock_authorities)
                )
            else:
                init_calls = pol.max_irreversible_calls
                init_amt = (
                    format(pol.max_irreversible_amount, "f")
                    if pol.max_irreversible_amount is not None
                    else None
                )
                auths = dict(self._stock_authorities)
            payload: dict[str, Any] = {
                "scope": scope,
                "initial_max_calls": init_calls,
                "initial_max_amount": init_amt,
                "usage_records": self._load_usage_records(scope),
                "usage_head": self._load_usage_head(scope),
                "replenishments": self._load_replenishment_dicts(scope),
                "trusted_authorities": auths,
                "proposed_calls": proposed_calls,
                "proposed_amount": format(proposed_amount, "f"),
                "require_usage_chain": True,
            }
            if pol_row is not None:
                payload["stock_policy"] = pol_row
            if include_seal_key:
                payload["usage_seal_key_hex"] = self._stock_seal_key.hex()
            if check_expiry_at is not None:
                payload["check_expiry_at"] = int(check_expiry_at)
            return payload


# ---------------------------------------------------------------------------
# Cryptographic Policy Lineage & Non-Relaxation Anchors
# ---------------------------------------------------------------------------

class PolicyRelaxationError(InvariantViolation):
    """Raised when a proposed policy update relaxes root or current safety bounds."""

    def __init__(self, report: RefinementReport) -> None:
        self.report = report
        self.counterexample = report.counterexample
        super().__init__("POLICY-LINEAGE", report.reason)


@dataclass(frozen=True)
class PolicyAnchor:
    """Immutable hash-chained, HMAC-signed snapshot of an admissible Policy."""
    seq: int
    author_id: str
    policy_digest: str
    policy_json: str
    prev_hash: str
    anchor_hash: str
    signature: str

    def policy(self) -> Policy:
        return Policy.from_dict(json.loads(self.policy_json))

    def body(self) -> dict[str, Any]:
        return {
            "seq": self.seq,
            "author_id": self.author_id,
            "policy_digest": self.policy_digest,
            "policy": json.loads(self.policy_json),
            "prev_hash": self.prev_hash,
        }

    def compute_hash(self) -> str:
        return sha256_hex(canonical_json(self.body()))

    def to_dict(self) -> dict[str, Any]:
        d = self.body()
        d["anchor_hash"] = self.anchor_hash
        d["signature"] = self.signature
        return d


class PolicyAnchorChain:
    """Hash-chained, HMAC-signed monotonic policy lineage rooted at Policy_0.

    Policies may tighten dynamically at runtime, but every transition must:
    1. Carry a valid HMAC signature from the policy authority key.
    2. Satisfy the pure-Python decision-procedure non-relaxation check (not machine-checked) against BOTH Policy_0
       (the root policy) and the immediately preceding policy.
    """

    def __init__(
        self,
        root_policy: Policy,
        *,
        author_id: str = "root",
        authority_key: bytes | None = None,
        db_path: str = ":memory:",
        conn: sqlite3.Connection | None = None,
        lock: threading.RLock | None = None,
    ) -> None:
        self._authority_key = authority_key if authority_key is not None else secrets.token_bytes(32)
        self._lock = lock if lock is not None else threading.RLock()
        if conn is not None:
            self._conn = conn
            self._finalizer = None
        else:
            self._conn = sqlite3.connect(db_path, check_same_thread=False)
            self._finalizer = weakref.finalize(self, self._conn.close)
            if db_path != ":memory:":
                self._conn.execute("PRAGMA journal_mode=WAL;")
                self._conn.execute("PRAGMA synchronous=FULL;")
        with self._lock:
            self._conn.execute(
                """
                CREATE TABLE IF NOT EXISTS policy_anchors (
                    seq INTEGER PRIMARY KEY,
                    author_id TEXT NOT NULL,
                    policy_digest TEXT NOT NULL,
                    policy_json TEXT NOT NULL,
                    prev_hash TEXT NOT NULL,
                    anchor_hash TEXT NOT NULL,
                    signature TEXT NOT NULL
                )
                """
            )
            self._conn.commit()
            row = self._conn.execute("SELECT COUNT(*) FROM policy_anchors").fetchone()
            if row[0] == 0:
                self._insert_anchor(seq=0, author_id=author_id, policy=root_policy, prev_hash=GENESIS_HASH)
            else:
                # Restored from SQLite (e.g. process restart): verify the full
                # persisted lineage before it can be trusted. Fail closed.
                self.require_valid_chain()

    def close(self) -> None:
        with self._lock:
            if self._finalizer is not None:
                self._finalizer()

    def _sign_anchor(self, seq: int, anchor_hash: str) -> str:
        msg = f"policy_anchor:{seq}:{anchor_hash}".encode("utf-8")
        return hmac.new(self._authority_key, msg, hashlib.sha256).hexdigest()

    def _sign_proposal(self, next_seq: int, prev_hash: str, author_id: str, policy_digest: str) -> str:
        msg = f"policy_propose:{next_seq}:{prev_hash}:{author_id}:{policy_digest}".encode("utf-8")
        return hmac.new(self._authority_key, msg, hashlib.sha256).hexdigest()

    def _insert_anchor(self, *, seq: int, author_id: str, policy: Policy, prev_hash: str) -> PolicyAnchor:
        policy_dict = policy.to_dict()
        policy_json = canonical_json(policy_dict)
        policy_digest = policy.digest()
        body = {
            "seq": seq,
            "author_id": author_id,
            "policy_digest": policy_digest,
            "policy": policy_dict,
            "prev_hash": prev_hash,
        }
        anchor_hash = sha256_hex(canonical_json(body))
        sig = self._sign_anchor(seq, anchor_hash)
        self._conn.execute(
            """
            INSERT INTO policy_anchors (
                seq, author_id, policy_digest, policy_json, prev_hash, anchor_hash, signature
            ) VALUES (?, ?, ?, ?, ?, ?, ?)
            """,
            (seq, author_id, policy_digest, policy_json, prev_hash, anchor_hash, sig),
        )
        self._conn.commit()
        return PolicyAnchor(
            seq=seq,
            author_id=author_id,
            policy_digest=policy_digest,
            policy_json=policy_json,
            prev_hash=prev_hash,
            anchor_hash=anchor_hash,
            signature=sig,
        )

    @staticmethod
    def _row_to_anchor(row: tuple[Any, ...]) -> PolicyAnchor:
        return PolicyAnchor(
            seq=row[0],
            author_id=row[1],
            policy_digest=row[2],
            policy_json=row[3],
            prev_hash=row[4],
            anchor_hash=row[5],
            signature=row[6],
        )

    @property
    def anchors(self) -> list[PolicyAnchor]:
        with self._lock:
            rows = self._conn.execute(
                """
                SELECT seq, author_id, policy_digest, policy_json, prev_hash, anchor_hash, signature
                FROM policy_anchors
                ORDER BY seq ASC
                """
            ).fetchall()
            return [self._row_to_anchor(r) for r in rows]

    @property
    def head(self) -> str:
        with self._lock:
            row = self._conn.execute(
                "SELECT anchor_hash FROM policy_anchors ORDER BY seq DESC LIMIT 1"
            ).fetchone()
            return row[0] if row else GENESIS_HASH

    @property
    def root_policy(self) -> Policy:
        with self._lock:
            row = self._conn.execute(
                "SELECT policy_json FROM policy_anchors WHERE seq = 0"
            ).fetchone()
            return Policy.from_dict(json.loads(row[0]))

    @property
    def current_policy(self) -> Policy:
        with self._lock:
            row = self._conn.execute(
                "SELECT policy_json FROM policy_anchors ORDER BY seq DESC LIMIT 1"
            ).fetchone()
            return Policy.from_dict(json.loads(row[0]))

    def authorize_update(self, new_policy: Policy, author_id: str) -> str:
        """Mint an authority HMAC signature authorizing the next policy transition."""
        with self._lock:
            row = self._conn.execute(
                "SELECT seq, anchor_hash FROM policy_anchors ORDER BY seq DESC LIMIT 1"
            ).fetchone()
            next_seq = (row[0] + 1) if row else 0
            prev_hash = row[1] if row else GENESIS_HASH
            return self._sign_proposal(next_seq, prev_hash, author_id, new_policy.digest())

    def propose_update(self, new_policy: Policy, author_id: str, signature: str) -> PolicyAnchor:
        """Verify authority signature and exact monotonic non-relaxation, then append."""
        with self._lock:
            row = self._conn.execute(
                "SELECT seq, anchor_hash FROM policy_anchors ORDER BY seq DESC LIMIT 1"
            ).fetchone()
            next_seq = (row[0] + 1) if row else 0
            prev_hash = row[1] if row else GENESIS_HASH
            expected_sig = self._sign_proposal(next_seq, prev_hash, author_id, new_policy.digest())
            if not isinstance(signature, str) or not hmac.compare_digest(signature, expected_sig):
                raise InvariantViolation(
                    "POLICY-LINEAGE",
                    "policy update rejected: invalid or forged authority signature",
                )
            root_rep = verify_monotonic_refinement(self.root_policy, new_policy)
            if not root_rep.is_refinement:
                raise PolicyRelaxationError(root_rep)
            cur_rep = verify_monotonic_refinement(self.current_policy, new_policy)
            if not cur_rep.is_refinement:
                raise PolicyRelaxationError(cur_rep)
            return self._insert_anchor(
                seq=next_seq,
                author_id=author_id,
                policy=new_policy,
                prev_hash=prev_hash,
            )

    def verify_chain(self) -> tuple[bool, list[str]]:
        """Verify hash chain, HMAC signatures, policy digests, and monotonic non-relaxation."""
        bad: list[str] = []
        anchors = self.anchors
        if not anchors:
            return False, ["policy anchor chain is empty"]
        prev = GENESIS_HASH
        root_pol: Policy | None = None
        prev_pol: Policy | None = None
        for i, a in enumerate(anchors):
            if a.seq != i:
                bad.append(f"anchor {i}: sequence gap (got {a.seq})")
            if a.prev_hash != prev:
                bad.append(f"anchor {i}: prev_hash mismatch")
            pol = a.policy()
            if a.policy_digest != pol.digest():
                bad.append(f"anchor {i}: policy_digest mismatch")
            if a.compute_hash() != a.anchor_hash:
                bad.append(f"anchor {i}: anchor_hash mismatch (tampered)")
            expected_sig = self._sign_anchor(a.seq, a.anchor_hash)
            if not hmac.compare_digest(a.signature, expected_sig):
                bad.append(f"anchor {i}: HMAC signature invalid (tampered or foreign)")
            if root_pol is None:
                root_pol = pol
            else:
                r_root = verify_monotonic_refinement(root_pol, pol)
                if not r_root.is_refinement:
                    bad.append(f"anchor {i}: relaxes root policy ({r_root.reason})")
                if prev_pol is not None:
                    r_prev = verify_monotonic_refinement(prev_pol, pol)
                    if not r_prev.is_refinement:
                        bad.append(f"anchor {i}: relaxes previous policy ({r_prev.reason})")
            prev_pol = pol
            prev = a.anchor_hash
        return not bad, bad

    def require_valid_chain(self) -> None:
        """Raise InvariantViolation unless the persisted anchor chain verifies completely."""
        try:
            ok, problems = self.verify_chain()
        except Exception as exc:  # malformed persisted rows must also fail closed
            ok, problems = False, [f"policy anchor chain unreadable: {type(exc).__name__}: {exc}"]
        if not ok:
            raise InvariantViolation(
                "policy_lineage",
                "persisted policy anchor chain failed verification (fail closed): " + "; ".join(problems),
            )

    def export_chain(self) -> list[dict[str, Any]]:
        """Export canonical JSON-serializable anchors for cross-language verification."""
        return [a.to_dict() for a in self.anchors]


class VerboundKernel(TransactionalEngine):
    """The Verbound Proof-Carrying Agent Kernel: Layer 1 + Layer 2 in one boundary."""

    def __init__(
        self,
        policy: Policy,
        state: WorldState | None = None,
        *,
        db_path: str = ":memory:",
        signing_key: bytes | None = None,
        provenance_secret: bytes | None = None,
        verifier_secret: bytes | None = None,
        policy_authority_key: bytes | None = None,
        policy_author: str = "root",
        budget_clock_fn: Callable[[], float] | None = None,
        lease_min_free_share: float = 0.0,
        stock_seal_key: bytes | None = None,
    ) -> None:
        from .stock_budget import derive_stock_seal_key

        self.state = state or WorldState()
        self.ledger = CausalLedger(db_path=db_path, signing_key=signing_key)
        super().__init__(self.state, self.ledger)
        effective_stock_key = (
            bytes(stock_seal_key)
            if stock_seal_key is not None
            else derive_stock_seal_key(self.ledger._signing_key)
        )
        self.budgets = BudgetLedger(
            conn=self.ledger._conn,
            lock=self.ledger._lock,
            clock_fn=budget_clock_fn,
            stock_seal_key=effective_stock_key,
        )
        self.policy_chain = PolicyAnchorChain(
            policy,
            author_id=policy_author,
            authority_key=policy_authority_key,
            conn=self.ledger._conn,
            lock=self.ledger._lock,
        )
        # Fail closed on startup: a tampered, loosened, or foreign-signed persisted
        # policy lineage must never become the active policy after a restart.
        try:
            self.policy_chain.require_valid_chain()
            active_policy = self.policy_chain.current_policy
        except InvariantViolation:
            self.ledger.close()
            raise
        except Exception as exc:
            self.ledger.close()
            raise InvariantViolation(
                "policy_lineage",
                f"persisted policy anchor chain unreadable on startup (fail closed): {type(exc).__name__}: {exc}",
            ) from exc
        self.policy = active_policy
        self.provenance = ProvenanceAuthority(secret=provenance_secret)
        self._tick = 0
        self.verifier = ProofVerifier(
            active_policy,
            self.state.root,
            lambda: self.ledger.head,
            provenance=self.provenance,
            clock_fn=lambda: self.leases.now if hasattr(self, "leases") else self._tick,
            secret=verifier_secret,
        )
        self.leases = LeaseRegistry(
            self.ledger,
            self.state.root,
            self.verifier.verify_principal,
            min_free_share=lease_min_free_share,
        )

    def close(self) -> None:
        self.ledger.close()

    def __enter__(self) -> "VerboundKernel":
        return self

    def __exit__(self, exc_type: Any, exc: Any, tb: Any) -> None:
        self.close()

    def register_principal(self, principal_id: str) -> PrincipalCredential:
        with self._lock:
            return self.verifier.register_principal(principal_id)

    def approve_irreversible(
        self,
        approver: PrincipalCredential,
        action: str,
        args: Mapping[str, Any],
        state_root: str | None = None,
    ) -> ApprovalToken:
        with self._lock:
            return self.verifier.mint_approval(approver, action, args, state_root=state_root)

    def apply_stock_replenishment(
        self,
        record: Any,
        *,
        now: int | None = None,
    ) -> Any:
        """Verify, durably persist, and audit-log a signed human-authority stock replenishment."""
        with self._lock:
            root = self.state.root()
            auth_id = (
                getattr(record, "authority_id", None)
                or (record.get("authority_id") if isinstance(record, Mapping) else None)
                or "unknown"
            )
            try:
                rec = self.budgets.apply_stock_replenishment(record, now=now)
            except InvariantViolation as exc:
                self.ledger.append(
                    tx_id="-",
                    kind="stock_replenishment_rejected",
                    agent_id=str(auth_id),
                    action="apply_stock_replenishment",
                    proof_digest=None,
                    state_before=root,
                    state_after=root,
                    counterfactual={"applied": False},
                    detail={"reason": exc.reason},
                )
                raise
            self.ledger.append(
                tx_id=f"repl-{rec.seq}",
                kind="stock_replenishment",
                agent_id=rec.authority_id,
                action="apply_stock_replenishment",
                proof_digest=None,
                state_before=root,
                state_after=root,
                counterfactual={"applied": True, "seq": rec.seq},
                detail={
                    "replenishment_id": rec.replenishment_id,
                    "scope": rec.scope,
                    "add_calls": rec.add_calls,
                    "add_amount": rec.add_amount,
                    "record_hash": rec.record_hash,
                },
            )
            return rec

    def apply_policy_update(
        self,
        new_policy: Policy,
        author_id: str,
        signature: str,
    ) -> PolicyAnchor:
        """Atomically verify and apply a signed monotonic policy update."""
        with self._lock:
            root = self.state.root()
            try:
                anchor = self.policy_chain.propose_update(new_policy, author_id, signature)
            except PolicyRelaxationError as exc:
                self.ledger.append(
                    tx_id="-",
                    kind="policy_update_rejected",
                    agent_id=author_id,
                    action="apply_policy_update",
                    proof_digest=None,
                    state_before=root,
                    state_after=root,
                    counterfactual={"applied": False},
                    detail={
                        "reason": exc.report.reason,
                        "counterexample": exc.counterexample,
                        "proposed_policy_digest": new_policy.digest(),
                    },
                )
                raise
            except InvariantViolation as exc:
                self.ledger.append(
                    tx_id="-",
                    kind="policy_update_rejected",
                    agent_id=author_id,
                    action="apply_policy_update",
                    proof_digest=None,
                    state_before=root,
                    state_after=root,
                    counterfactual={"applied": False},
                    detail={
                        "reason": exc.reason,
                        "proposed_policy_digest": new_policy.digest(),
                    },
                )
                raise

            self.policy = new_policy
            self.verifier.policy = new_policy
            self.ledger.append(
                tx_id=f"pol-{anchor.seq}",
                kind="policy_update",
                agent_id=author_id,
                action="apply_policy_update",
                proof_digest=None,
                state_before=root,
                state_after=root,
                counterfactual={"applied": True, "seq": anchor.seq},
                detail={
                    "seq": anchor.seq,
                    "policy_digest": anchor.policy_digest,
                    "anchor_hash": anchor.anchor_hash,
                },
            )
            return anchor

    def prove(self, req: ActionRequest) -> ActionProof:
        """Construct a proof or raise ProofConstructionError (and record the rejection)."""
        with self._lock:
            try:
                return self.verifier.construct(req)
            except ProofConstructionError as exc:
                root = self.state.root()
                self.ledger.append(
                    tx_id="-",
                    kind="rejected",
                    agent_id=req.agent_id,
                    action=req.action,
                    proof_digest=None,
                    state_before=root,
                    state_after=root,
                    counterfactual={"executed": False},
                    detail={"stage": "proof_construction", "violations": exc.violations},
                )
                raise

    def execute(
        self,
        proof: Any,
        tx_id: str | None = None,
        *,
        approval: ApprovalToken | None = None,
    ) -> LedgerEntry:
        """Atomically verify proof, lease, and effect-class gate, then execute and commit."""
        with self._lock:
            bad = self.verifier.check_proof(proof)
            if bad:
                root = self.state.root()
                agent = getattr(proof, "agent_id", "?")
                action = getattr(proof, "action", "?")
                self.ledger.append(
                    tx_id=tx_id or "-",
                    kind="rejected",
                    agent_id=str(agent),
                    action=str(action),
                    proof_digest=None,
                    state_before=root,
                    state_after=root,
                    counterfactual={"executed": False},
                    detail={"stage": "execution", "violations": bad},
                )
                raise ExecutionRejected(bad)

            spec = self._handlers.get(proof.action)
            if spec is None:
                raise ExecutionRejected([f"no handler for action {proof.action!r}"])

            # I-3: If the target resource is managed by LeaseRegistry, require an active lease.
            target_res = proof.args.get("resource")
            if target_res is not None and target_res in self.leases.capacity:
                if not self.leases.has_active_lease(str(target_res), proof.agent_id):
                    reason = (
                        f"I-3 lease required: {proof.agent_id!r} holds no active lease on "
                        f"managed resource {target_res!r}"
                    )
                    root = self.state.root()
                    self.ledger.append(
                        tx_id=tx_id or "-",
                        kind="rejected",
                        agent_id=proof.agent_id,
                        action=proof.action,
                        proof_digest=proof.digest(),
                        state_before=root,
                        state_after=root,
                        counterfactual={"executed": False},
                        detail={"stage": "lease_check", "violations": [reason]},
                    )
                    raise ExecutionRejected([reason])

            # Cumulative & sliding-window SQLite WAL budget gate (principal + capability lineage)
            cap = self.verifier.capability(proof.capability_id)
            root_cap_id = self.verifier.root_capability_id(cap.token_id)
            spend_amount = (
                _dec(proof.args["amount"])
                if proof.action in self.policy.amount_actions and proof.args.get("amount") is not None
                else Decimal("0")
            )
            budget_bad = self.budgets.check(proof.agent_id, root_cap_id, proof.action, spend_amount)
            if budget_bad:
                root = self.state.root()
                self.ledger.append(
                    tx_id=tx_id or "-",
                    kind="rejected",
                    agent_id=proof.agent_id,
                    action=proof.action,
                    proof_digest=proof.digest(),
                    state_before=root,
                    state_after=root,
                    counterfactual={"executed": False},
                    detail={
                        "stage": "budget_check",
                        "violations": budget_bad,
                        "root_capability_id": root_cap_id,
                    },
                )
                raise ExecutionRejected(budget_bad)

            # Durable irreversible-action stock cap (never resets on sliding-window rollover)
            if spec.effect_class == EffectClass.IRREVERSIBLE:
                stock_bad = self.budgets.check_irreversible_stock(spend_amount)
                if stock_bad:
                    root = self.state.root()
                    self.ledger.append(
                        tx_id=tx_id or "-",
                        kind="rejected",
                        agent_id=proof.agent_id,
                        action=proof.action,
                        proof_digest=proof.digest(),
                        state_before=root,
                        state_after=root,
                        counterfactual={"executed": False},
                        detail={
                            "stage": "irreversible_stock_check",
                            "violations": stock_bad,
                        },
                    )
                    raise ExecutionRejected(stock_bad)

            # I-2: IRREVERSIBLE actions require dual-principal approval bound to exact args & state root.
            if spec.effect_class == EffectClass.IRREVERSIBLE:
                apr_bad = self.verifier.verify_and_consume_approval(approval, proof)
                if apr_bad:
                    root = self.state.root()
                    self.ledger.append(
                        tx_id=tx_id or "-",
                        kind="rejected",
                        agent_id=proof.agent_id,
                        action=proof.action,
                        proof_digest=proof.digest(),
                        state_before=root,
                        state_after=root,
                        counterfactual={"executed": False},
                        detail={"stage": "irreversible_gate", "violations": apr_bad},
                    )
                    raise ExecutionRejected(apr_bad)

            auto = tx_id is None
            if auto:
                tx_id = self.begin()
            elif tx_id not in self._txs:
                self.begin(tx_id)
            rec = self._txs[tx_id]
            if rec.status != "open":
                raise ExecutionRejected([f"transaction {tx_id} is {rec.status}"])

            before_root = self.state.root()
            before_snap = self.state.snapshot()
            backup = copy.deepcopy(before_snap)
            try:
                ctx = spec.handler(self.state, proof.args)
            except Exception:
                self.state.restore(backup)
                raise

            self.state.version += 1
            self.verifier.consume(proof)
            self.budgets.record(proof.agent_id, root_cap_id, proof.action, spend_amount, tx_id)
            if spec.effect_class == EffectClass.IRREVERSIBLE and self.budgets.has_stock_state():
                self.budgets.record_irreversible(
                    proof.agent_id, root_cap_id, proof.action, spend_amount, tx_id
                )
            self._saga_steps.append(
                _SagaStep(
                    tx_id=tx_id,
                    action=proof.action,
                    args=dict(proof.args),
                    effect_class=spec.effect_class,
                    compensation_ctx=ctx,
                )
            )
            if spec.effect_class == EffectClass.IRREVERSIBLE:
                rec.has_irreversible = True

            cap = self.verifier.capability(proof.capability_id)
            entry = self.ledger.append(
                tx_id=tx_id,
                kind="transition",
                agent_id=proof.agent_id,
                action=proof.action,
                proof_digest=proof.digest(),
                state_before=before_root,
                state_after=self.state.root(),
                counterfactual=self.state.diff(before_snap),
                detail={
                    "obligations": list(proof.obligations),
                    "effect_class": spec.effect_class.value,
                    "capability_id": cap.token_id,
                    "capability_parent": cap.parent_token_id,
                    "approver_id": approval.approver_id if approval is not None else None,
                },
            )
            if auto:
                self.commit(tx_id)
            return entry

    def delegate(
        self,
        parent: CapabilityToken,
        *,
        new_holder: str,
        actions: Iterable[str] | None = None,
        resources: Iterable[str] | None = None,
        recipients: Iterable[str] | None = None,
        max_amount: Decimal | int | float | str | None = None,
        single_use: bool = True,
        expires_at: int | None = None,
    ) -> CapabilityToken:
        with self._lock:
            child = self.verifier.delegate_capability(
                parent,
                new_holder=new_holder,
                actions=actions,
                resources=resources,
                recipients=recipients,
                max_amount=max_amount,
                single_use=single_use,
                expires_at=expires_at,
            )
            root = self.state.root()
            self.ledger.append(
                tx_id=child.token_id,
                kind="delegation",
                agent_id=parent.holder,
                action="delegate_capability",
                proof_digest=None,
                state_before=root,
                state_after=root,
                counterfactual={"parent": parent.token_id, "child": child.token_id, "new_holder": new_holder},
                detail={
                    "actions": sorted(child.actions),
                    "max_amount": None if child.max_amount is None else format(child.max_amount, "f"),
                },
            )
            return child
