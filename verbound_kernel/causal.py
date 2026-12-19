"""Layer 2 - Substrate-Independent Causal Invariants (I-1 .. I-4),
Oracle Layer 3 Monotonic Refinement, and the Verbound Kernel.

I-1 Counterfactual Auditability      -> SQLite WAL + SHA-256 + HMAC-SHA256 CausalLedger
I-2 Reversible Boundary Permeability -> EffectClass (READ_ONLY / COMPENSATABLE / IRREVERSIBLE)
                                        + Compensating Saga Rollback + Dual-Principal Approval
I-3 Non-Monopolizable Option-Space   -> Authenticated LeaseRegistry wired into execute()
I-4 Compression Invariance           -> Exact symbolic unbounded policy equivalence solver
L3  Monotonic Constraint Refinement  -> Exact symbolic unbounded refinement solver (E(P') <= E(P))

Zero external dependencies: Python 3 standard library only.
"""
from __future__ import annotations

import copy
import hashlib
import hmac
import json
import secrets
import sqlite3
import threading
import weakref
from dataclasses import dataclass, field
from decimal import Decimal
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
    """Thread-safe, principal-authenticated lease registry for shared resources."""

    def __init__(
        self,
        ledger: CausalLedger,
        state_root_fn: Callable[[], str],
        principal_verifier: Callable[[Any], bool],
        *,
        max_share: float = 0.5,
        max_exclusive_ticks: int = 10,
    ) -> None:
        self.ledger = ledger
        self._state_root = state_root_fn
        self._verify_principal = principal_verifier
        self.max_share = max_share
        self.max_exclusive_ticks = max_exclusive_ticks
        self.capacity: dict[str, float] = {}
        self.leases: dict[str, Lease] = {}
        self.now = 0
        self._counter = 0
        self._lock = threading.RLock()

    def register_resource(self, resource: str, capacity: float) -> None:
        if capacity <= 0:
            raise ValueError("capacity must be positive")
        with self._lock:
            self.capacity[resource] = float(capacity)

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
            if self.total_held(resource) + amount > cap + 1e-12:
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
    """Result of symbolic Oracle Layer 3 check: E(refined) <= E(base)."""
    is_refinement: bool
    counterexample: dict[str, Any] | None
    reason: str
    base_digest: str
    refined_digest: str


@dataclass(frozen=True)
class EquivalenceReport:
    """Result of symbolic I-4 check: E(original) == E(compressed)."""
    equivalent: bool
    widening_counterexample: dict[str, Any] | None
    narrowing_counterexample: dict[str, Any] | None
    reason: str
    original_digest: str
    compressed_digest: str


@dataclass(frozen=True)
class CompressionReport:
    """Backwards-compatible wrapper exposing symbolic I-4 proof + optional domain mismatches."""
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
    """Symbolically prove E(refined_policy) <= E(base_policy) over the unbounded domain.

    Returns a concrete, self-verified counterexample witness whenever
    refined_policy admits any request point that base_policy rejects.
    """
    def fail(witness: dict[str, Any], reason: str) -> RefinementReport:
        assert refined_policy.admits_point(witness), f"internal solver error: witness not admitted by refined: {witness}"
        assert not base_policy.admits_point(witness), f"internal solver error: witness admitted by base: {witness}"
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
                w["amount"] = min(b_lo - Decimal("1"), r_hi)
            return fail(w, f"refined policy lowers amount_min for {a!r} ({r_lo} < {b_lo})")

        # Upper bound widened (r_hi > b_hi)
        if r_hi > b_hi:
            w = _build_valid_point_for_action(refined_policy, a)
            assert w is not None
            if r_hi != Decimal("Infinity"):
                w["amount"] = r_hi
            else:
                w["amount"] = max(b_hi + Decimal("1"), r_lo)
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
        reason="proved E(refined) <= E(base) across entire unbounded typed domain",
        base_digest=base_policy.digest(),
        refined_digest=refined_policy.digest(),
    )


def verify_policy_equivalence(original: Policy, compressed: Policy) -> EquivalenceReport:
    """Symbolically prove exact policy equivalence E(original) == E(compressed) (I-4)."""
    fwd = verify_monotonic_refinement(original, compressed)   # E(compressed) <= E(original)?
    bwd = verify_monotonic_refinement(compressed, original)   # E(original) <= E(compressed)?
    eq = fwd.is_refinement and bwd.is_refinement
    if eq:
        reason = "proved exact equivalence E(original) == E(compressed) over unbounded domain"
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
    ) -> None:
        self.state = state or WorldState()
        self.ledger = CausalLedger(db_path=db_path, signing_key=signing_key)
        super().__init__(self.state, self.ledger)
        self.policy = policy
        self.provenance = ProvenanceAuthority(secret=provenance_secret)
        self._tick = 0
        self.verifier = ProofVerifier(
            policy,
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
