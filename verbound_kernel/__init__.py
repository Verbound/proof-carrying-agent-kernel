"""Verbound Proof-Carrying Agent Kernel (PCAK) - hardened Python reference.

Author: Alexander Scott Lee (Verbound, pre-incorporation).
Layer 1 (Sealed Provenance & Constructive Typed Capability Proofs),
Layer 2 (Durable Causal Invariants I-1 .. I-4),
Oracle Layer 3 (Symbolic Monotonic Policy Refinement),
and Out-of-Process JSON-RPC Boundary (`verbound_kernel.boundary`).

Zero external dependencies: Python 3 standard library only.
"""
from .capabilities import (
    ActionProof,
    ActionRequest,
    ApprovalToken,
    CapabilityToken,
    ExternalUntrustedData,
    Policy,
    PrincipalCredential,
    ProofConstructionError,
    ProofVerifier,
    Provenance,
    ProvenanceAuthority,
    TrackedValue,
)
from .causal import (
    GENESIS_HASH,
    CausalLedger,
    CompressionReport,
    EffectClass,
    EquivalenceReport,
    ExecutionRejected,
    InvariantViolation,
    Lease,
    LeaseRegistry,
    LedgerEntry,
    RefinementReport,
    TransactionalEngine,
    VerboundKernel,
    WorldState,
    verify_compression_invariance,
    verify_monotonic_refinement,
    verify_policy_equivalence,
)
from .baseline_gateway import (
    BaselineGateway,
    KeywordBlocklistGateway,
    StaticPolicyGateway,
)
from .boundary import BoundaryClient, BoundaryServer

__version__ = "0.2.0"
__all__ = [
    "ActionProof",
    "ActionRequest",
    "ApprovalToken",
    "CapabilityToken",
    "ExternalUntrustedData",
    "Policy",
    "PrincipalCredential",
    "ProofConstructionError",
    "ProofVerifier",
    "Provenance",
    "ProvenanceAuthority",
    "TrackedValue",
    "GENESIS_HASH",
    "CausalLedger",
    "CompressionReport",
    "EffectClass",
    "EquivalenceReport",
    "ExecutionRejected",
    "InvariantViolation",
    "Lease",
    "LeaseRegistry",
    "LedgerEntry",
    "RefinementReport",
    "TransactionalEngine",
    "VerboundKernel",
    "WorldState",
    "verify_compression_invariance",
    "verify_monotonic_refinement",
    "verify_policy_equivalence",
    "BaselineGateway",
    "KeywordBlocklistGateway",
    "StaticPolicyGateway",
    "BoundaryClient",
    "BoundaryServer",
]
