"""Verbound Proof-Carrying Agent Kernel (PCAK) - hardened Python reference.

Author: Alexander Scott Lee (Verbound, pre-incorporation).
Layer 1 (Sealed Provenance & Constructive Typed Capability Proofs),
Layer 2 (Durable Causal Invariants I-1 .. I-4, Cumulative SQLite WAL Budgets),
Policy Lineage (Cryptographic Non-Relaxation Anchors),
Out-of-Process JSON-RPC Boundary (`verbound_kernel.boundary`),
and Stdio MCP Proxy (`verbound_kernel.mcp_proxy`).

Core v0.2 modules (capabilities, causal, boundary, mcp_proxy) use the Python 3
standard library only; the Ed25519 certificate and signed stock-replenishment
paths (certificates, stock_budget, cli) require the `cryptography` package
(see requirements.txt).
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
    BudgetLedger,
    BudgetPolicy,
    CausalLedger,
    CompressionReport,
    EffectClass,
    EquivalenceReport,
    ExecutionRejected,
    InvariantViolation,
    Lease,
    LeaseRegistry,
    LedgerEntry,
    PolicyAnchor,
    PolicyAnchorChain,
    PolicyRelaxationError,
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
from .mcp_proxy import (
    MCPProxyClient,
    MCPProxyServer,
    MCPUpstreamClient,
    MockMCPToolServer,
)

__version__ = "0.15.0"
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
    "BudgetLedger",
    "BudgetPolicy",
    "CausalLedger",
    "CompressionReport",
    "EffectClass",
    "EquivalenceReport",
    "ExecutionRejected",
    "InvariantViolation",
    "Lease",
    "LeaseRegistry",
    "LedgerEntry",
    "PolicyAnchor",
    "PolicyAnchorChain",
    "PolicyRelaxationError",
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
    "MCPProxyClient",
    "MCPProxyServer",
    "MCPUpstreamClient",
    "MockMCPToolServer",
]

from .certificates import (
    Ed25519ActionCertificate,
    Ed25519CertificateIssuer,
    verify_certificate_with_rust,
    verify_ed25519_certificate,
)
from .stock_budget import (
    HumanAuthoritySigner,
    IrreversibleStockPolicy,
    StockReplenishment,
    derive_stock_seal_key,
    seal_stock_policy,
    seal_usage_head,
    seal_usage_record,
    verify_stock_ledger,
    verify_stock_policy_record,
    verify_stock_replenishment,
    verify_stock_with_rust,
)

__all__ += [
    "Ed25519ActionCertificate",
    "Ed25519CertificateIssuer",
    "verify_certificate_with_rust",
    "verify_ed25519_certificate",
    "HumanAuthoritySigner",
    "IrreversibleStockPolicy",
    "StockReplenishment",
    "derive_stock_seal_key",
    "seal_stock_policy",
    "seal_usage_head",
    "seal_usage_record",
    "verify_stock_ledger",
    "verify_stock_policy_record",
    "verify_stock_replenishment",
    "verify_stock_with_rust",
]
