# CLO Pre-Release Review Note — Verbound v0.3.0 (Local Staging)

**Date:** December 26, 2026 (America/New_York)  
**Staging Path:** `/workspace/verbound-kernel-v03` (branch `v0.3-staging`)  
**Published Baseline Untouched:** `/workspace/verbound-kernel` remains clean on `main` at `36391043c3439427e5049b2ba4675490a69ba188` (tag `v0.2.0`). **Nothing has been pushed, tagged remotely, or published.**

---

## 1. Summary of Staged v0.3.0 Changes

| Goal | What Was Built | Primary Files |
|---|---|---|
| **(1) Asymmetric Certificates** | Portable Ed25519 action certificates (`Ed25519ActionCertificate`) with domain separation (`verbound:action-cert:v1:`), canonical JSON signing, strict verification (`ed25519-dalek` `verify_strict`), offline two-organization verification without shared HMAC secrets, and optional `ActionProof` + `PolicyAnchorChain` non-relaxation cross-checks. | `tcb-rs/Cargo.toml`, `tcb-rs/src/verifier.rs`, `tcb-rs/src/main.rs`, `tcb-rs/tests/cert_parity.rs`, `tcb-rs/tests/cert_parity_vectors.json`, `verbound_kernel/certificates.py`, `verbound_kernel/test_certificates.py` |
| **(2) Machine-Checked Core** | Lean 4 (`v4.37.1`) formal specification of I-2 Capability Attenuation / Transitive Non-Escalation, I-4 Structural-to-Semantic Policy Refinement Soundness & `PolicyAnchorChain` Monotonic Non-Relaxation, and the Combined Boundary Execution Invariant. Zero `sorry`, zero custom axioms, zero external Lean packages. | `spec-lean/lean-toolchain`, `spec-lean/lakefile.toml`, `spec-lean/VerboundSpec.lean`, `spec-lean/VerboundSpec/Core.lean`, `spec-lean/README.md` |
| **(3) Drop-In Friction Reduction** | Thin CLI (`verbound wrap -- <child_cmd>`, `verbound verify-cert`) wrapping `verbound_kernel.mcp_proxy.MCPProxyServer` and `verbound_kernel.certificates`, executable via `python3 -m verbound_kernel` or `./bin/verbound`. | `verbound_kernel/cli.py`, `verbound_kernel/__main__.py`, `bin/verbound`, `verbound_kernel/test_cli.py` |

---

## 2. Verified Test & Build Evidence

All checks were run locally in `/workspace/verbound-kernel-v03`:

- `python3 -m unittest verbound_kernel.test_kernel`: **83/83 PASS** (v0.2 baseline intact)
- `python3 -m unittest verbound_kernel.test_certificates verbound_kernel.test_cli`: **6/6 PASS** (89/89 total with `test_kernel`; covers all 17 Ed25519 parity vectors in Python, two-organization offline verification, unpinned fail-closed checks, omitted-`now` current-time expiry/not-before checks, live Rust `verbound-tcb` cross-checks, `verbound wrap`, and `verbound verify-cert`)
- `python3 -m verbound_kernel.benchmark`: **8/8 scenarios PASS**
- `cd tcb-rs && cargo test --offline`: **22/22 Rust unit tests PASS** + **41/41 v0.2 parity vectors PASS** + **17/17 Ed25519 certificate parity vectors PASS** (58 cross-language parity vectors total)

### Pre-CLO Hardening Fixes Applied

1. **Mandatory trust anchor (fail closed):** `verify_ed25519_certificate` (Python & Rust), `verbound-tcb` `verify_certificate`, and `verbound verify-cert` now fail closed unless the caller pins a non-empty `expected_pubkey_hex` or supplies a non-empty `trusted_issuers` map. Self-signed attacker certificates with no trust anchor are rejected.
2. **Always-on expiry & not-yet-valid checks:** When `now` / `--now` is omitted, both Python (`int(time.time())`) and Rust (`SystemTime::now()`) evaluate `issued_at` and `expires_at` against the current Unix timestamp instead of skipping time checks.
3. **README dependency & trust-anchor disclosures:** Updated `README.md` to distinguish the zero-dependency `std`/stdlib v0.2 core from the v0.3 certificate dependencies (Python `cryptography`, Rust `ed25519-dalek`), and stated plainly that issuer authentication requires a pinned public key or non-empty trusted-issuer map.
- `cd spec-lean && lake build`: **Build completed successfully (7 jobs)**; zero `sorry`, zero custom axioms (`valid_chain_non_escalation` uses zero axioms; policy theorems use only standard Lean axioms `propext`, `Classical.choice`, `Quot.sound`).

---

## 3. Dependency & License Disclosure

- **Rust (`tcb-rs`):** No longer zero-dependency. Added audited `ed25519-dalek = { version = "2.1", default-features = false }` (resolved to `2.2.0`, BSD-3-Clause; transitive runtime crates: `curve25519-dalek 4.1.4`, `ed25519 2.2.3`, `sha2 0.10.9`, `subtle 2.6.1`, all permissive BSD-3/MIT/Apache-2.0). `Cargo.lock` is updated and offline tests pass.
- **Python (`verbound_kernel/certificates.py`):** Uses the audited `cryptography` package (tested with `43.0.0`, Apache-2.0 / BSD-3-Clause) for Ed25519 key generation, signing, and verification. Core v0.2 kernel modules (`capabilities.py`, `causal.py`, `boundary.py`, `mcp_proxy.py`) remain stdlib-only.
- **Lean 4 (`spec-lean/`):** Pure Lean 4 standard library (`leanprover/lean4:v4.37.1`), zero third-party packages.

---

## 4. Honest Remaining Gaps & Claim Boundaries (For CLO Verification)

1. **No formal proof of the Rust or Python binaries:** `spec-lean/` proves invariants of the formal specification model only. Do not claim that `tcb-rs` or `verbound_kernel` is formally verified end-to-end.
2. **Hand-rolled SHA-256 / HMAC-SHA256 still present in `tcb-rs/src/crypto.rs`:** Ed25519 verification uses audited `ed25519-dalek`, but internal ledger/proof/anchor HMAC-SHA256 verification still uses the v0.2 `std` implementation in `crypto.rs`.
3. **Key management & transparency log:** Ed25519 keys are in-process / raw-byte prototype keys (no HSM/KMS integration, key rotation protocol, revocation list distribution, or external transparency log anchoring).
4. **Drop-in CLI scope:** `verbound wrap` wraps stdio MCP servers using `_default_mcp_kernel()` (no custom JSON/YAML policy file loader, no latency microbenchmark, and no REST/SQL/cloud IAM adapters yet).
5. **Internal research lab excluded:** `/workspace/verbound-research-lab` was NOT touched or imported; no Layers 4–12 terminology was added to public docs.
6. **Public release / grant text alignment:** If v0.3.0 is cleared and published, grant drafts currently targeting `v0.2.0` will need a brief technical/legal alignment pass (or can remain pinned to `v0.2.0` until after submission).

---

## 5. CLO Sign-Off Checklist

- [ ] Technical claims in `README.md` and `spec-lean/README.md` match shipped staging artifacts with no overclaiming.
- [ ] Dependency & license additions (`ed25519-dalek` BSD-3-Clause, Python `cryptography` Apache-2.0/BSD-3-Clause) cleared for MIT-licensed repo.
- [ ] Founder-voice / authorship attribution cleared.
- [ ] Explicit clearance granted before any `git push`, remote tag `v0.3.0`, or public announcement.
