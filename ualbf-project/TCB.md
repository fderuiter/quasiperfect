# Trusted Computing Base (TCB) & Verification Boundaries

This document defines the Trusted Computing Base (TCB) for the Unified Algebraic-Lattice Bipartition Framework (UALBF). To maintain transparency and strict mathematical certitude, we explicitly disclose the boundaries of our formally verified claims. The components listed below act as unverified external blocks, FFI boundaries, or trusted mathematical assumptions rather than mechanically checked proofs.

## 0. Standalone Formally Verified Lean 4 Proof-Tree Certificate Checker
For certified lower bounds backed by a proof-tree certificate (`UALBF/Certificate/`), the **Rust search engine and the Lean-to-Rust FFI boundary are removed from the Trusted Computing Base (TCB)**.

- **Architecture:** The Rust search engine acts solely as an untrusted proof-tree generator, supporting two verification tiers:
  1. **Pure-Kernel Sharded Lean 4 Certificates (`ualbf_engine --emit-lean-cert <bound> <out_dir>`):** Emits self-contained, Mathlib-free Lean 4 shard modules (`Shard00.lean`, `Shard01.lean`, ...) importing only `UALBF/Certificate/Core.lean` plus a top-level assembly module (`UALBF/Certificate/Bound10_10.lean`). Each shard proves `checkShardTree shardTree shardCtx B = true := by decide` directly inside the Lean 4 kernel, and the assembly module composes the opaque shard theorems with `UALBF.Certificate.Soundness.checkShardedCert_sound` to derive `∀ N < B, ¬ IsQuasiperfect N` (`no_qpn_lt_10_10`).
  2. **External JSON Proof-Tree Certificates (`--emit-proof-tree` and `--emit-proof-tree-bundle`):** Emits a deterministic JSON proof tree (monolithic or SHA-256-indexed sharded bundle) composed exclusively of exhaustive branch splits and sound leaf refutations backed by proven Lean theorems (`ruleA_safe`, `rust_sieve_soundness`, `rust_sieve_soundness_mod_3`, `rust_sieve_soundness_mod_5`, `reachability_soundness`, `prasad_sunitha_component_bound_qpn`, `prefix_sigma_coprime`, and `no_solution_no_qpn`), checked by the compiled Lean 4 validator binary or `verify_cert.py`.
- **Soundness Guarantee:** The pure-Init boolean checker `checkCert` / `checkShardedCert` (in `UALBF/Certificate/Core.lean`, re-exported via `UALBF/Certificate/Checker.lean`) is formally proved sound by `UALBF.Certificate.Soundness.checkCert_sound` and `UALBF.Certificate.Soundness.checkShardedCert_sound`:
  `checkCert tree B = true → ∀ N ≤ B, ¬ IsQuasiperfect N` (and analogously for sharded bundles), depending only on standard Lean axioms (propext, Classical.choice, Quot.sound) with zero `sorry`, zero `native_decide`, and zero custom axioms. Monolithic `checkCert` unconditionally rejects shard references, and unsound or unproven prune rules (such as CDG forced-cascade or Rule B pruning) are unconditionally rejected.
- **Residual TCB Comparison:**
  - **Pure-Kernel Sharded Lean Certificates (`UALBF/Certificate/Bound10_10.lean`, etc.):**
    1. The **Lean 4 kernel alone** (`decide` reduction of pure Init `Nat`/`Bool` functions in `UALBF/Certificate/Core.lean`, composed with `checkShardedCert_sound`). Neither the Lean 4 compiler, nor the C runtime, nor any JSON decoder, nor SHA-256, nor the Rust search engine, nor FFI is in the TCB.
  - **External JSON Proof-Tree Certificates (Monolithic & Sharded Bundles):**
    1. The **Lean 4 kernel** (for soundness of `checkCert` / `checkShardedCert`), plus the **Lean 4 compiler and C runtime** when executed as the compiled validator binary (invoked directly or via `verify_cert.py`).
    2. The JSON decoders and pure-Lean FIPS 180-4 SHA-256 implementation in `Validator.lean` mapping the serialized manifest, root skeleton, and shard files into `BundleManifest`, `CertTree`, and `ShardFile` while enforcing exact digest equality.
    3. When using the parallel resumable CLI orchestrator in `verify_cert.py`, the Python worker dispatcher and checkpoint integrity check (which always re-invokes Lean 4 on the root skeleton and re-hashes on-disk shard files against the manifest SHA-256 before skipping checkpointed shards). Independent auditors can bypass Python entirely by invoking the compiled Lean 4 validator binary directly.
  - Neither the Rust search engine (including its 512-bit sharded producer), nor the Lean-to-Rust FFI callbacks, nor Ed25519 signing/telemetry plumbing are required to trust a bound accepted by `checkCert` or `checkShardedCert`.
  - Certified lower-bound milestones are tracked in `bounds_manifest.json` under **verified_bounds.highest_verified_log10** and **verified_bounds.milestones**; pending milestones remain unverified until an independently checked sharded proof-tree bundle is recorded.

## 1. Lean-to-Rust FFI Boundary & Rust Engine TCB Hashing (Legacy Telemetry & Live-Search Certificates)
The Foreign Function Interface (FFI) bridging the Lean 4 formalization and the Rust execution engine is unverified and applies only to legacy live-search telemetry certificates (not standalone proof-tree certificates verified by `checkCert`).
- **Current State:** The Rust execution engine relies on C-compatible data serialization and exported semantics via Lean's `@[export]` pragmas.
- **Verification Status:** While the individual Lean 4 proofs are mechanically checked and the Rust execution logic is highly robust, the bridging logic across the boundary itself forms a critical part of the TCB and is not formally proven.
- **Automated Full Rust & Proc-Macro TCB Hash (verified_logic_hash):**
  Every signed exhaustion certificate and distributed worker handshake (`verify_parity` in `rust-engine/src/distributed/protocol.rs`) cryptographically binds the entire executable Rust engine and procedural macro Trusted Computing Base via a single directory-driven walker in `verification-lib/src/lib.rs` (invoked at compile time by `rust-engine/build.rs` with `cargo:rerun-if-changed` directives for every discovered file and directory, and at runtime by `verification_cli hash-tcb` and `hash_tcb` in `cert_util.py`):
  - **Included Directories (recursive Rust source discovery):**
    - `rust-engine/src/`
    - `rust-engine/ualbf-macros/src/`
  - **Included Build & Manifest Files:**
    - `rust-engine/build.rs`
    - `rust-engine/Cargo.toml`
    - `proof_manifest.json` (with verified_logic_hash and verified_extension_hash normalized to 64 zero hex digits via `normalize_proof_manifest`)
    - `bounds_manifest.json`
  - **Explicit Test-Only Exclusion List (`CORE_TCB_EXCLUDED_FILES`):**
    Only explicitly documented `#[cfg(test)]` modules that are never compiled into release engine binaries are excluded:
    - `rust-engine/src/biguint_verify_tests.rs`
    - `rust-engine/src/dfs_tree/tests.rs`
    - `rust-engine/src/distributed/tests.rs`
    - `rust-engine/src/lean_ffi_tests.rs`
    - `rust-engine/src/main_tests.rs`
    - `rust-engine/src/math/tests.rs`
    - `rust-engine/src/policy/tests.rs`
    - `rust-engine/src/pruning_dispatch_tests.rs`
    - `rust-engine/src/raycast/tests.rs`
    - `rust-engine/src/sidecar_resolver_tests.rs`
    - `rust-engine/src/sieve_tests.rs`
  - **Canonical Ordering & Length-Prefixed Framing:**
    All collected paths are normalized to POSIX `/` separators relative to the project root and sorted lexicographically by UTF-8 bytes so Linux and macOS produce identical digests. Each entry is hashed into SHA-256 using unambiguous 8-byte big-endian length-prefixed framing:
    `u64_be(len(path)) || path_utf8 || u64_be(len(content)) || content_bytes`.
  - **Certificate Verification Rules (`verify_cert.py`):**
    `auditor.py` records the sorted TCB file list and per-file SHA-256 checksums (tcb_files) alongside verified_logic_hash in `proof_manifest.json`, and `make verify-sync` fails CI if any source file is added or modified without manifest synchronization. During certificate verification, `verify_cert.py` validates verified_logic_hash (via the pre-built native `verification_lib` module without requiring a Rust toolchain), tcb_files checksums, and cross_language_bindings file checksums whenever local source files exist. Historical certificates signed prior to source updates can be inspected explicitly using `--allow-logic-mismatch` (or `UALBF_ALLOW_LOGIC_MISMATCH=1`). External third-party crates in `Cargo.lock` are out of scope for verified_logic_hash because Nix and Cargo lockfiles independently pin dependency integrity.

## 2. Bloom Filter Hashing Primitives
The Bloom filter's wrapping double-hashing logic is formally verified in Lean 4 to have zero false negatives. However, the underlying cryptographic (SHA-256) and multiplicative (FNV-1a) hash primitives that generate the initial hash seeds are excluded from formal verification.
- **Current State:** The Lean 4 formalization guarantees that the index generation step maps inputs securely to the bitset, but relies on Rust-side unverified implementations of SHA-256 and FNV-1a.
- **Verification Status:** The hash primitives themselves form part of the TCB and remain unverified.

## 3. Miller-Rabin Verification Boundaries
The verification pipeline does not treat the 20-base Miller-Rabin sufficiency test as an active, trusted mathematical axiom. To preserve performance guarantees while maintaining complete mathematical certitude and transparency, the system configuration manifest and verification layer reject the assumption that any 20-base probabilistic check is axiomatically sufficient for primality. This is formally represented by the spec function `lean_miller_rabin_20_base_sufficiency` and the system bounds manifest `bounds_manifest.json`, where the `is_axiomatic` status is set to `false`.

Instead of probabilistic sufficiency assumptions, the framework employs a hybrid tiered primality pipeline in the `verified_is_prime` function:

- **Inputs Below 2^64 (Smaller Candidate Primes):**
  All candidate pruning decisions for numbers under 2^64 emit explicit, machine-checkable compositeness witness certificates (verifiable divisor factors or Miller-Rabin witness bases). The proof validation pipeline ingests and mathematically verifies each compositeness witness certificate, refuting primality without relying on an unverified 12-base screening assumption in the Trusted Computing Base.
  
- **Inputs Equal to or Exceeding 2^64 (Larger Candidate Primes):**
  Inputs at or above this boundary cannot be verified solely using probabilistic Miller-Rabin checks. Instead, they are subjected to a rigorous certificate-backed verification pathway. The 20-base Miller-Rabin check is used strictly as a fast, non-binding pre-filter to reject composite candidates. Any candidate that passes this pre-filter must be validated using a mathematically rigorous, verified Pocklington certificate via `generate_and_verify_pocklington` for absolute certitude. This certificate-backed pathway is the mandatory mechanism for all inputs equal to or exceeding 2^64.

## 4. CRT Tensor Sieve and Witness Verification Gateway
Legacy hardware OpenCL/Metal GPU kernels and the unverified Rust GPU sieve module have been completely removed from the repository.
- **Current State:** All calculations run on the CPU engine without an unverified GPU sieve path.
- **Verification Status:** Legacy certificate compatibility retains GPU witness serialization and standalone verification in `verify_cert.py`, while host-side CRT checks validate against `ualbf_check_crt_1155_sound` / `check_crt_1155` from `UALBF/Engine/Mod1155Bridge.lean`.

## 4b. LLL Lattice Prune
The exact rational interval log-abundancy lattice prune lives in `rust-engine/src/lattice.rs`. It is outside the formally verified TCB.
- **Current State:** The prune is compiled with the `lattice` Cargo feature. It constructs all LLL lattice basis vectors $w_i$ and target bound $t$ using exact rational floor/ceiling interval operations over `rug::Rational`, derived directly from integer accumulators without floating-point conversions (`Float::to_f64()`, `f64.ln()`).
- **Verification Status:** Nothing about the prune is proven in Lean. When enabled, each branch elimination decision is computed via exact rational interval arithmetic to guarantee zero false negatives. Emitted LLL witness certificates are deterministically validated by `verify_cert.py` using exact rational Schmidt lower bounds. For branches that survive it, the exact ray-casting search (`composite_tonelli_shanks`, `solve_crt`) remains the final check.

## 4a. Trusted Mathematical Axioms
No mathematical results are assumed as Lean axioms. The ALLOWED_AXIOMS whitelist in `cert_util.py` is empty, and the auditor and `rust-engine/build.rs` reject any theorem whose status is `axiom`. All three proved prime-factor lower bounds are mechanically verified in `UALBF/QPN/PrasadSunitha.lean` (and `UALBF/QPN/HagisCohen.lean` for the 3-divisible case) and lifted to component-list corollaries in `UALBF/Engine/SearchMonad.lean`:
- **Coprime to 15 (`N.gcd 15 = 1`, bound 15):** `UALBF.QPN.PrasadSunitha.qpn_coprime_15_omega_bound` / `UALBF.Engine.prasad_sunitha_component_bound_qpn`.
- **Coprime to 3 (`N.gcd 3 = 1`, bound 8):** `UALBF.QPN.PrasadSunitha.qpn_coprime_3_omega_bound` (via `UALBF.QPN.HagisCohen.qpn_coprime_3_omega_ge_8`, and compatibility wrapper `UALBF.QPN.PrasadSunitha.qpn_div_5_coprime_3_omega_bound`) / `UALBF.Engine.coprime_3_component_bound_qpn` (and `UALBF.Engine.prasad_sunitha_component_bound_div_5_coprime_3`).
- **Unconditional (including `3 | N`, bound 7):** `UALBF.QPN.PrasadSunitha.qpn_hagis1982_omega_bound` and `UALBF.QPN.PrasadSunitha.qpn_omega_bound` (via `UALBF.QPN.HagisCohen.qpn_div_3_omega_bound`) / `UALBF.Engine.baseline_component_bound_qpn` (and `UALBF.Engine.prasad_sunitha_component_bound_hagis1982`).

In `bounds_manifest.json`, `omega_bounds.hagis1982` records `proof_bound: 7`, `engine_justified_gap: 0`, and `is_axiomatic: false` with citation to Hagis & Cohen (1982), and `omega_bounds.div_5_coprime_3` records `proof_bound: 8`, `engine_justified_gap: 0`, and `is_axiomatic: false`. Under both `--proof-mode=pure` and `--proof-mode=axiomatic`, the engine enforces the Lean-proved 7-factor baseline on 3-divisible branches (and 8 / 15 on coprime branches), stamping every MinFactors prune with its exact "lean:" theorem name (`UALBF.Engine.baseline_component_bound_qpn`, `UALBF.Engine.coprime_3_component_bound_qpn`, or `UALBF.Engine.prasad_sunitha_component_bound_qpn`).

Some pruning rules still depend on assumptions that are not Lean theorems. Each trace event names the theorem behind its prune (prefixed "lean:") or says what is assumed (prefixed "conditional:", "partial:" or "unproven:"), and the ray-casting phase counts every abandoned prefix in the math_interruptions counter, which `verify_cert.py` rejects as incomplete coverage.

## 5. Build Environment Variables & Verification Configuration

All build tools, certificate verification scripts, and paper generation utilities strictly validate environment variables against `env_manifest.json` and `env_manifest.schema.json`.

See [ENV_REFERENCE.md](ENV_REFERENCE.md) for the complete generated reference table of active and deprecated environment variables.

---
By explicitly defining these boundaries, future research contributors can better identify current verification gaps and contribute meaningful proofs to the repository.
