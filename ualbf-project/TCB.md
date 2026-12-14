# Trusted Computing Base (TCB) & Verification Boundaries

This document defines the Trusted Computing Base (TCB) for the Unified Algebraic-Lattice Bipartition Framework (UALBF). To maintain transparency and strict mathematical certitude, we explicitly disclose the boundaries of our formally verified claims. The components listed below act as unverified external blocks, FFI boundaries, or trusted mathematical assumptions rather than mechanically checked proofs.

## 0. Standalone Formally Verified Lean 4 Proof-Tree Certificate Checker
For certified lower bounds backed by a proof-tree certificate (`Quasiperfect/Kernel/`), the **Rust search engine and the Lean-to-Rust FFI boundary are removed from the Trusted Computing Base (TCB)**.

- **Architecture:** The Rust search engine acts solely as an untrusted proof-tree generator (`ualbf_engine --emit-proof-tree <bound> <output.json>`). It emits a deterministic JSON proof tree composed exclusively of exhaustive branch splits (prime-power exact valuation splits and coprime prefix-suffix bipartition splits) and sound leaf refutations backed by proven Lean theorems (`ruleA_safe`, `rust_sieve_soundness`, `rust_sieve_soundness_mod_3`, `rust_sieve_soundness_mod_5`, `reachability_soundness`, `prasad_sunitha_component_bound_qpn`, and `no_solution_no_qpn`).
- **Soundness Guarantee:** The pure-Init total boolean checker `checkCert` (in `Quasiperfect/Kernel/Core.lean`, re-exported by `Quasiperfect/Kernel/Checker.lean`) is formally proved sound by `UALBF.Certificate.Soundness.checkCert_sound`:
  `checkCert tree B = true → ∀ N ≤ B, ¬ IsQuasiperfect N`, with zero custom axioms, zero `Lean.ofReduceBool`, and zero `sorry`s. Compositional soundness for sharded proof-tree bundles is formally proved by `UALBF.Certificate.Soundness.checkShardedCert_sound`: if `checkSkeletonNode` accepts the root skeleton and `checkShardTree` accepts every referenced shard at its exact `BranchCtx`, then no quasiperfect number exists for any `N ≤ B`. Monolithic `checkCert` unconditionally rejects shard references, and unsound or unproven prune rules (such as CDG forced-cascade or Rule B pruning) are unconditionally rejected.
- **Residual TCB — Pure-Kernel Sharded Lean Certificates (`--emit-lean-cert` & `--emit-omega-cert`, e.g. `QuasiperfectCerts/Bound10Cert.lean`):**
  - **Only the Lean 4 kernel** (plus Lean's three standard logical axioms: propext, Classical.choice, Quot.sound).
  - Zero-Mathlib shard modules (`QuasiperfectCerts/Bound10CertShard0.lean`..`QuasiperfectCerts/Bound10CertShard2.lean`, importing only `Quasiperfect/Kernel/Core.lean`) and the skeleton in `QuasiperfectCerts/Bound10Cert.lean` are verified directly by kernel `decide` (no `native_decide`, no `Lean.ofReduceBool`, no compiled C runtime, no JSON decoder, no Python orchestrator, no Rust search engine, and no FFI bridge).
  - `UALBF.Certificate.Bound10Cert.no_qpn_lt_10_10` (`∀ N < 10^10, ¬ IsQuasiperfect N`) is the first pure-kernel machine-checked lower bound in the repository, and CI enforces `#print axioms` on both `checkCert_sound` and `no_qpn_lt_10_10`.
  - Similarly, `--emit-omega-cert <OMEGA_MAX> <OUT_DIR>` (supporting **OMEGA_MAX** in 1..=15 for `3 | N` or `gcd(N, 3) = 1` with `--coprime-3`) emits zero-Mathlib sharded Lean 4 modules checked by the Lean 4 kernel against `Quasiperfect/Kernel/HagisCohenCore.lean` and `Quasiperfect/Kernel/HagisCohenVerifier.lean` (plus an accompanying SHA-256-indexed JSON bundle).
- **Residual TCB — External JSON Proof-Tree Certificates (`--emit-proof-tree` & `--emit-proof-tree-bundle`):**
  1. The **Lean 4 kernel** (for the soundness theorem `checkCert_sound` / `checkShardedCert_sound`), plus the **Lean 4 compiler and C runtime** when executed as the compiled validator binary (invoked directly or via `verify_cert.py`).
  2. The residual TCB modules of the ValidatorLib library (`Validator/Sha256.lean`, `Validator/ManifestTheorems.lean`, `Validator/JsonDecode.lean`, `Validator/WitnessDecode.lean`, and `Validator/StreamVerify.lean`), which implement pure-Init FIPS 180-4 SHA-256, formal manifest soundness lemmas, JSON decoders, and the streaming shard verifier mapping external files into `BundleManifest`, `CertTree`, and `ShardFile` while enforcing exact digest equality. CLI routing (`Validator.lean`), bundle/witness orchestration (`Validator/BundleVerify.lean`, `Validator/WitnessVerify.lean`), manifest/axiom auditing (`Validator/ManifestAudit.lean`), and legacy FFI (`Validator/LegacyCert.lean`) are isolated in separate modules outside the pure-Init core.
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
    - `rust-engine/build/`
    - `rust-engine/src/`
    - `rust-engine/ualbf-macros/src/`
  - **Included Build & Manifest Files:**
    - `rust-engine/build.rs`
    - `rust-engine/Cargo.toml`
    - `verification-lib/src/manifest.rs`
    - `proof_manifest.json` (hashed raw byte-for-byte; contains only Lean 4 proofs, bounds_manifest_hash, ghost_pruning_bindings, and structural cross-language bindings without embedded Rust TCB digests)
    - `bounds_manifest.json`
  - **Explicit Test-Only Exclusion List (`CORE_TCB_EXCLUDED_FILES`):**
    Only explicitly documented `#[cfg(test)]` modules that are never compiled into release engine binaries are excluded:
    - `rust-engine/src/biguint_verify_tests.rs`
    - `rust-engine/src/dfs_tree/tests/active_mask_dfs.rs`
    - `rust-engine/src/dfs_tree/tests/bounds_ffi.rs`
    - `rust-engine/src/dfs_tree/tests/candidate_and_raycast.rs`
    - `rust-engine/src/dfs_tree/tests/context_stack.rs`
    - `rust-engine/src/dfs_tree/tests/evaluation_e2e.rs`
    - `rust-engine/src/dfs_tree/tests/mod.rs`
    - `rust-engine/src/dfs_tree/tests/offset_suffix_bounds.rs`
    - `rust-engine/src/dfs_tree/tests/proof_tree.rs`
    - `rust-engine/src/dfs_tree/tests/pruning_and_reachability.rs`
    - `rust-engine/src/dfs_tree/tests/pruning_rules_euler.rs`
    - `rust-engine/src/dfs_tree/tests/touchard_and_bounds.rs`
    - `rust-engine/src/dfs_tree/tests/trace_gating.rs`
    - `rust-engine/src/distributed/tests/artifact_promotion.rs`
    - `rust-engine/src/distributed/tests/checkpoint.rs`
    - `rust-engine/src/distributed/tests/checkpoint_coalescing.rs`
    - `rust-engine/src/distributed/tests/controller_dispatch.rs`
    - `rust-engine/src/distributed/tests/drain_shutdown.rs`
    - `rust-engine/src/distributed/tests/framing.rs`
    - `rust-engine/src/distributed/tests/handshake_and_trace.rs`
    - `rust-engine/src/distributed/tests/mod.rs`
    - `rust-engine/src/distributed/tests/multi_slot_and_wait.rs`
    - `rust-engine/src/distributed/tests/sidecar.rs`
    - `rust-engine/src/distributed/tests/status_http.rs`
    - `rust-engine/src/distributed/tests/work_units.rs`
    - `rust-engine/src/distributed/tests/worker_reconnect.rs`
    - `rust-engine/src/distributed/tests/worker_shutdown.rs`
    - `rust-engine/src/distributed/tests/worker_streaming.rs`
    - `rust-engine/src/lean_ffi_tests.rs`
    - `rust-engine/src/main_tests.rs`
    - `rust-engine/src/math/tests/crt_and_tonelli.rs`
    - `rust-engine/src/math/tests/mod.rs`
    - `rust-engine/src/math/tests/modular_arithmetic.rs`
    - `rust-engine/src/math/tests/primality_and_factorization.rs`
    - `rust-engine/src/math/tests/proptests.rs`
    - `rust-engine/src/orchestration/tests.rs`
    - `rust-engine/src/policy/tests/bounds_and_modes.rs`
    - `rust-engine/src/policy/tests/cli_and_env.rs`
    - `rust-engine/src/policy/tests/json_config.rs`
    - `rust-engine/src/policy/tests/mod.rs`
    - `rust-engine/src/policy/tests/validation_rules.rs`
    - `rust-engine/src/pruning_dispatch_tests.rs`
    - `rust-engine/src/raycast/tests/candidate_verification.rs`
    - `rust-engine/src/raycast/tests/math_and_witness.rs`
    - `rust-engine/src/raycast/tests/mod.rs`
    - `rust-engine/src/raycast/tests/prime_stride_sieve.rs`
    - `rust-engine/src/raycast/tests/sieve_and_raycast.rs`
    - `rust-engine/src/sidecar_resolver_tests.rs`
    - `rust-engine/src/sieve_tests.rs`
    - `rust-engine/src/standalone_tests/checkpoint_resume.rs`
    - `rust-engine/src/standalone_tests/durability_and_errors.rs`
    - `rust-engine/src/standalone_tests/mod.rs`
    - `rust-engine/src/standalone_tests/sidecar_and_retries.rs`
    - `rust-engine/src/trace_tests.rs`
  - **Canonical Ordering & Length-Prefixed Framing:**
    All collected paths are normalized to POSIX `/` separators relative to the project root and sorted lexicographically by UTF-8 bytes so Linux and macOS produce identical digests. Each entry is hashed into SHA-256 using unambiguous 8-byte big-endian length-prefixed framing:
    `u64_be(len(path)) || path_utf8 || u64_be(len(content)) || content_bytes`.
  - **Certificate Verification Rules (`verify_cert.py`):**
    Tracked `proof_manifest.json` records Lean 4 theorems, proof_files, bounds_manifest_hash, ghost_pruning_bindings, and structural cross_language_bindings (with Lean-only file checksums), keeping it decoupled from Rust source edits. Per-file Rust TCB digests (tcb_files) and verified_logic_hash are computed dynamically at compile time (`rust-engine/build.rs`), on demand into gitignored build-time tcb_manifest.json (`make refresh-tcb-hashes`), at signing time, and during static site builds. During certificate verification, `verify_cert.py` recomputes live verified_logic_hash (via the pre-built native `verification_lib` module without requiring a Rust toolchain), verifies Lean cross_language_bindings file checksums, and checks any certificate-attached (or legacy manifest) tcb_files digests against on-disk sources. Historical certificates signed prior to source updates can be inspected explicitly using `--allow-logic-mismatch` (or `UALBF_ALLOW_LOGIC_MISMATCH=1`). External third-party crates in `Cargo.lock` are out of scope for verified_logic_hash because Nix and Cargo lockfiles independently pin dependency integrity.

## 2. Bloom Filter Hashing Primitives
The Bloom filter's wrapping double-hashing logic is formally verified in Lean 4 to have zero false negatives. However, the underlying cryptographic (SHA-256) and multiplicative (FNV-1a) hash primitives that generate the initial hash seeds are excluded from formal verification.
- **Current State:** The Lean 4 formalization guarantees that the index generation step maps inputs securely to the bitset, but relies on Rust-side unverified implementations of SHA-256 and FNV-1a.
- **Verification Status:** The hash primitives themselves form part of the TCB and remain unverified.

## 3. Formally Verified Primality, Compositeness, and Sidecar Resolution Witness Checking
The verification pipeline does not treat any probabilistic Miller-Rabin sufficiency test as an active, trusted mathematical axiom (is_axiomatic: false in `bounds_manifest.json`), and **removes both the Rust search engine and the Python verifier from the mathematical Trusted Computing Base (TCB)** for all high-bit (>= 2^64) primality, compositeness, and sidecar resolution claims.

- **Pure-Init Witness Checkers & Soundness Theorems (`Quasiperfect/Kernel/WitnessCore.lean`, `Quasiperfect/Kernel/WitnessSoundness.lean`):**
  - `checkPrimalityCert` verifies recursive Pocklington (1914) and Brillhart–Lehmer–Selfridge (BLS 1975, F^3 > n - 1) primality certificates down to small-prime base cases, proved sound by `checkPrimalityCert_sound` (`checkPrimalityCert c = true → Nat.Prime (PrimalityCert.target c)`).
  - `checkCompositenessWitness` verifies arbitrary-precision divisor and Miller-Rabin compositeness witnesses (supporting both legacy < 2^64 JSON integers and arbitrary-precision decimal strings for >= 2^64), proved sound by `checkCompositenessWitness_sound` (`checkCompositenessWitness w = true → ¬ Nat.Prime w.candidate ∧ w.candidate > 1`).
  - `checkSidecarResolution` and `checkSidecarResolutionBundle` (parameterized over an externally supplied `targetBound : Nat`) verify every discharged sidecar unresolved_candidate record (exact prime factorization of z, recursive primality certificates for every prime factor, exact σ(z^2) computation, and computed_s_r ≠ required_s_r) and every overflow record (`threshold_bound ≥ targetBound` and `p^pow ≥ 2^511 ∨ σ(p^pow) ≥ 2^511 ∨ targetBound < p^pow`), proved sound by `checkSidecarResolution_sound` and `checkSidecarResolutionBundle_sound`.
  - All soundness theorems depend exclusively on Lean's three standard logical axioms (propext, Classical.choice, Quot.sound) with zero sorry, zero custom axioms, and zero native_decide.
- **Untrusted Witness Production in Rust (`rust-engine/`):**
  - `generate_pocklington_certificate` and `biguint_pocklington_prove_prime_cert` emit explicit recursive Pocklington/BLS `PrimalityCertificate`s (without any 64-bit Miller-Rabin skip). Third-party prime_factorization outputs are treated strictly as untrusted hints verified by exact product check and Pocklington/BLS certificate generation for every factor.
  - `verified_is_prime` and `find_compositeness_witness` emit arbitrary-precision decimal-string `CompositenessWitness` records for composite candidates at all bit widths, including n >= 2^64.
  - `run_sidecar_post_pass` processes both unresolved_candidate and overflow sidecar records, emits the companion .resolution.json witness bundle when no candidate match is found, and binds both sidecar_hash (raw sidecar log) and sidecar_resolution_hash (resolution witness bundle) into the canonical signed Ed25519 certificate payload (`verification-lib/src/certificate.rs`, which rejects non-empty sidecar digests lacking sidecar_resolution_hash). Whenever sidecar resolution discovers `matches_found > 0`, `resolve_merged_sidecar_and_hash` and `orchestration/mod.rs` block `emit_formal_certificate` and exit non-zero.
  - `run_offline_verification` fails closed (`Err(...)`) on any Unresolved, Match, missing/invalid witness, or Overflow failing both 512-bit and threshold_bound checks.
- **Standalone Lean 4 Validator CLI & Python Delegation (`Validator.lean`, `Validator/WitnessDecode.lean`, `Validator/WitnessVerify.lean`, `verify_cert.py`):**
  - The compiled Lean 4 validator binary supports `--primality-witness`, `--compositeness-witness`, and `--sidecar-resolution <bundle> (--target-max-log10 <n> | --target-bound <nat>) [--raw-sidecar <sidecar>] [--expected-sha256 <hex>]` to verify witness files, SHA-256 digests (via a single in-memory binary read without TOCTOU double reads), external target bounds, and full raw sidecar line coverage in linear `O(R + E)` time via `Std.HashSet` directly in compiled Lean 4.
  - `verify_cert.py` (`verifier_lib/witnesses.py`, `verifier_lib/trace.py`) delegates primality witnesses, high-bit (>= 2^64) compositeness witnesses, and sidecar resolution bundles (passing the certificate's target_max_log10) to the compiled Lean 4 validator binary, failing closed whenever a non-empty sidecar (or `--require-sidecar`) lacks sidecar_resolution_hash, the binary is unavailable, or any witness is rejected.

## 4. CRT Tensor Sieve and Witness Verification Gateway
Legacy hardware OpenCL/Metal GPU kernels and the unverified Rust GPU sieve module have been completely removed from the repository.
- **Current State:** All calculations run on the CPU engine without an unverified GPU sieve path.
- **Verification Status:** Legacy certificate compatibility retains GPU witness serialization and standalone verification in `verify_cert.py`, while host-side CRT checks validate against `ualbf_check_crt_1155_sound` / `check_crt_1155` from `Search/Mod1155Bridge.lean`.

## 4b. LLL Lattice Prune
The exact rational interval log-abundancy lattice prune lives in `rust-engine/src/lattice.rs`. It is outside the formally verified TCB.
- **Current State:** The prune is compiled with the `lattice` Cargo feature. It constructs all LLL lattice basis vectors $w_i$ and target bound $t$ using exact rational floor/ceiling interval operations over `rug::Rational`, derived directly from integer accumulators without floating-point conversions (`Float::to_f64()`, `f64.ln()`).
- **Verification Status:** Nothing about the prune is proven in Lean. When enabled, each branch elimination decision is computed via exact rational interval arithmetic to guarantee zero false negatives. Emitted LLL witness certificates are deterministically validated by `verify_cert.py` using exact rational Schmidt lower bounds. For branches that survive it, the exact ray-casting search (`composite_tonelli_shanks`, `solve_crt`) remains the final check.

## 4a. Trusted Mathematical Axioms
No mathematical results are assumed as Lean axioms. The ALLOWED_AXIOMS whitelist in `cert_util.py` is empty, and the auditor and `rust-engine/build.rs` reject any theorem whose status is `axiom`. All three proved prime-factor lower bounds are mechanically verified in `Quasiperfect/PrasadSunitha.lean` (and `Quasiperfect/HagisCohen.lean` for the 3-divisible case) and lifted to component-list corollaries in `Search/SearchMonad.lean`:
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
