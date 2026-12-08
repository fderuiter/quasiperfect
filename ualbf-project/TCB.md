# Trusted Computing Base (TCB) & Verification Boundaries

This document defines the Trusted Computing Base (TCB) for the Unified Algebraic-Lattice Bipartition Framework (UALBF). To maintain transparency and strict mathematical certitude, we explicitly disclose the boundaries of our formally verified claims. The components listed below act as unverified external blocks, FFI boundaries, or trusted mathematical assumptions rather than mechanically checked proofs.

## 0. Standalone Formally Verified Lean 4 Proof-Tree Certificate Checker
For certified lower bounds backed by a proof-tree certificate (`UALBF/Certificate/`), the **Rust search engine and the Lean-to-Rust FFI boundary are removed from the Trusted Computing Base (TCB)**.

- **Architecture:** The Rust search engine acts solely as an untrusted proof-tree generator (`ualbf_engine --emit-proof-tree <bound> <output.json>`). It emits a deterministic JSON proof tree composed exclusively of exhaustive branch splits (prime-power exact valuation splits and coprime prefix-suffix bipartition splits) and sound leaf refutations backed by proven Lean theorems (`ruleA_safe`, `rust_sieve_soundness`, `rust_sieve_soundness_mod_3`, `rust_sieve_soundness_mod_5`, `reachability_soundness`, `prasad_sunitha_component_bound_qpn`, and `no_solution_no_qpn`).
- **Soundness Guarantee:** The total boolean checker `checkCert` (in `UALBF/Certificate/Checker.lean`) is formally proved sound by `UALBF.Certificate.Soundness.checkCert_sound`:
  `checkCert tree B = true → ∀ N ≤ B, ¬ IsQuasiperfect N`, with zero new axioms and zero `sorry`s. Unsound or unproven prune rules (such as CDG forced-cascade or Rule B pruning) are unconditionally rejected.
- **Residual TCB for Proof-Tree Certificates:**
  1. The **Lean 4 kernel** (when verified directly via `decide` inside Lean), plus the **Lean 4 compiler and C runtime** when executed as the compiled `validator --proof-tree <path>` binary (invoked by `verify_cert.py --proof-tree <path>`).
  2. The JSON decoder in `Validator.lean` mapping the serialized proof tree into the inductive `CertTree` representation.
  - Neither the Rust search engine, nor the Lean-to-Rust FFI callbacks, nor Ed25519 signing/telemetry plumbing are required to trust a bound accepted by `checkCert`.

## 1. Lean-to-Rust FFI Boundary (Legacy Telemetry & Live-Search Certificates)
The Foreign Function Interface (FFI) bridging the Lean 4 formalization and the Rust execution engine is unverified and applies only to legacy live-search telemetry certificates (not standalone proof-tree certificates verified by `checkCert`).
- **Current State:** The Rust execution engine relies on C-compatible data serialization and exported semantics via Lean's `@[export]` pragmas.
- **Verification Status:** While the individual Lean 4 proofs are mechanically checked and the Rust execution logic is highly robust, the bridging logic across the boundary itself forms a critical part of the TCB and is not formally proven.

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
- **Coprime to 3 (`N.gcd 3 = 1`, bound 7):** `UALBF.QPN.PrasadSunitha.qpn_coprime_3_omega_bound` (and compatibility wrapper `UALBF.QPN.PrasadSunitha.qpn_div_5_coprime_3_omega_bound`) / `UALBF.Engine.coprime_3_component_bound_qpn` (and `UALBF.Engine.prasad_sunitha_component_bound_div_5_coprime_3`).
- **Unconditional (including `3 | N`, bound 7):** `UALBF.QPN.PrasadSunitha.qpn_hagis1982_omega_bound` and `UALBF.QPN.PrasadSunitha.qpn_omega_bound` (via `UALBF.QPN.HagisCohen.qpn_div_3_omega_bound`) / `UALBF.Engine.baseline_component_bound_qpn` (and `UALBF.Engine.prasad_sunitha_component_bound_hagis1982`).

In `bounds_manifest.json`, `omega_bounds.hagis1982` records `proof_bound: 7`, `engine_justified_gap: 0`, and `is_axiomatic: false` with citation to Hagis & Cohen (1982). Under both `--proof-mode=pure` and `--proof-mode=axiomatic`, the engine enforces the Lean-proved 7-factor baseline on 3-divisible branches (and 7 / 15 on coprime branches), stamping every MinFactors prune with its exact "lean:" theorem name (`UALBF.Engine.baseline_component_bound_qpn`, `UALBF.Engine.coprime_3_component_bound_qpn`, or `UALBF.Engine.prasad_sunitha_component_bound_qpn`).

Some pruning rules still depend on assumptions that are not Lean theorems. Each trace event names the theorem behind its prune (prefixed "lean:") or says what is assumed (prefixed "conditional:", "partial:" or "unproven:"), and the ray-casting phase counts every abandoned prefix in the math_interruptions counter, which `verify_cert.py` rejects as incomplete coverage.

## 5. Build Environment Variables & Verification Configuration

All build tools, certificate verification scripts, and paper generation utilities strictly validate environment variables against `env_manifest.json` and `env_manifest.schema.json`.

<!-- ENV_TABLE_TCB_START -->
| Variable | Type | Default | Status | Description |
|---|---|---|---|---|
| `LEAN_SYSROOT` | path | `null` | Active | Path to the mandatory Lean toolchain sysroot directory required for standard engine builds |
| `MOCK_LEAN` | boolean | `null` | Active | Bypasses external Lean binary invocation during tests by enabling mock verification |
| `UALBF_ALLOW_LOGIC_MISMATCH` | boolean | `null` | Active | Allows execution to proceed despite logic or manifest hash mismatch during certificate verification |
| `UALBF_ALLOW_MISSING_SOURCES` | boolean | `null` | Active | Allows certificate verification without requiring local Lean 4 proof source files |
| `UALBF_CERT_PATH` | path | `null` | Active | Custom path to the formal certificate JSON file for ingest and verification |
| `UALBF_CHECKPOINT_INTERVAL_SEC` | integer | `30` | Active | Periodic checkpoint flush interval in seconds during standalone execution |
| `UALBF_CHECKPOINT_PATH` | path | `"checkpoint.json"` | Active | Path to the atomic JSON checkpoint file used for crash-safe standalone and controller resume |
| `UALBF_CLUSTER_TOKEN` | string | `""` | Active | Shared authentication token used for distributed controller and worker cluster RPCs |
| `UALBF_CONTROLLER_ADDR` | string | `"127.0.0.1:8080"` | Active | Network bind or target address for the distributed search controller |
| `UALBF_DETERMINISTIC_SEED` | integer | `null` | Active | Optional deterministic RNG seed for reproducible trace sampling |
| `UALBF_ENABLE_TRACE` | boolean | `false` | Active | Enables pruning trace recording to trace.jsonl in unsigned standalone builds |
| `UALBF_HEARTBEAT_INTERVAL_SEC` | integer | `5` | Active | Interval in seconds between distributed worker heartbeat messages |
| `UALBF_HEARTBEAT_TIMEOUT_SEC` | integer | `15` | Active | Timeout in seconds before a silent distributed worker is considered lost |
| `UALBF_IN_STAGING_WORKSPACE` | boolean | `null` | Active | Flag indicating execution within a staging workspace for audit checks |
| `UALBF_MAX_CERT_SIZE_MB` | float | `10.0` | Active | Maximum allowed formal certificate file size in megabytes |
| `UALBF_MAX_EXPONENT` | integer | `0` | Active | Maximum prime-power exponent considered in Phase 1 search space (0 = dynamically derived from target_bound) |
| `UALBF_MIN_RIGOR` | float | `0.0` | Active | Minimum acceptable rigor level ratio required during certificate verification |
| `UALBF_MODE` | string | `"standalone"` | Active | Execution mode for the Rust search engine (standalone, controller, or worker) |
| `UALBF_NO_RESUME` | boolean | `false` | Active | Disables automatic resume from an existing standalone checkpoint file and starts a fresh search |
| `UALBF_PREFIX_STOP_THRESHOLD` | integer | `100000000000` | Active | DFS search threshold where prefix construction stops when n_L exceeds this value |
| `UALBF_PROOF_MANIFEST` | path | `null` | Active | Custom path to the proof manifest JSON file containing theorem verification checksums |
| `UALBF_PROOF_MODE` | string | `"axiomatic"` | Active | Proof enforcement mode for prime-factor lower bounds (pure or axiomatic) |
| `UALBF_SAMPLING_RATE` | float | `null` | Active | Optional sampling rate for probabilistic trace event recording |
| `UALBF_SIDECAR_PATH` | path | `"overflow_sidecar.log"` | Active | Path to the overflow sidecar log file hashed into the formal exhaustion certificate |
| `UALBF_SIDECAR_RHO_BUDGET` | integer | `200000` | Active | Maximum Pollard's rho iterations per restart during bounded sidecar resolution |
| `UALBF_SIEVE_LIMIT` | integer | `0` | Active | Number of primes evaluated in Phase 1 CRT tensor sieve (0 = dynamically derived from prefix_stop_threshold and target_bound) |
| `UALBF_SIGNING_KEY_PATH` | path | `null` | Active | Path to the persistent Ed25519 private signing key file (32 raw bytes or 64 hex characters) used to sign formal exhaustion certificates |
| `UALBF_SKIP_CERT` | boolean | `false` | Active | Explicitly opt out of formal Ed25519 certificate generation (allows running builds compiled with --no-default-features) |
| `UALBF_TARGET_MAX_LOG10` | integer | `43` | Active | Upper bound log10 exponent for search space (N < 10^max) |
| `UALBF_TARGET_MIN_LOG10` | integer | `37` | Active | Lower bound log10 exponent for search space (N > 10^min) |
| `UALBF_THREADS` | integer | `null` | Active | Maximum number of Rayon worker threads for parallel search (null = use all available host cores) |
| `UALBF_TRIAL_DIVISION_LIMIT` | integer | `10000000` | Active | Trial division search limit used when attempting small prime factor discovery during search branch expansion |
| `UALBF_TRUSTED_PUBLIC_KEY` | string | `null` | Active | Hex-encoded Ed25519 public key pinned for formal certificate signature verification |
| `UALBF_VERIFY_SIDECAR` | path | `null` | Active | Path to an existing overflow sidecar log file to verify offline before exiting |
| `ALLOW_UNVERIFIED_BUILD` | boolean | `null` | Deprecated | Deprecated bypass flag for unverified builds; execution is halted if detected |
| `UALBF_ALLOW_UNVERIFIED_GPU` | boolean | `false` | Deprecated | Deprecated legacy GPU sieve flag; unverified GPU paths have been removed and all calculations run on the CPU |
| `UALBF_DUMMY_PAPER_CI` | boolean | `null` | Deprecated | Deprecated bypass flag for CI paper macro generation; execution is halted if detected |
| `UALBF_ENABLE_DIAGNOSTICS` | boolean | `null` | Deprecated | Removed no-op diagnostics flag; rejected at engine startup if set |
| `UALBF_FP_RATE` | float | `null` | Deprecated | Removed no-op false-positive rate flag; rejected at engine startup if set |
| `UALBF_SKIP_VALIDATION` | boolean | `null` | Deprecated | Deprecated bypass flag for certificate validation; execution is halted if detected |
<!-- ENV_TABLE_TCB_END -->

---
By explicitly defining these boundaries, future research contributors can better identify current verification gaps and contribute meaningful proofs to the repository.
