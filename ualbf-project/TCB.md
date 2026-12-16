# Trusted Computing Base (TCB) & Verification Boundaries

This document defines the Trusted Computing Base (TCB) for the Unified Algebraic-Lattice Bipartition Framework (UALBF). All legacy Rust search engine, FFI bridge, and standalone validator components have been retired so that the mathematical Trusted Computing Base consists strictly of **Lean 4** and **Mathlib4**.

## 1. Sole Mathematical Trusted Computing Base: Lean 4 & Mathlib4

Every theorem and certified lower bound in this repository is checked directly by the Lean 4 kernel:

- **Kernel & Toolchain:** The pinned Lean 4 toolchain (`lean-toolchain`), Lake build configuration (`lakefile.toml`), and pinned Mathlib4 dependency manifest (`lake-manifest.json`).
- **Standard Logical Axioms Only:** All theorems across `NumberTheory/`, `Quasiperfect/`, `QuasiperfectCerts/`, and `Search/` depend exclusively on Lean 4's three standard logical axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, zero `admit`, zero `native_decide`, zero `Lean.ofReduceBool`, and zero custom axioms.
- **Pure-Kernel Proof-Tree Certificates (`Quasiperfect/Kernel/` & `QuasiperfectCerts/`):**
  - The pure-Init total boolean checker `checkCert` (in `Quasiperfect/Kernel/Core.lean`, re-exported by `Quasiperfect/Kernel/Checker.lean`) is formally proved sound by `UALBF.Certificate.Soundness.checkCert_sound`:
    `checkCert tree B = true → ∀ N ≤ B, ¬ IsQuasiperfect N`.
  - Compositional soundness for sharded proof-tree bundles is formally proved by `UALBF.Certificate.Soundness.checkShardedCert_sound`.
  - Zero-Mathlib shard modules (`QuasiperfectCerts/Bound10CertShard0.lean`..`QuasiperfectCerts/Bound10CertShard2.lean`, importing only `Quasiperfect/Kernel/Core.lean`) and the skeleton in `QuasiperfectCerts/Bound10Cert.lean` are verified directly by kernel `decide` (no `native_decide`, no `Lean.ofReduceBool`, no compiled C runtime, no JSON decoder, and no FFI bridge).
  - `UALBF.Certificate.Bound10Cert.no_qpn_lt_10_10` (`∀ N < 10^10, ¬ IsQuasiperfect N`) is verified purely in the Lean 4 kernel, and `lake exe export-manifest` audits axioms directly from the compiled Lean environment.
  - Pure-kernel omega-bound certificates use `Quasiperfect/Kernel/HagisCohenCore.lean` and `Quasiperfect/Kernel/HagisCohenVerifier.lean`.
  - Pure-kernel Farkas-dual LP discharging and RUP/LRAT proof-compression certificates use the zero-Mathlib `Quasiperfect/Kernel/CompressionCore.lean` checkers paired with `Quasiperfect/Kernel/FarkasLP.lean` (`checkFarkasCert_sound`, `qpn_farkas_discharging_sound`) and `Quasiperfect/Kernel/LRATBridge.lean` (`checkLRAT_sound`, `lrat_qpn_refutation_sound`).
  - Pure-kernel sharded second-largest prime factor lower-bound certificates use the zero-Mathlib `Quasiperfect/Kernel/SecondLargestCore.lean` checkers paired with `Quasiperfect/Kernel/SecondLargestVerifier.lean` (`verifySecondLargestBoundSharded_sound`).

## 2. Pure-Init Primality, Compositeness, and Sidecar Resolution Checkers

The verification pipeline does not treat any probabilistic Miller-Rabin sufficiency test as an active, trusted mathematical axiom (`is_axiomatic: false` in `bounds_manifest.json`).

- **Pure-Init Witness Checkers & Soundness Theorems (`Quasiperfect/Kernel/WitnessCore.lean`, `Quasiperfect/Kernel/WitnessSoundness.lean`):**
  - `checkPrimalityCert` verifies recursive Pocklington (1914) and Brillhart-Lehmer-Selfridge (BLS 1975, `F^3 > n - 1`) primality certificates down to small-prime base cases, proved sound by `checkPrimalityCert_sound` (`checkPrimalityCert c = true → Nat.Prime (PrimalityCert.target c)`).
  - `checkCompositenessWitness` verifies arbitrary-precision divisor and Miller-Rabin compositeness witnesses at all bit widths, proved sound by `checkCompositenessWitness_sound` (`checkCompositenessWitness w = true → ¬ Nat.Prime w.candidate ∧ w.candidate > 1`).
  - `checkSidecarResolution` and `checkSidecarResolutionBundle` (parameterized over an externally supplied `targetBound : Nat`) verify discharged unresolved-candidate and overflow sidecar records, proved sound by `checkSidecarResolution_sound` and `checkSidecarResolutionBundle_sound`.

## 3. Trusted Mathematical Axioms

No mathematical results are assumed as Lean axioms. The `ALLOWED_AXIOMS` whitelist in `cert_util.py` is empty, and `lake exe export-manifest` records exact axiom dependencies directly from the Lean 4 environment. All three prime-factor lower bounds are mechanically verified in `Quasiperfect/PrasadSunitha.lean` and `Quasiperfect/HagisCohen.lean` and lifted to component-list corollaries in `Search/SearchMonad.lean`:

- **Coprime to 15 (`N.gcd 15 = 1`, bound 15):** `UALBF.QPN.PrasadSunitha.qpn_coprime_15_omega_bound` / `UALBF.Engine.prasad_sunitha_component_bound_qpn`.
- **Coprime to 3 (`N.gcd 3 = 1`, bound 8):** `UALBF.QPN.PrasadSunitha.qpn_coprime_3_omega_bound` (via `UALBF.QPN.HagisCohen.qpn_coprime_3_omega_ge_8`) / `UALBF.Engine.coprime_3_component_bound_qpn`.
- **Unconditional (including `3 | N`, bound 7):** `UALBF.QPN.PrasadSunitha.qpn_hagis1982_omega_bound` and `UALBF.QPN.PrasadSunitha.qpn_omega_bound` (via `UALBF.QPN.HagisCohen.qpn_div_3_omega_bound`) / `UALBF.Engine.baseline_component_bound_qpn`.

In `bounds_manifest.json`, `omega_bounds.hagis1982` records `proof_bound: 7`, `engine_justified_gap: 0`, and `is_axiomatic: false`, and `omega_bounds.div_5_coprime_3` records `proof_bound: 8`, `engine_justified_gap: 0`, and `is_axiomatic: false`.

## 4. Non-TCB Supporting Tooling

The following components are outside the mathematical TCB and do not affect the validity of any Lean 4 theorem:

- `lake exe zsqrt2-hunter` (`Search/ZSqrt2Hunter.lean`, `Search/ZSqrt2HunterMain.lean`): Standalone $\mathbb{Z}[\sqrt{-2}]$ Coppersmith-LLL small-roots hunter outside the mathematical TCB; emits diagnostic text/JSON reports without affecting any kernel-checked theorem.
- `lake exe cert-emitter` (`Search/CertEmitter.lean`, `Search/CertEmitterMain.lean`): Standalone Farkas-dual LP and LRAT witness emitter outside the mathematical TCB; shares `Quasiperfect/Kernel/CompressionCore.lean` types to emit and self-check witnesses while formal soundness rests exclusively on the Lean 4 kernel checkers.
- `ualbf-project/scripts/materialize_manifests.py`: Formats `lake exe export-manifest` JSON output into `proof_manifest.json` and `bounds_manifest.json` for the paper and static site.
- `ualbf-project/reference_search.py`: Pure-Python educational/reference implementation of the branch-and-bound search over small bounds.
- `ualbf-project/paper/` and `site/`: LaTeX manuscript sources, paper validation scripts, and the Astro static proof explorer.

## 5. Build Environment Variables & Configuration

Build utilities and paper generation scripts validate environment variables against `env_manifest.json` and `env_manifest.schema.json`.

See [ENV_REFERENCE.md](ENV_REFERENCE.md) for the generated reference table of active and deprecated environment variables.
