# UALBF Lean 4 Proof Library

Welcome to the Lean 4 formalized proof component of the Unified Algebraic-Lattice Bipartition Framework (UALBF).

The Lean 4 Lake workspace lives at the repository root (`lakefile.toml` and `lean-toolchain`), organized into modular top-level libraries (`NumberTheory/`, `Quasiperfect/`, `QuasiperfectCerts/`, `Search/`), while this directory retains the standalone proof-tree validator (`Validator.lean` and `Validator/`) and the C FFI bridge (`ffi.c`, `include/verification_lib.h`).

## Architectural Overview

The Lean 4 workspace is structured in a **Four-Layer Architecture** strictly separating foundational logic from engine-specific computational wrappers:

- **Layer 1 (`NumberTheory/`):** General number theory independent of `IsQuasiperfect N` hypotheses.
- **Layer 2 (`Quasiperfect/`):** Quasiperfect number theory and pure-Init certificate kernels (`Quasiperfect/Kernel/`).
- **Certificate Shards (`QuasiperfectCerts/`):** Pure-kernel sharded Lean certificates verified directly by kernel decide.
- **Layer 3 (`Search/`):** Search-engine soundness proofs and `@[export]` FFI wrappers invoked by the Rust engine.

## Interactive Editing in VS Code and Dev Containers

Open the root multi-root workspace `ualbf.code-workspace` (or the repository root folder) so the **leanprover.lean4** extension detects `lean-toolchain` and `lakefile.toml` automatically, matching the [Lean 4 setup guide](https://leanprover.github.io/lean4/doc/setup.html) and [Mathlib4 project guide](https://leanprover-community.github.io/install/project.html).

- **Dev Container / GitHub Codespaces:**
  1. Reopen the repository in the Ubuntu devcontainer defined in `.devcontainer/devcontainer.json`.
  2. Wait for the post-create setup to install native dependencies, build the verification library (**make verification-lib**), and fetch the Mathlib4 cache (**make lean-cache**).
  3. Open `ualbf.code-workspace`, then open `Quasiperfect/Basic.lean` (or any proof module) to see live InfoView elaboration.

- **Local Desktop VS Code:**
  1. Open the workspace from the repository root (with `elan`, `rustup`, and native system libraries installed):
     ```bash
     code ualbf.code-workspace
     ```
  2. Accept the recommended **leanprover.lean4** and **rust-lang.rust-analyzer** extensions from `.vscode/extensions.json`.
  3. Run the **Build verification-lib** and **Fetch Mathlib4 cache** tasks from `.vscode/tasks.json` (or **Prepare Lean 4 editor environment**), then open any file under `NumberTheory/`, `Quasiperfect/`, or `Search/` for interactive editing.

## Directory and File Structure

```text
<repo-root>/
├── lakefile.toml             # Root Lake workspace configuration
├── lean-toolchain            # Pinned Lean 4 toolchain
├── NumberTheory/             # Layer 1: General Mathematics (No QPN assumptions)
├── Quasiperfect/             # Layer 2: Quasiperfect Number Theory & Kernel/
├── QuasiperfectCerts/        # Sharded pure-kernel Lean certificates
├── Search/                   # Layer 3: Search Engine Formalization & FFI
└── ualbf-project/lean4-proofs/
    ├── Validator.lean        # Standalone proof-tree & certificate validator CLI
    ├── Validator/            # ValidatorLib modules (SHA-256, JSON decode, streaming)
    └── ffi.c                 # C-FFI bridge for verification_lib
```

### Key Modules

- **`Validator.lean`**
  Standalone Lean 4 certificate and proof-tree validator executable (built via **lake build validator** and invoked by **make proof-tree** / **verify_cert.py --proof-tree**). Implements pure FIPS 180-4 SHA-256 verification and runs the formally verified `Quasiperfect/Kernel/` proof-tree checker so the Rust engine and C-FFI bridge stay outside the Trusted Computing Base.

- **`Quasiperfect/Basic.lean`**
  Contains foundational definitions shared universally across all layers: `sigma`, `IsQuasiperfect`, `abundancy_index`, `ExactValuation`, and `Bipartition`.

- **`Search/FFI.lean`**
  Computational wrappers bridging Lean 4's verified logic to the C-Foreign Function Interface (FFI) via `@[export]` definitions compiled into static libraries linked by `ualbf-project/rust-engine/build.rs`.

---

### Layer 1: NumberTheory (`NumberTheory/`)
*Mathematical foundations independent of Quasiperfect Numbers. All proofs in this folder are "purely" structural and upstreamable, meaning they do not rely on the `IsQuasiperfect N` hypothesis.*

- **`NumberTheory/Arithmetic.lean`**: Parity, elementary modular arithmetic, and prime factorization helpers.
- **`NumberTheory/EulerProduct.lean`**: Algebraic decomposition of the Euler totient ratio and `odd_euler_prod_sq_lt`.
- **`NumberTheory/RationalBounds.lean`**: Strict bounds on rational functions and prime abundancies.
- **`NumberTheory/Cyclotomic.lean`** & **`NumberTheory/CyclotomicAlgebra.lean`**: Cyclotomic polynomials, primitive roots, and Lifting-the-Exponent (LTE) lemmas.
- **`NumberTheory/Zsigmondy.lean`**: Formalization of Zsigmondy's Theorem for primitive prime divisors of $p^n - 1$.
- **`NumberTheory/QuadraticObstruction.lean`**: Pure quadratic-residue image and lifted prime-power survival cardinality library (`card_quadImage`, `card_quadImageNonzero`, `card_lifted_prime_pow_survival`, `card_crt_disjoint_union_survival`).
- **`NumberTheory/DiophantinePower.lean`**: Euclidean domain and UFD instances on $\mathbb{Z}[\sqrt{-2}]$, exact solutions to $2m^2 + 1 = y^3$ and $2m^2 + 1 = y^5$, and local prime-power non-square theorems.
- **`NumberTheory/ProductMinimization.lean`**: Rational threshold and Euler-product-coupled Lagrangian product minimization lemmas.
- **`NumberTheory/ABCConjecture.lean`**: Radical calculus, exact $e$-th root extraction (`natRootFloor`), Chebyshev primorial bound, and conditional ABC bounds.

---

### Layer 2: Quasiperfect (`Quasiperfect/`)
*Domain-specific proofs modeling Quasiperfect Numbers (`h : IsQuasiperfect N`).*

- **`Quasiperfect/BasicProperties.lean`**: Proves QPNs are odd perfect squares with $\gcd(N, \sigma(N)) = 1$.
- **`Quasiperfect/Obstruction.lean`**: Universal Modulo-8 Obstruction (Legendre-Cattaneo Filter): every odd prime $q \mid \sigma(N)$ satisfies $q \equiv 1$ or $3 \pmod 8$.
- **`Quasiperfect/Valuation.lean`** & **`Quasiperfect/ValuationObstruction.lean`**: Cattaneo (1951) and Hagis & Cohen (1982) valuation lower bounds and prime-power modular obstructions.
- **`Quasiperfect/PrasadSunitha.lean`**, **`Quasiperfect/HagisCohen.lean`**, **`Quasiperfect/Kernel/HagisCohenCore.lean`**, **`Quasiperfect/Kernel/HagisCohenVerifier.lean`**: Prime-factor lower bounds ($\omega(N) \ge 7$ unconditionally, $\omega(N) \ge 9$ for $3 \nmid N$, $\omega(N) \ge 16$ for $\gcd(N, 15) = 1$).
- **`Quasiperfect/BaselineLowerBound.lean`** & **`Quasiperfect/AnalyticalLowerBound.lean`**: Pure odd-square and abundancy-coupled analytical lower bounds.
- **`Quasiperfect/AbundancyBound.lean`**: Cross-multiplied abundancy upper and lower bounds.
- **`Quasiperfect/SmoothnessBound.lean`**, **`Quasiperfect/SmallestPrimeBound.lean`**, **`Quasiperfect/Kernel/SmoothnessStraddleCore.lean`**, **`Quasiperfect/Kernel/SmoothnessStraddleVerifier.lean`**, **`Quasiperfect/LargestPrimeFactor.lean`**: Smoothness, smallest-prime, and largest-prime-factor bounds.
- **`Quasiperfect/MultiplicityBounds.lean`**, **`Quasiperfect/SigmaDiophantine.lean`**, **`Quasiperfect/ABCBridge.lean`**: Prime multiplicity, Diophantine non-power obstructions, and ABC conjecture bridges.

---

### Layer 3: Search Engine Verification (`Search/`)
*Formal soundness proofs for the real-time search logic utilized within the Rust engine.*

- **`Search/Bipartition.lean`**: Prefix-suffix bipartition theorems and multiplicativity of $\sigma$ over coprime splits.
- **`Search/SieveSoundness.lean`**: Valuation sieve soundness theorems.

---

### Certificate Kernel (`Quasiperfect/Kernel/`) & Shards (`QuasiperfectCerts/`)
*Standalone, TCB-minimizing proof-tree certificate verification.*

- **`Quasiperfect/Kernel/Schema.lean`**: Inductive proof-tree certificate types (`LeafReason`, `CertTree`, `CertFile`, `ShardSpec`, `BundleManifest`).
- **`Quasiperfect/Kernel/Core.lean`** & **`Quasiperfect/Kernel/Checker.lean`**: Zero-Mathlib executable reflective certificate checker and diagnostic wrappers.
- **`Quasiperfect/Kernel/StreamChecker.lean`**: Zero-Mathlib streaming shard state machine (`stepStream`, `runStreamCheck`, `runStream_sound`).
- **`Quasiperfect/Kernel/Soundness.lean`**: Kernel-checked soundness of `checkCert`, `checkShardedCert`, and `checkShardedStreamCert_sound`.
- **`QuasiperfectCerts/Bound10Cert.lean`** & **`QuasiperfectCerts/Bound10CertShard0.lean`**..**`QuasiperfectCerts/Bound10CertShard2.lean`**: Pure-kernel sharded Lean 4 certificate proving `no_qpn_lt_10_10`.

---

## Validator Source Files in This Directory

- `Validator.lean`
- `Validator/BundleVerify.lean`
- `Validator/JsonDecode.lean`
- `Validator/LegacyCert.lean`
- `Validator/ManifestAudit.lean`
- `Validator/ManifestTheorems.lean`
- `Validator/Sha256.lean`
- `Validator/StreamVerify.lean`
- `Validator/WitnessDecode.lean`
- `Validator/WitnessVerify.lean`
