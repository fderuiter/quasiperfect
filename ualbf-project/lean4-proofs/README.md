# UALBF Lean 4 Proof Library

Welcome to the Lean 4 formalized proof component of the Unified Algebraic-Lattice Bipartition Framework (UALBF).

This sub-project is designed to provide complete, machine-checked mathematical verification for the bounds and theorems used by the high-performance Rust engine. The purpose of this library is to guarantee that the mathematical constraints and pruning heuristics hardcoded into the computational search (such as the Prasad-Sunitha abundancy bounds and Legendre-Cattaneo obstructions) have rigorous foundational proofs.

## Architectural Overview

The Lean 4 project is structured in a **Four-Layer Architecture** strictly separating foundational logic from engine-specific computational wrappers. 

This strict separation ensures that purely mathematical theorems (Pure layer) do not depend on the specific hypotheses of Quasiperfect Numbers (QPN layer), and that the Rust engine's runtime checks (Engine and FFI layers) are directly backed by verified bounds.

## Interactive Editing in VS Code and Dev Containers

Because this Lean 4 package is nested inside the monorepo and `lakefile.lean` links against the Rust verification library, open the root multi-root workspace `ualbf.code-workspace` rather than only the repository root folder. This lets the **leanprover.lean4** extension detect `lean-toolchain` and `lakefile.lean` automatically, matching the [Lean 4 setup guide](https://leanprover.github.io/lean4/doc/setup.html) and [Mathlib4 project guide](https://leanprover-community.github.io/install/project.html).

- **Dev Container / GitHub Codespaces:**
  1. Reopen the repository in the Ubuntu devcontainer defined in `.devcontainer/devcontainer.json`.
  2. Wait for the post-create setup to install native dependencies, build the verification library (**make verification-lib**), and fetch the Mathlib4 cache (**make lean-cache**).
  3. Open `ualbf.code-workspace`, then open `UALBF/Basic.lean` (or any proof module) to see live InfoView elaboration.

- **Local Desktop VS Code:**
  1. Open the workspace from the repository root (with `elan`, `rustup`, and native system libraries installed):
     ```bash
     code ualbf.code-workspace
     ```
  2. Accept the recommended **leanprover.lean4** and **rust-lang.rust-analyzer** extensions from `.vscode/extensions.json`.
  3. Run the **Build verification-lib** and **Fetch Mathlib4 cache** tasks from `.vscode/tasks.json` (or **Prepare Lean 4 editor environment**), then open any file under `UALBF/` for interactive editing.

## Directory and File Structure

Below is a comprehensive, file-by-file breakdown of the directory structure and the logical systems contained within each file.

```text
lean4-proofs/
├── UALBF.lean                # Root importer
├── Validator.lean            # Standalone proof-tree & certificate validator executable
└── UALBF/
    ├── Basic.lean            # Layer 0 definitions
    ├── FFI.lean              # C-bindings for the Rust engine
    ├── Pure/                 # Layer 1: General Mathematics (No QPN assumptions)
    ├── QPN/                  # Layer 2: Quasiperfect Number Theory
    ├── Engine/               # Application Layer: Search Engine Formalization
    └── Certificate/          # Standalone proof-tree certificate schema, checker, and soundness
```

### Root Files

- **`UALBF.lean`**
  The root import file for the entire Lean 4 proof library. This file simply sequentially imports the four foundational layers (Basic, Pure, QPN, and Engine/FFI). It ensures that when the Rust engine's `../rust-engine/build.rs` compiles the library, all mathematical dependencies are statically verified.

- **`Validator.lean`**
  Standalone Lean 4 certificate and proof-tree validator executable (built via **lake build validator** and invoked by **make proof-tree** / **verify_cert.py --proof-tree**). Implements pure FIPS 180-4 SHA-256 verification and runs the formally verified `UALBF/Certificate/` proof-tree checker so the Rust engine and C-FFI bridge stay outside the Trusted Computing Base.

- **`UALBF/Basic.lean` (Layer 0)**
  Contains foundational definitions shared universally across all lower layers. Here, you will find the definitions for the arithmetic sum-of-divisors function `sigma`, the core predicate `IsQuasiperfect`, the `abundancy_index` formulation, `ExactValuation`, and the `Bipartition` structure which defines how the search space is mathematically split.

- **`UALBF/FFI.lean`**
  Computational wrappers bridging Lean 4's verified logic to the C-Foreign Function Interface (FFI). Because Lean erases pure `Prop` proofs at runtime, this file provides executable boolean `def`s (tagged with `@[export]`) that mirror the proven theorems. These definitions compile into the static library invoked directly by the Rust execution threads.

---

### Layer 1: Pure (`UALBF/Pure/`)
*Mathematical foundations independent of Quasiperfect Numbers. All proofs in this folder are "purely" structural and upstreamable, meaning they do not rely on the `IsQuasiperfect N` hypothesis.*

- **`UALBF/Pure/Arithmetic.lean`**
  Generic helpers and foundational lemmas handling parity, elementary modular arithmetic, and prime factorization properties. Serves as the bedrock for the more complex algebraic proofs upstream.

- **`UALBF/Pure/EulerProduct.lean`**
  Provides the algebraic decomposition of the Euler totient ratio ($N / \phi(N)$) into an abundancy index multiplied by a correction factor product, plus the pure odd-integer telescoping bound `odd_euler_prod_sq_lt` ($(\prod_{p \in S} p/(p-1))^2 < (m + 2k - 2)/(m - 2)$ for odd integers $\ge m \ge 3$).

- **`UALBF/Pure/RationalBounds.lean`**
  A structural toolkit for evaluating strict bounds on rational functions and infinite series over primes. Used heavily to formalize constraints on prime abundancies.

- **`UALBF/Pure/Cyclotomic.lean`**
  The core machinery for cyclotomic polynomials. Contains evaluation bounds, characterization of primitive roots, GCD structure, and the vital Lifting-the-Exponent (LTE) lemma which is crucial for proving prime factor presence.

- **`UALBF/Pure/CyclotomicAlgebra.lean`**
  Provides auxiliary and inductive sub-lemmas bounding specific algebraic expansions required by the broader cyclotomic theory.
  
- **`UALBF/Pure/Zsigmondy.lean`**
  The formalization of the classical Zsigmondy's Theorem. This file elegantly combines the cyclotomic machinery to formally prove the existence of primitive prime divisors for the expression $p^n - 1$. 

- **`UALBF/Pure/QuadraticObstruction.lean`**
  Pure quadratic-residue image and lifted prime-power survival cardinality library (`card_quadImage`, `card_quadImageNonzero`, `card_lifted_prime_pow_survival`, `card_crt_disjoint_union_survival`). Proves closed-form survival counts in constant kernel time without `IsQuasiperfect` hypotheses.

- **`UALBF/Pure/DiophantinePower.lean`**
  Self-contained Euclidean domain (`instEuclideanDomainZsqrtdNegTwo`) and unique factorization monoid (`instUniqueFactorizationMonoidZsqrtdNegTwo`) instances on $\mathbb{Z}[\sqrt{-2}]$ via nearest-integer division, unit characterization (`isUnit_iff_eq_one_or_neg_one`), exact $\mathbb{N}$ solutions to $2m^2 + 1 = y^3$ (`two_mul_sq_add_one_eq_cube_iff`) and $2m^2 + 1 = y^5$ (`two_mul_sq_add_one_eq_pow_five_iff`), and local prime-power non-square theorems (`sigma_prime_sq_not_square`, `sigma_prime_pow_four_isSquare_iff`).

- **`UALBF/Pure/ProductMinimization.lean`**
  Pure rational threshold and Euler-product-coupled Lagrangian product minimization lemmas (`prod_ge_of_winner_set`, `prod_ge_of_winner_set_rat`, `prod_ge_of_sub_one_set_rat`, `prod_weight_ge_of_euler_and_card`, `prod_weight_ge_of_euler`) plus exact `Nat`-to-`ℚ` cross-multiplication bridges with zero `IsQuasiperfect` hypotheses.

- **`UALBF/Pure/ABCConjecture.lean`**
  Pure Layer 1 radical calculus, exact $e$-th root extraction (`natRootFloor`, `natRootFloor_spec`, `le_natRootFloor_of_pow_le`, `natRootFloor_le_of_lt_pow`), valuation-weighted radical bounds (`radical_pow_le_of_factorization_ge`), Chebyshev primorial bound (`radical_le_four_pow_sup_primeFactors`: $\operatorname{rad}(n) \le 4^{P^+(n)}$), geometric-sum identity $(p - 1)\sigma(p^k) + 1 = p^{k+1}$ (`prime_sub_one_mul_sigma_prime_pow_add_one`), and conditional ABC bounds on both global $(2m^2, 1, 2m^2 + 1)$ (`abc_two_mul_sq_succ_powerful_bound` with sharp $2m^2 \le C$) and local prime-power triples (`abc_prime_pow_sigma_radical_lower_bound`, `abc_prime_pow_sigma_squarefull_finiteness` for $0 < \varepsilon < 1/6$) with zero `IsQuasiperfect` hypotheses.

---

### Layer 2: QPN (`UALBF/QPN/`)
*Domain-specific proofs modeling Quasiperfect Numbers. Every theorem in this folder requires the `h : IsQuasiperfect N` hypothesis.*

- **`UALBF/QPN/BasicProperties.lean`**
  Proves essential attributes that any Quasiperfect number must possess. Crucially, it proves that $\sigma(N)$ is odd, that QPNs must be perfect squares (specifically, odd perfect squares), that QPNs cannot be double squares, and that $\gcd(N, \sigma(N)) = 1$ (`qpn_coprime_sigma` and `qpn_exact_val_sigma_not_dvd`).

- **Obstruction.lean**
  Formalizes the **Universal Modulo-8 Obstruction** (Legendre-Cattaneo Filter). It proves that if $q$ is an odd prime factor of $\sigma(N)$ for a quasiperfect $N$, then $q \equiv 1$ or $3 \pmod 8$.

- **`UALBF/QPN/Valuation.lean`**
  Consolidates Cattaneo (1951) and Hagis & Cohen (1982) algebraic valuation constraints (`qpn_exp_mod8_3`, `qpn_exp_mod8_5`, `qpn_exp_mod8_1`, `qpn_exp_mod3_rule`, `qpn_exp_ge_four_of_mod`) and prime-specific lower bounds (`val_3_ge_4`, `val_5_ge_4`, `val_7_ge_4`, `val_11_ge_4`, `val_13_ge_4`).

- **`UALBF/QPN/ValuationObstruction.lean`**
  Layered bridge above `UALBF/QPN/Valuation.lean` combining valuation lower bounds (`val_3_ge_4`, `val_5_ge_6`, `val_7_ge_4`, `val_11_ge_4`, `val_13_ge_6`) with prime-power modular obstructions via `qpn_sigma_mod_prime_pow_survival` to prove `qpn_sigma_mod_1296_of_3_dvd`, `qpn_sigma_mod_250000_of_5_dvd`, backward-compatible mod-81/25 survival sets, and un-truncated prime-power survival sets (`qpn_sigma_mod_15625_survival`, `qpn_sigma_mod_14641_survival`, `qpn_sigma_mod_4826809_survival`, `qpn_sigma_mod_194481_survival`, and lifted primes 17 through 43).

- **`UALBF/QPN/PrasadSunitha.lean`**
  Formalizes the Prasad & Sunitha (2017) odd special-factors theorem (`qpn_odd_special_factors`), the Prasad-Sunitha bound ($\omega(N) \ge 15$ when $\gcd(N, 15) = 1$), the kernel-checked coprime-to-3 bound ($\omega(N) \ge 8$ when $\gcd(N, 3) = 1$), and the unconditional Hagis & Cohen (1982) 7-factor lower bound (`qpn_hagis1982_omega_bound`, $\omega(N) \ge 7$ for all quasiperfect numbers including 3-divisible cases).

- **`UALBF/QPN/BaselineLowerBound.lean`**
  Lightweight Layer 2 module proving the pure odd-square baseline lower bounds (`qpn_lower_bound_unconditional_sq`: $N \ge 23\,520\,996\,524\,025 \approx 2.35 \times 10^{13}$; `qpn_lower_bound_coprime_15_sq`: $N \ge 1.52 \times 10^{43}$) directly from `UALBF/QPN/BasicProperties.lean` and `UALBF/QPN/PrasadSunitha.lean`, enabling `UALBF/QPN/AbundancyBound.lean` to prove $10^6 < N$ without import cycles.

- **`UALBF/QPN/AnalyticalLowerBound.lean`**
  Formalizes abundancy-coupled valuation-floor analytical lower bounds across all divisibility branches by combining the modular rules, all 70 pure-kernel certified floors in `improvedPrimeFloorTable_sound`, `qpn_coprime_3_omega_ge_9`, and Euler-product abundancy (`qpn_two_lt_euler_prod`: $E(N) > 2$) via pure-kernel Lagrangian product minimization (`qpn_lower_bound_div_3` and `qpn_lower_bound_unconditional`: $N \ge 58{,}946{,}696{,}576{,}293{,}112{,}015{,}625 > 5.89 \times 10^{22}$; `qpn_lower_bound_div_5_coprime_3` and `qpn_lower_bound_coprime_3`: $N \ge 1.939 \times 10^{41}$; `qpn_lower_bound_coprime_15`: $N \ge 9.449 \times 10^{118}$).

- **`UALBF/QPN/HagisCohen.lean`**, **`UALBF/QPN/HagisCohenCore.lean`**, **`UALBF/QPN/HagisCohenVerifier.lean`**, **`UALBF/QPN/HagisCohenCert.lean`**, **`UALBF/QPN/HagisCohenCert1.lean`**..**`UALBF/QPN/HagisCohenCert8.lean`**, **`UALBF/QPN/Coprime3Omega8Cert.lean`**, **`UALBF/QPN/Coprime3Omega9Cert.lean`**
  Formalizes the 3-divisible Hagis & Cohen (1982) 7-factor lower bound (`qpn_div_3_omega_bound`), the coprime-to-3 8-factor bootstrap lower bound (`qpn_coprime_3_omega_ge_8`), and the coprime-to-3 9-factor lower bound (`qpn_coprime_3_omega_ge_9`, `qpn_coprime_3_omega_bound`, `qpn_div_5_coprime_3_omega_bound`) via a generalized pure-kernel certificate verifier (with last-prime discriminant witness, multilinear resolver, and Euler-ceiling verification via `verifyCertWithCeiling`) and independently kernel-checked certificate modules (zero custom axioms, zero sorry, zero native_decide).

- **`UALBF/QPN/Div3Omega8Core.lean`**, **`UALBF/QPN/Div3Omega8Verifier.lean`**, **`UALBF/QPN/Div3Omega8Cert.lean`**, **`UALBF/QPN/Div3Omega8CertShard0.lean`**..**`UALBF/QPN/Div3Omega8CertShard78.lean`**
  Pure-kernel 7-prime reflective verifier and sharded certificate for the 3-divisible 7-factor partition problem ($3 \mid N$ and $\omega(N) = 7$). `Div3Omega8Core.lean` has zero Mathlib imports (pure Lean 4 Init primitives) and supports sharded tree verification, `val_3_ge_4`, `minExpForDiv3` (`val_ge_6_of_mod8_5`, `qpn_exp_ge_four_of_mod`), Cattaneo mod-8, cyclotomic prime-order divisor witnesses (`ExpWitness`), tightened $N / \varphi(N)$ Euler-ceiling pruning (`LeafReason`), generalized two-prime wheel sweeps (`Div3Cert`), Touchard mod-24, odd special factors, coprimality, and abundancy starvation leaves so shard modules verify deterministically via kernel decide. `Div3Omega8Verifier.lean` proves strictly unconditional `checkDiv3Omega8_sound` as well as the separately isolated conditional wrapper `checkDiv3Omega8_conditional_sound` (zero custom axioms, zero sorry, zero native_decide). `Div3Omega8Cert.lean` assembles the Mathlib-free shards to prove the explicitly conditional theorem `qpn_div_3_omega_ge_8_outside_fermat_high_exp` ($3 \mid N \to \neg \text{FermatStemHighExp } N \to 8 \le \omega(N)$), keeping the unconditional `qpn_omega_bound` at $7$.

- **`UALBF/QPN/AbundancyBound.lean`**
  Integrates the generalized Rational Bounds with the specific QPN hypothesis, cementing the cross-multiplied abundancy upper and lower bounds utilized throughout the paper's theory.

- **`UALBF/QPN/SmoothnessBound.lean`**
  Establishes unconditional lower bounds on the largest prime factor of $\sigma(N) = 2N + 1$ (`qpn_sigma_largest_prime_factor_ge_19`, `qpn_two_mul_add_one_prime_factor_ge_19`, `qpn_sigma_not_18_smooth`, `qpn_sigma_prime_factor_mod_8`, and the upgraded 42-smoothness corollaries `qpn_sigma_not_42_smooth`, `qpn_sigma_largest_prime_factor_ge_43`, `qpn_two_mul_add_one_prime_factor_ge_43`): every prime factor of $\sigma(N)$ satisfies $q \equiv 1$ or $3 \pmod 8$, $\sigma(N)$ cannot be 42-smooth, and hence $\exists q \in (\sigma(N)).\text{primeFactors},\, q \ge 43$.

- **`UALBF/QPN/SmallestPrimeBound.lean`**
  Establishes general and active-frontier upper bounds on the smallest prime factors and forced prime prefixes of quasiperfect numbers (`qpn_minPrime_ge_3`, `qpn_minPrime_general_bound`, `qpn_omega_eq_7_minPrime_eq_3`, `qpn_omega_eq_7_secondPrime_le_13`, `qpn_omega_eq_7_bounds`, `qpn_omega_eq_7_thirdPrime_le_67`, `qpn_omega_le_14_minPrime_le_5`, `qpn_omega_eq_8_minPrime_eq_3`, `qpn_omega_eq_8_secondPrime_le_13`, `qpn_omega_eq_8_bounds`, `qpn_coprime_3_omega_eq_9_dvd_35`, `qpn_coprime_3_omega_eq_9_minPrime_eq_5`, `qpn_coprime_3_omega_eq_9_secondPrime_eq_7`, `qpn_coprime_3_omega_eq_9_thirdPrime_le_13`): $3 p_1(N) < 2\omega(N) + 6$ unconditionally for all $N$, $p_1(N) = 3 \land p_2(N) \le 13 \land p_3(N) \le 67$ when $\omega(N) = 7$, $p_1(N) = 3 \land p_2(N) \le 13$ when $\omega(N) = 8$, $p_1(N) \le 5$ when $\omega(N) \le 14$, and $35 \mid N$ with $p_1(N) = 5$, $p_2(N) = 7$, and $p_3(N) \le 13$ when $\gcd(N, 3) = 1 \land \omega(N) = 9$.

- **`UALBF/QPN/SmoothnessStraddleCore.lean`**, **`UALBF/QPN/SmoothnessStraddleVerifier.lean`**
  Zero-Mathlib pure-kernel reflective smoothness-straddle core (`verifySmoothnessBound`) and kernel-checked soundness verifier (`verifySmoothnessBound_sound`). Combines exhaustive odd-prime pool completeness, partitioned Euler-window bounds ($2 < \prod p/(p-1) < 2.0094$ for $3 \mid N$, $< 2.0069$ for $3 \nmid N$), proven $\omega(N)$ lower bounds ($7/9/15$), Cattaneo mod-8 / Hagis-Cohen mod-3 / coprimality / explicit prime-divisor mod-8 witnesses checked in-kernel by `isPrimeBool`, and depth-bounded exponent straddling.

- **`UALBF/QPN/LargestPrimeFactor.lean`**
  Defines `largestPrimeFactor` ($P^+(n)$) and proves direct analytic and pure-kernel reflective lower bounds on $P^+(2N+1)$ and $P^+(N)$: the valuation-driven Zsigmondy bound (`largestPrimeFactor_sigma_ge_of_valuation`), the unconditional $P^+(2N+1) \ge 19$ bound (`largestPrimeFactor_sigma_ge_19`), the conditional $P^+(2N+1) \ge 43$ bound for $3 \mid N$ with $v_3(N) \ge 12$ (`largestPrimeFactor_sigma_ge_43_of_val3_ge_12`), the unconditional $P^+(2N+1) \ge 43$ bound via cyclotomic classification and geometric Euler-tail bounds (`largestPrimeFactor_sigma_ge_43`, `exists_prime_dvd_sigma_ge_43`), and the unconditional $P^+(N) \ge 59$ (`largestPrimeFactor_ge_59`, `exists_prime_dvd_ge_59`), $P^+(N) \ge 53$ (`largestPrimeFactor_ge_53`, `exists_prime_dvd_ge_53`), and $P^+(N) \ge 29$ (`largestPrimeFactor_ge_29`, `exists_prime_dvd_ge_29`) bounds via `verifySmoothnessBound_sound`.

- **`UALBF/QPN/MultiplicityBounds.lean`**
  Proves partitioned and unconditional prime-multiplicity and divisor-count lower bounds for quasiperfect numbers: the Zsigmondy valuation-driven $\omega(2N+1) \ge \tau(v_p(N)+1)-1$ bound (`qpn_two_mul_add_one_omega_ge_tau_val_sub_one`), $\Omega(2N+1) \ge \omega(N)$ with branch/unconditional floors $7/9/15$ (`qpn_two_mul_add_one_bigOmega_ge_7`, `qpn_two_mul_add_one_bigOmega_ge_9_coprime_3`, `qpn_two_mul_add_one_bigOmega_ge_8_coprime_3`, `qpn_two_mul_add_one_bigOmega_ge_15_coprime_15`), $\Omega(N)$ floors $16/22/30$ (`qpn_bigOmega_ge_16_div_3`, `qpn_bigOmega_ge_22_div_5_coprime_3`, `qpn_bigOmega_ge_20_div_5_coprime_3`, `qpn_bigOmega_ge_30_coprime_15`, `qpn_bigOmega_ge_16`), and $\tau(N)$ floors $3645/45927/14348907$ (`qpn_tau_ge_3645_div_3`, `qpn_tau_ge_45927_div_5_coprime_3`, `qpn_tau_ge_15309_div_5_coprime_3`, `qpn_tau_ge_14348907_coprime_15`, `qpn_tau_ge_3645`).

- **`UALBF/QPN/SigmaDiophantine.lean`**
  Establishes unconditional Diophantine non-primality, non-power, and prime-power obstructions on $\sigma(N) = 2m^2 + 1$: `qpn_sigma_not_prime`, `qpn_sigma_not_square`, `qpn_sigma_not_cube`, `qpn_sigma_not_fifth_power`, `qpn_sigma_prime_power_mod_48` ($\sigma(N) = q^k$ forces $q \equiv 19 \pmod{48}, k \equiv 1 \pmod 4$ or $q \equiv 43 \pmod{48}, k \equiv 3 \pmod 4$ with $k \ge 7$), and `qpn_sigma_prime_power_exp_dvd` ($r \mid q - 1$ for every prime $r \mid v_p(N) + 1$).

- **`UALBF/QPN/ABCBridge.lean`**
  Strictly separates unconditional Layer 2 radical bounds for 4-full quasiperfect numbers (`qpn_four_full_radical_sq_le_sqrt`, `qpn_four_full_squarefull_sigma_is_alpha_beta_powerful`, yielding $\alpha = 1/2$) from conditional theorems parameterized by `ABCConjectureStatement`: tight effective ceilings via $E_{\text{gap}}$-th root extraction (`qpn_abc_powerful_effective_ceiling`, `qpn_abc_powerful_effective_ceiling_example` proving $N \le 48$ at $\varepsilon = 1/10, K = 1, \alpha = 1, \beta = 1/3$), 4-full squarefull-$\sigma$ finiteness (`qpn_abc_four_full_squarefull_sigma_finiteness`, $0 < \varepsilon < 1/3$), local prime-power ABC bounds bridged to `val_3_ge_4`, `val_5_ge_6`, `qpn_exp_mod8_3`, and `val_ge_6_of_mod8_5` (`qpn_abc_local_sigma_radical_lower_bound`, `qpn_abc_local_squarefull_finiteness`, $0 < \varepsilon < 1/6$), and the Chebyshev smoothness bridge (`qpn_abc_sigma_largest_prime_factor_log_lower_bound`).

---

### Layer 3: Engine Verification (`UALBF/Engine/`)
*Contains the formal soundness proofs for the real-time search logic utilized within the Rust engine.*

- **`UALBF/Engine/Bipartition.lean`**
  Formalizes the Prefix-Suffix bipartition theorems utilized by the Rust backend's depth-first search. Proves the multiplicativity of the Sigma function over the bipartition space, formally validating that because left ($N_L$) and right ($N_R$) sub-trees are coprime, $\sigma(N_L \cdot N_R) = \sigma(N_L) \cdot \sigma(N_R)$.

- **`UALBF/Engine/SieveSoundness.lean`**
  Provides exact valuation theorems that formally prove the Rust engine's valuation sieve (which discards sub-topologies using divisibility invariants) is mathematically sound. This covers the valuation sieve rule only: it does not show that the search as a whole is complete, and other pruning rules in the engine (for example bounds computed only over the engine's finite component list) are not justified by these theorems.

---

### Certificate Verification (`UALBF/Certificate/`)
*Standalone, TCB-minimizing proof-tree certificate verification.*

- **`UALBF/Certificate/Schema.lean`**
  Defines the inductive proof-tree certificate types (`LeafReason`, `CertTree`, `CertFile`, `ShardSpec`, `BundleManifest`) encoding exhaustive prime-power, next-prime, and bipartition case splits together with verified leaf refutations.

- **`UALBF/Certificate/Core.lean`**
  Zero-Mathlib executable reflective certificate checker built strictly on Lean 4 Init primitives (binary-tree `noDivRange` and pure `natSqrt`) so shards reduce directly in the Lean 4 kernel via decide.

- **`UALBF/Certificate/Checker.lean`**
  Re-exports `UALBF/Certificate/Core.lean` and provides diagnostic failure-reporting checkers invoked by `Validator.lean` to validate emitted JSON proof trees and unconditionally reject unsound leaves.

- **`UALBF/Certificate/StreamChecker.lean`**
  Zero-Mathlib pure streaming shard state machine (`stepStream`, `runStreamCheck`) with explicit-stack $O(\text{depth})$ memory, unique-key and canonical parameter-before-children enforcement, and machine-checked soundness theorem (`runStream_sound`) proving acceptance implies `checkShardTreeWithSpecs` holds.

- **`UALBF/Certificate/Soundness.lean`**
  Proves kernel-checked soundness of `checkCert`, `checkShardedCert`, and `checkShardedStreamCert_sound`: whenever accepted for bound $B$, no quasiperfect number $N \le B$ exists (zero custom axioms, zero Lean.ofReduceBool, zero sorry).

- **`UALBF/Certificate/Bound10Cert.lean`**, **`UALBF/Certificate/Bound10CertShard0.lean`**..**`UALBF/Certificate/Bound10CertShard2.lean`**
  Pure-kernel sharded Lean 4 certificate proving `no_qpn_lt_10_10` ($\forall N < 10^{10}, \neg \text{IsQuasiperfect } N$) using only kernel decide (zero Mathlib imports in shards, zero native_decide, zero sorry).

---

## Active Proof Files Index

To ensure 100% layout coverage and prevent documentation drift, the following complete list of active Lean proof files in this sub-module are indexed and verified:

- `UALBF.lean`
- `UALBF/Attributes.lean`
- `UALBF/Basic.lean`
- `UALBF/BloomFilter.lean`
- `UALBF/Certificate/Bound10Cert.lean`
- `UALBF/Certificate/Bound10CertShard0.lean`
- `UALBF/Certificate/Bound10CertShard1.lean`
- `UALBF/Certificate/Bound10CertShard2.lean`
- `UALBF/Certificate/Checker.lean`
- `UALBF/Certificate/Core.lean`
- `UALBF/Certificate/Schema.lean`
- `UALBF/Certificate/Soundness.lean`
- `UALBF/Certificate/Soundness/Context.lean`
- `UALBF/Certificate/Soundness/LeafAbundancy.lean`
- `UALBF/Certificate/Soundness/LeafModular.lean`
- `UALBF/Certificate/Soundness/Leaves.lean`
- `UALBF/Certificate/Soundness/Tree.lean`
- `UALBF/Certificate/SoundnessTests.lean`
- `UALBF/Certificate/StreamChecker.lean`
- `UALBF/Certificate/WitnessCore.lean`
- `UALBF/Certificate/WitnessSoundness.lean`
- `UALBF/Engine/Bipartition.lean`
- `UALBF/Engine/CyclotomicGraph.lean`
- `UALBF/Engine/Mod1155Bridge.lean`
- `UALBF/Engine/Mod3Bridge.lean`
- `UALBF/Engine/Mod5Bridge.lean`
- `UALBF/Engine/Obstruction.lean`
- `UALBF/Engine/SearchMonad.lean`
- `UALBF/Engine/SearchState.lean`
- `UALBF/Engine/SieveSoundness.lean`
- `UALBF/Engine/TouchardBridge.lean`
- `UALBF/FFI.lean`
- `UALBF/FFI_generated.lean`
- `UALBF/ManifestConstants.lean`
- `UALBF/Pure/ABCConjecture.lean`
- `UALBF/Pure/Arithmetic.lean`
- `UALBF/Pure/Cyclotomic.lean`
- `UALBF/Pure/CyclotomicAlgebra.lean`
- `UALBF/Pure/DiophantinePower.lean`
- `UALBF/Pure/EulerProduct.lean`
- `UALBF/Pure/Fixed64.lean`
- `UALBF/Pure/MultiplicativeOrder.lean`
- `UALBF/Pure/ProductMinimization.lean`
- `UALBF/Pure/QuadraticObstruction.lean`
- `UALBF/Pure/RationalBounds.lean`
- `UALBF/Pure/ReflectivePrimitives.lean`
- `UALBF/Pure/ReflectivePrimitivesSoundness.lean`
- `UALBF/Pure/Zsigmondy.lean`
- `UALBF/QPN/ABCBridge.lean`
- `UALBF/QPN/AbundancyBound.lean`
- `UALBF/QPN/AnalyticalLowerBound.lean`
- `UALBF/QPN/BaselineLowerBound.lean`
- `UALBF/QPN/BasicProperties.lean`
- `UALBF/QPN/Coprime15Omega16Cert.lean`
- `UALBF/QPN/Coprime3Omega8Cert.lean`
- `UALBF/QPN/Coprime3Omega9Cert.lean`
- `UALBF/QPN/Div3Omega8Cert.lean`
- `UALBF/QPN/Div3Omega8CertAssembly.lean`
- `UALBF/QPN/Div3Omega8CertShard0.lean`
- `UALBF/QPN/Div3Omega8CertShard1.lean`
- `UALBF/QPN/Div3Omega8CertShard10.lean`
- `UALBF/QPN/Div3Omega8CertShard11.lean`
- `UALBF/QPN/Div3Omega8CertShard12.lean`
- `UALBF/QPN/Div3Omega8CertShard13.lean`
- `UALBF/QPN/Div3Omega8CertShard14.lean`
- `UALBF/QPN/Div3Omega8CertShard15.lean`
- `UALBF/QPN/Div3Omega8CertShard16.lean`
- `UALBF/QPN/Div3Omega8CertShard17.lean`
- `UALBF/QPN/Div3Omega8CertShard18.lean`
- `UALBF/QPN/Div3Omega8CertShard19.lean`
- `UALBF/QPN/Div3Omega8CertShard2.lean`
- `UALBF/QPN/Div3Omega8CertShard20.lean`
- `UALBF/QPN/Div3Omega8CertShard21.lean`
- `UALBF/QPN/Div3Omega8CertShard22.lean`
- `UALBF/QPN/Div3Omega8CertShard23.lean`
- `UALBF/QPN/Div3Omega8CertShard24.lean`
- `UALBF/QPN/Div3Omega8CertShard25.lean`
- `UALBF/QPN/Div3Omega8CertShard26.lean`
- `UALBF/QPN/Div3Omega8CertShard27.lean`
- `UALBF/QPN/Div3Omega8CertShard28.lean`
- `UALBF/QPN/Div3Omega8CertShard29.lean`
- `UALBF/QPN/Div3Omega8CertShard3.lean`
- `UALBF/QPN/Div3Omega8CertShard30.lean`
- `UALBF/QPN/Div3Omega8CertShard31.lean`
- `UALBF/QPN/Div3Omega8CertShard32.lean`
- `UALBF/QPN/Div3Omega8CertShard33.lean`
- `UALBF/QPN/Div3Omega8CertShard34.lean`
- `UALBF/QPN/Div3Omega8CertShard35.lean`
- `UALBF/QPN/Div3Omega8CertShard36.lean`
- `UALBF/QPN/Div3Omega8CertShard37.lean`
- `UALBF/QPN/Div3Omega8CertShard38.lean`
- `UALBF/QPN/Div3Omega8CertShard39.lean`
- `UALBF/QPN/Div3Omega8CertShard4.lean`
- `UALBF/QPN/Div3Omega8CertShard40.lean`
- `UALBF/QPN/Div3Omega8CertShard41.lean`
- `UALBF/QPN/Div3Omega8CertShard42.lean`
- `UALBF/QPN/Div3Omega8CertShard43.lean`
- `UALBF/QPN/Div3Omega8CertShard44.lean`
- `UALBF/QPN/Div3Omega8CertShard45.lean`
- `UALBF/QPN/Div3Omega8CertShard46.lean`
- `UALBF/QPN/Div3Omega8CertShard47.lean`
- `UALBF/QPN/Div3Omega8CertShard48.lean`
- `UALBF/QPN/Div3Omega8CertShard49.lean`
- `UALBF/QPN/Div3Omega8CertShard5.lean`
- `UALBF/QPN/Div3Omega8CertShard50.lean`
- `UALBF/QPN/Div3Omega8CertShard51.lean`
- `UALBF/QPN/Div3Omega8CertShard52.lean`
- `UALBF/QPN/Div3Omega8CertShard53.lean`
- `UALBF/QPN/Div3Omega8CertShard54.lean`
- `UALBF/QPN/Div3Omega8CertShard55.lean`
- `UALBF/QPN/Div3Omega8CertShard56.lean`
- `UALBF/QPN/Div3Omega8CertShard57.lean`
- `UALBF/QPN/Div3Omega8CertShard58.lean`
- `UALBF/QPN/Div3Omega8CertShard59.lean`
- `UALBF/QPN/Div3Omega8CertShard6.lean`
- `UALBF/QPN/Div3Omega8CertShard60.lean`
- `UALBF/QPN/Div3Omega8CertShard61.lean`
- `UALBF/QPN/Div3Omega8CertShard62.lean`
- `UALBF/QPN/Div3Omega8CertShard63.lean`
- `UALBF/QPN/Div3Omega8CertShard64.lean`
- `UALBF/QPN/Div3Omega8CertShard65.lean`
- `UALBF/QPN/Div3Omega8CertShard66.lean`
- `UALBF/QPN/Div3Omega8CertShard67.lean`
- `UALBF/QPN/Div3Omega8CertShard68.lean`
- `UALBF/QPN/Div3Omega8CertShard69.lean`
- `UALBF/QPN/Div3Omega8CertShard7.lean`
- `UALBF/QPN/Div3Omega8CertShard70.lean`
- `UALBF/QPN/Div3Omega8CertShard71.lean`
- `UALBF/QPN/Div3Omega8CertShard72.lean`
- `UALBF/QPN/Div3Omega8CertShard73.lean`
- `UALBF/QPN/Div3Omega8CertShard74.lean`
- `UALBF/QPN/Div3Omega8CertShard75.lean`
- `UALBF/QPN/Div3Omega8CertShard76.lean`
- `UALBF/QPN/Div3Omega8CertShard77.lean`
- `UALBF/QPN/Div3Omega8CertShard78.lean`
- `UALBF/QPN/Div3Omega8CertShard8.lean`
- `UALBF/QPN/Div3Omega8CertShard9.lean`
- `UALBF/QPN/Div3Omega8Core.lean`
- `UALBF/QPN/Div3Omega8Verifier.lean`
- `UALBF/QPN/HagisCohen.lean`
- `UALBF/QPN/HagisCohenCert.lean`
- `UALBF/QPN/HagisCohenCert1.lean`
- `UALBF/QPN/HagisCohenCert2.lean`
- `UALBF/QPN/HagisCohenCert3.lean`
- `UALBF/QPN/HagisCohenCert4.lean`
- `UALBF/QPN/HagisCohenCert5.lean`
- `UALBF/QPN/HagisCohenCert6.lean`
- `UALBF/QPN/HagisCohenCert7.lean`
- `UALBF/QPN/HagisCohenCert8.lean`
- `UALBF/QPN/HagisCohenCore.lean`
- `UALBF/QPN/HagisCohenVerifier.lean`
- `UALBF/QPN/LargestPrimeFactor.lean`
- `UALBF/QPN/MultiplicityBounds.lean`
- `UALBF/QPN/Obstruction.lean`
- `UALBF/QPN/PrasadSunitha.lean`
- `UALBF/QPN/ReflectiveCertCore.lean`
- `UALBF/QPN/ReflectiveCertSoundness.lean`
- `UALBF/QPN/SigmaDiophantine.lean`
- `UALBF/QPN/SigmaSmoothness139CertAssembly.lean`
- `UALBF/QPN/SigmaSmoothness139CertShard0.lean`
- `UALBF/QPN/SigmaSmoothness139CertShard1.lean`
- `UALBF/QPN/SigmaSmoothness139CertShard10.lean`
- `UALBF/QPN/SigmaSmoothness139CertShard11.lean`
- `UALBF/QPN/SigmaSmoothness139CertShard12.lean`
- `UALBF/QPN/SigmaSmoothness139CertShard13.lean`
- `UALBF/QPN/SigmaSmoothness139CertShard14.lean`
- `UALBF/QPN/SigmaSmoothness139CertShard15.lean`
- `UALBF/QPN/SigmaSmoothness139CertShard16.lean`
- `UALBF/QPN/SigmaSmoothness139CertShard17.lean`
- `UALBF/QPN/SigmaSmoothness139CertShard18.lean`
- `UALBF/QPN/SigmaSmoothness139CertShard19.lean`
- `UALBF/QPN/SigmaSmoothness139CertShard2.lean`
- `UALBF/QPN/SigmaSmoothness139CertShard20.lean`
- `UALBF/QPN/SigmaSmoothness139CertShard21.lean`
- `UALBF/QPN/SigmaSmoothness139CertShard22.lean`
- `UALBF/QPN/SigmaSmoothness139CertShard23.lean`
- `UALBF/QPN/SigmaSmoothness139CertShard24.lean`
- `UALBF/QPN/SigmaSmoothness139CertShard25.lean`
- `UALBF/QPN/SigmaSmoothness139CertShard26.lean`
- `UALBF/QPN/SigmaSmoothness139CertShard27.lean`
- `UALBF/QPN/SigmaSmoothness139CertShard28.lean`
- `UALBF/QPN/SigmaSmoothness139CertShard29.lean`
- `UALBF/QPN/SigmaSmoothness139CertShard3.lean`
- `UALBF/QPN/SigmaSmoothness139CertShard30.lean`
- `UALBF/QPN/SigmaSmoothness139CertShard31.lean`
- `UALBF/QPN/SigmaSmoothness139CertShard4.lean`
- `UALBF/QPN/SigmaSmoothness139CertShard5.lean`
- `UALBF/QPN/SigmaSmoothness139CertShard6.lean`
- `UALBF/QPN/SigmaSmoothness139CertShard7.lean`
- `UALBF/QPN/SigmaSmoothness139CertShard8.lean`
- `UALBF/QPN/SigmaSmoothness139CertShard9.lean`
- `UALBF/QPN/SigmaSmoothness139Core.lean`
- `UALBF/QPN/SigmaSmoothness139Verifier.lean`
- `UALBF/QPN/SmallestPrimeBound.lean`
- `UALBF/QPN/Smoothness97CertAssembly.lean`
- `UALBF/QPN/Smoothness97CertShard0.lean`
- `UALBF/QPN/Smoothness97CertShard1.lean`
- `UALBF/QPN/Smoothness97CertShard10.lean`
- `UALBF/QPN/Smoothness97CertShard11.lean`
- `UALBF/QPN/Smoothness97CertShard12.lean`
- `UALBF/QPN/Smoothness97CertShard13.lean`
- `UALBF/QPN/Smoothness97CertShard14.lean`
- `UALBF/QPN/Smoothness97CertShard15.lean`
- `UALBF/QPN/Smoothness97CertShard16.lean`
- `UALBF/QPN/Smoothness97CertShard17.lean`
- `UALBF/QPN/Smoothness97CertShard18.lean`
- `UALBF/QPN/Smoothness97CertShard19.lean`
- `UALBF/QPN/Smoothness97CertShard2.lean`
- `UALBF/QPN/Smoothness97CertShard20.lean`
- `UALBF/QPN/Smoothness97CertShard21.lean`
- `UALBF/QPN/Smoothness97CertShard22.lean`
- `UALBF/QPN/Smoothness97CertShard23.lean`
- `UALBF/QPN/Smoothness97CertShard24.lean`
- `UALBF/QPN/Smoothness97CertShard25.lean`
- `UALBF/QPN/Smoothness97CertShard26.lean`
- `UALBF/QPN/Smoothness97CertShard27.lean`
- `UALBF/QPN/Smoothness97CertShard28.lean`
- `UALBF/QPN/Smoothness97CertShard29.lean`
- `UALBF/QPN/Smoothness97CertShard3.lean`
- `UALBF/QPN/Smoothness97CertShard30.lean`
- `UALBF/QPN/Smoothness97CertShard31.lean`
- `UALBF/QPN/Smoothness97CertShard32.lean`
- `UALBF/QPN/Smoothness97CertShard33.lean`
- `UALBF/QPN/Smoothness97CertShard34.lean`
- `UALBF/QPN/Smoothness97CertShard35.lean`
- `UALBF/QPN/Smoothness97CertShard36.lean`
- `UALBF/QPN/Smoothness97CertShard37.lean`
- `UALBF/QPN/Smoothness97CertShard38.lean`
- `UALBF/QPN/Smoothness97CertShard39.lean`
- `UALBF/QPN/Smoothness97CertShard4.lean`
- `UALBF/QPN/Smoothness97CertShard40.lean`
- `UALBF/QPN/Smoothness97CertShard41.lean`
- `UALBF/QPN/Smoothness97CertShard42.lean`
- `UALBF/QPN/Smoothness97CertShard43.lean`
- `UALBF/QPN/Smoothness97CertShard44.lean`
- `UALBF/QPN/Smoothness97CertShard45.lean`
- `UALBF/QPN/Smoothness97CertShard46.lean`
- `UALBF/QPN/Smoothness97CertShard47.lean`
- `UALBF/QPN/Smoothness97CertShard48.lean`
- `UALBF/QPN/Smoothness97CertShard49.lean`
- `UALBF/QPN/Smoothness97CertShard5.lean`
- `UALBF/QPN/Smoothness97CertShard50.lean`
- `UALBF/QPN/Smoothness97CertShard6.lean`
- `UALBF/QPN/Smoothness97CertShard7.lean`
- `UALBF/QPN/Smoothness97CertShard8.lean`
- `UALBF/QPN/Smoothness97CertShard9.lean`
- `UALBF/QPN/SmoothnessBound.lean`
- `UALBF/QPN/SmoothnessStraddleCore.lean`
- `UALBF/QPN/SmoothnessStraddleVerifier.lean`
- `UALBF/QPN/TouchardQPN.lean`
- `UALBF/QPN/Valuation.lean`
- `UALBF/QPN/ValuationObstruction.lean`
- `UALBF/QPN/ValuationOrderCert.lean`
- `UALBF/QPN/ValuationOrderCore.lean`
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
- `lakefile.lean`

