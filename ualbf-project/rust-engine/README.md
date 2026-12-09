# UALBF Computational Engine (Rust)

A high-performance algorithmic engine for analyzing odd quasiperfect numbers and executing exact mathematical ray-casting over massive prefixes using the Unified Algebraic-Lattice Bipartition Framework (UALBF).

This tool leverages state-of-the-art computational number theory, including Legendre-Cattaneo Sieving, Pollard's Rho Factorization, Miller-Rabin Primality Testing, and the Tonelli-Shanks algorithm across composite moduli. 

> [!WARNING]
> **Coverage is incomplete.** The engine is an engineering prototype. Although `bounds_manifest.json` configures dynamic defaults (`sieve_limit = 0` and `max_exponent = 0`, derived in `src/sieve.rs` from `prefix_stop_threshold` and the target bound) and legacy CDG forced-cascade pruning has been removed, several pruning bounds still only account for components in the engine's finite list, and the exact ray-casting stage (Phase 4) has not established exhaustive coverage. A run that finds no quasiperfect number does not establish a lower bound on N.

> [!NOTE]
> **Recent Optimization**: The engine has been structurally upgraded to utilize **lock-free parallel execution via Rayon** across all initialization phases. Previous single-threaded bottlenecks have been completely eliminated, ensuring the engine optimally saturates all CPU cores from the first evaluation log.

## 🚀 Architecture and execution flow

The execution is strictly broken into four major analytical phases. Each phase is built on zero-cost abstractions and massively parallel iterators.

```mermaid
graph TD
    A[Start UALBF Engine] --> B[Phase 1: Legendre-Cattaneo Sieve]
    
    subgraph Phase 1
        B --> C{"Check σ(p²ᵉ)"}
        C -- "Has prime factor 5 or 7 mod 8" --> D[Prune Prime Power]
        C -- "Valid" --> E[Keep in Valid Components]
    end
    
    E --> F[Phase 2: Dynamic Prefix DFS]
    
    subgraph Phase 2
        F --> G[Multiply Components to build Prefix n_L]
        G --> H{"n_L >= Threshold?"}
        H -- No --> G
        H -- Yes --> I[Phase 4: Exact Ray Casting]
    end
    
    subgraph Phase 4
        I --> J[Compute Roots via Tonelli-Shanks]
        J --> L[Iterate c in 0..c_max]
        L --> M{"Passes Fast Modulo Sieve?"}
        M -- No --> L
        M -- Yes --> N{"σ Condition Met?"}
        N -- No --> L
        N -- Yes --> O{"Miller-Rabin Test"}
        O -- No --> L
        O -- Yes --> P(((QUASIPERFECT NUMBER FOUND)))
    end
```

### Phase 1: Legendre-Cattaneo Global Sieve (`src/sieve.rs`)
The engine initiates by building a space of mathematically viable "Prime Powers". It dynamically parallelizes prime enumeration and evaluation. By evaluating properties related to the sum of divisors ($\sigma$), we instantly prune factors whose $\sigma(p^{2e})$ contains prime factors congruent to 5 or 7 modulo 8. This radically drops the search space using deep algebraic invariants.

### Phase 2: Dynamic Prefix DFS Construction (`src/dfs_tree/mod.rs`)
Using the surviving components from Phase 1, we execute a lock-free Depth-First Search array to dynamically construct mathematical "Prefixes" ($n_l$). We halt recursion when our prefix combination surpasses a predefined upper bound target. Threads branch sub-trees autonomously, eliminating global stack contention and yielding `Prefix` objects containing $n_l$ and $\sigma$ values $s_l$.

> **Complete Recursive Proof-Tree Search (#565).** For certified exhaustion runs (via the emit-proof-tree CLI flag, supporting bounds up to $10^{18}$), the engine uses a complete-by-construction recursive search in `src/dfs_tree/proof_tree/mod.rs` that does **not** depend on `SIEVE_LIMIT`, `MAX_EXPONENT`, `phase1_global_annihilation_sieve_with_trace`, or `phase4_exact_ray_casting`. At every node it derives dynamic next-prime upper bounds from the abundancy deficit and remaining magnitude budget (via `CertTreeNode` min-prime splits and `CertLeafReason` asymptotic tail bounds), splits prime powers into unbounded even exponents ($p \nmid N$, $p^{2e} \parallel N$, and $p^{2e+2} \mid N$ bounded by $p/(p-1)$), and refutes 1-to-2-prime terminal branches via exact quadratic discriminant and divisor-sum checks. Every emitted proof tree is independently checked by the Lean 4 certificate checker (`verify_cert.py` in proof-tree mode) with zero sorrys and zero extra axioms, emitting exhaustive scope and completion metadata in `SearchEvent`. Truncated runs (configured with finite `sieve_limit` or `max_exponent`) remain non-exhaustive.

### Phase 3: Exact Valuation Sieve & Ray-Casting Preparations (`src/main.rs`)
We take the generated Prefix structures and stream them across all available system cores using `rayon`, locking-in high-performance exact ray-casting bounds for each mathematical branch concurrently.

### Phase 4: Exact Ray Casting (`src/raycast/mod.rs`)
Here is where the dense mathematical magic happens. We evaluate a "free" prime power completion target $n_r = z^2$.
By recognizing that quasiperfect numbers satisfy $\sigma(N) = 2N + 1$, we formulate a composite congruence condition for $z^2 \pmod{s_l}$. 
- We compute the modular inverse to find the target congruence $x_l \equiv -(2n_l)^{-1} \pmod{s_l}$.
- We execute a **Composite Tonelli-Shanks** orchestrator over $s_l$:
  1. Complete factorizations of $s_l$ using **Pollard's rho**.
  2. Map roots to true primes via **Tonelli-Shanks**.
  3. Lift prime properties to prime-power constraints via **Hensel's Lemma**.
  4. Aggregate geometric permutations using the **Chinese Remainder Theorem** (`solve_crt`).
- For viable roots $z$, we implement an $O(1)$ modulo exact valuation sieve dynamically filtering out mathematical illegal valuations.
- Surviving $z$ inputs recursively trigger a **Miller-Rabin Primality Test** to verify mathematically unassailable quasiperfect numbers!

## 📦 Mathematics Implementation

The unified math module (`src/math/` re-exported via `src/math_utils.rs` and `src/residue.rs`) is built for rigorous handling of giant integers:
- **`src/math/modular.rs`**: Modular arithmetic operations including `modpow_u256`, `pow_mod_u128`, `solve_crt` (CRT solvers), `tonelli_shanks`, and `hensels_lift`.
- **`src/math/factorization.rs`**: Robust integer factorization (`pollard_rho_brent_u256`, `quick_factor_u256`) and primality tests (`verified_is_prime`).
- **`src/math/sigma.rs`**: Cached divisor sum evaluation (`sigma_cached`).
- **`src/math/residue.rs`**: Modular residue pre-filters (`is_valid_mod_8`).
- **`src/math/tests/`**: Comprehensive topic-scoped test coverage for all unified mathematical sub-modules.

## 🚦 Testing and Integrity Validation

To guarantee computational accuracy without falsely pruning valid components, we have embedded rigorous test modules directly alongside the source implementation (`#[cfg(test)]`).

- **Mathematical Proofs (math_utils tests)**: Validates foundational properties including inverse bounds, Chinese Remainder Theorem permutations, composite modular arithmetic, and edge-case primality verification.
- **Parallel Iteration Invariants (sieve tests)**: Ensures phase 1 multithreaded architecture successfully purges invalid sigma configurations $5, 7 \pmod 8$ without leaking data races.
- **Tree Pruning Bounds (dfs_tree tests)**: Ensures Phase 2 subtree generation accurately terminates branch evaluation at bounds threshold.
- ** Valuation Checks (raycast tests)**: Validates static subset prime generation for sequence illegality.

To execute the test suite, run:
```bash
cargo test
```

### macOS Local Testing & Platform Verification

Because the automated macOS CI runner has been deprecated to save resources and avoid environment drift issues, **any development involving macOS-specific components or Apple frameworks must be tested locally on macOS hardware before submitting code.**

#### Manual Verification Steps on macOS:
1. **Compile and run local tests:**
   ```bash
   cargo test --release
   ```

## 🛠️ Usage

To execute the computational framework natively:

```bash
# Ensure the Rust toolchain is installed
curl --proto '=https' --tlsv1.2 -sSf https://sh.rustup.rs | sh

# Compile and execute the engine natively scaling across cores
# (`signing` is enabled by default for Ed25519 exhaustion certificates;
# pass --signing-key-path <path> / UALBF_SIGNING_KEY_PATH for persistent keys
# or --allow-ephemeral-signing-key for local testing)
cargo run --release --features signing -- --allow-ephemeral-signing-key
```

To run a minimal unsigned development build without the signing feature, pass the Cargo no-default-features flag together with the skip-cert flag (or set `UALBF_SKIP_CERT` to `1`):

```bash
# Unsigned development run (skips certificate generation and exits with code 0)
cargo run --release --no-default-features -- --skip-cert
```

If the signing feature is disabled and neither `UALBF_SKIP_CERT`, custom search bounds, nor worker mode is active, the engine fails fast at startup with exit code 2 and prints instructions to rebuild with default features or opt out of certificate signing.

## ⚖️ Logical Safeguards
Strictly ensures all roots derived computationally are validated via intrinsic structural invariant checks (Miller-Rabin verification before claiming topological discoveries) to prevent infinite loops and false positives present in classical iterative sieves.

---

## Active Source Files Index

To ensure 100% layout coverage and prevent documentation drift, the following complete list of active Rust source and build configuration files in this sub-module are indexed and verified:

- `build.rs`
- `build/bounds.rs`
- `build/c_ir.rs`
- `build/lean.rs`
- `build/link.rs`
- `src/backbone.rs`
- `src/biguint_verify.rs`
- `src/biguint_verify_tests.rs`
- `src/cert_modes.rs`
- `src/certificate.rs`
- `src/checkpoint.rs`
- `src/cli.rs`
- `src/dfs_tree/bounds.rs`
- `src/dfs_tree/eval.rs`
- `src/dfs_tree/lean_callbacks.rs`
- `src/dfs_tree/lean_cert.rs`
- `src/dfs_tree/mod.rs`
- `src/dfs_tree/omega_cert/bundle_io.rs`
- `src/dfs_tree/omega_cert/config.rs`
- `src/dfs_tree/omega_cert/lean_render.rs`
- `src/dfs_tree/omega_cert/mod.rs`
- `src/dfs_tree/omega_cert/model.rs`
- `src/dfs_tree/omega_cert/prime_table.rs`
- `src/dfs_tree/omega_cert/search.rs`
- `src/dfs_tree/omega_cert/sharding.rs`
- `src/dfs_tree/omega_cert/verifier.rs`
- `src/dfs_tree/proof_tree/builder.rs`
- `src/dfs_tree/proof_tree/bundle.rs`
- `src/dfs_tree/proof_tree/leaves.rs`
- `src/dfs_tree/proof_tree/math.rs`
- `src/dfs_tree/proof_tree/mod.rs`
- `src/dfs_tree/proof_tree/state.rs`
- `src/dfs_tree/tests/active_mask_dfs.rs`
- `src/dfs_tree/tests/bounds_ffi.rs`
- `src/dfs_tree/tests/candidate_and_raycast.rs`
- `src/dfs_tree/tests/context_stack.rs`
- `src/dfs_tree/tests/evaluation_e2e.rs`
- `src/dfs_tree/tests/mod.rs`
- `src/dfs_tree/tests/offset_suffix_bounds.rs`
- `src/dfs_tree/tests/omega_render_io.rs`
- `src/dfs_tree/tests/omega_search_sharding.rs`
- `src/dfs_tree/tests/omega_verifier.rs`
- `src/dfs_tree/tests/proof_tree.rs`
- `src/dfs_tree/tests/pruning_and_reachability.rs`
- `src/dfs_tree/tests/pruning_rules_euler.rs`
- `src/dfs_tree/tests/touchard_and_bounds.rs`
- `src/dfs_tree/tests/trace_gating.rs`
- `src/distributed/artifacts.rs`
- `src/distributed/batching.rs`
- `src/distributed/checkpoint.rs`
- `src/distributed/controller.rs`
- `src/distributed/mod.rs`
- `src/distributed/protocol.rs`
- `src/distributed/status_http.rs`
- `src/distributed/tests/artifact_promotion.rs`
- `src/distributed/tests/checkpoint.rs`
- `src/distributed/tests/checkpoint_coalescing.rs`
- `src/distributed/tests/controller_dispatch.rs`
- `src/distributed/tests/drain_shutdown.rs`
- `src/distributed/tests/framing.rs`
- `src/distributed/tests/handshake_and_trace.rs`
- `src/distributed/tests/mod.rs`
- `src/distributed/tests/multi_slot_and_wait.rs`
- `src/distributed/tests/sidecar.rs`
- `src/distributed/tests/status_http.rs`
- `src/distributed/tests/work_units.rs`
- `src/distributed/tests/worker_reconnect.rs`
- `src/distributed/tests/worker_shutdown.rs`
- `src/distributed/tests/worker_streaming.rs`
- `src/distributed/work_units.rs`
- `src/distributed/worker.rs`
- `src/distributed_sidecar.rs`
- `src/events.rs`
- `src/ffi_boundary.rs`
- `src/ffi_generated.rs`
- `src/lattice.rs`
- `src/lean_ffi.rs`
- `src/lean_ffi_tests.rs`
- `src/main.rs`
- `src/main_tests.rs`
- `src/manifest_constants.rs`
- `src/math/factorization.rs`
- `src/math/mod.rs`
- `src/math/modular.rs`
- `src/math/residue.rs`
- `src/math/sigma.rs`
- `src/math/tests/crt_and_tonelli.rs`
- `src/math/tests/mod.rs`
- `src/math/tests/modular_arithmetic.rs`
- `src/math/tests/primality_and_factorization.rs`
- `src/math/tests/proptests.rs`
- `src/math_utils.rs`
- `src/obstruction.rs`
- `src/orchestration/bootstrap.rs`
- `src/orchestration/certificate_emit.rs`
- `src/orchestration/init_config.rs`
- `src/orchestration/mod.rs`
- `src/orchestration/modes.rs`
- `src/orchestration/reporter.rs`
- `src/orchestration/tests.rs`
- `src/policy/mod.rs`
- `src/policy/parse.rs`
- `src/policy/tests/bounds_and_modes.rs`
- `src/policy/tests/cli_and_env.rs`
- `src/policy/tests/json_config.rs`
- `src/policy/tests/mod.rs`
- `src/policy/tests/validation_rules.rs`
- `src/policy/validate.rs`
- `src/profile.rs`
- `src/proof_tree_io.rs`
- `src/pruning_dispatch.rs`
- `src/pruning_dispatch_tests.rs`
- `src/raycast/exact.rs`
- `src/raycast/mod.rs`
- `src/raycast/stride_sieve.rs`
- `src/raycast/tests/candidate_verification.rs`
- `src/raycast/tests/math_and_witness.rs`
- `src/raycast/tests/mod.rs`
- `src/raycast/tests/prime_stride_sieve.rs`
- `src/raycast/tests/sieve_and_raycast.rs`
- `src/residue.rs`
- `src/schema_generated.rs`
- `src/sidecar_resolver.rs`
- `src/sidecar_resolver_tests.rs`
- `src/sieve.rs`
- `src/sieve_tests.rs`
- `src/standalone.rs`
- `src/standalone_tests/checkpoint_resume.rs`
- `src/standalone_tests/durability_and_errors.rs`
- `src/standalone_tests/mod.rs`
- `src/standalone_tests/sidecar_and_retries.rs`
- `src/startup.rs`
- `src/state.rs`
- `src/trace.rs`
- `src/trace_tests.rs`
- `src/types.rs`
- `src/universal_bounds.rs`
- `src/worker_receipt.rs`
- `tests/build_script_tests.rs`
- `ualbf-macros/src/lib.rs`

