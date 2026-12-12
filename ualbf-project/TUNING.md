# Structured Performance Profiles — Tuning Guide

The UALBF Engine allows researchers to modify search parameters dynamically using a runtime `profile.json` configuration file. On initial execution, if `profile.json` is missing, the engine automatically auto-instantiates `profile.json` from `rust-engine/profile.json.template` (or writes pretty-printed default JSON if no template exists). This prevents manual setup steps and enables easy hardware benchmarking without changing mathematically verified bounds.

## Profile Configuration Format

The engine expects a `profile.json` file in the execution directory with the following structure:

```json
{
  "pollard_rho_batch_size": 128,
  "active_prime_slots": 64,
  "engine_telemetry_interval_ms": 1000,
  "dashboard_telemetry_interval_ms": 250
}
```

### Parameter Details

- **pollard_rho_batch_size**
  - **Description**: The number of polynomial iterations ($f(x) = x^2 + 1$) performed before applying the GCD step in the Pollard-rho fallback factorization logic.
  - **Tuning Strategy**: For modern processors with deep instruction pipelines, larger batch sizes (e.g., 256 or 512) increase throughput by amortizing the cost of the GCD check. For very large factors or on low-cache systems, smaller sizes (e.g., 64) might prove more responsive.

- **active_prime_slots**
  - **Description**: Determines the number of lock-free telemetry slots available for worker threads to report their currently processing roots.
  - **Tuning Strategy**: Set this value to be greater than or equal to the number of physical CPU cores on the execution machine. For a 128-core system, a value of `128` or `256` guarantees thread visibility without telemetry contention.

- **engine_telemetry_interval_ms**
  - **Description**: The minimum elapsed time (in milliseconds) before the core search loops (`sieve` and `dfs_tree`) output progress trace logs.
  - **Tuning Strategy**: Lowering this value (e.g., `100` ms) provides higher fidelity logs at a slight cost to I/O processing bandwidth. For high-throughput production runs, this value can be safely raised to `5000` or `10000` to silence logs and minimize CPU interrupts.

- **dashboard_telemetry_interval_ms**
  - **Description**: The update frequency for the curses GUI dashboard interface.
  - **Tuning Strategy**: Decreasing the interval leads to smoother UI frame rates (e.g., `50` ms yields 20 FPS). However, updating too frequently steals rendering cycles from the main Python thread. `250` ms is recommended for standard monitoring.

### Mathematical Bounds and Parameter Configurations

In addition to user-tunable performance configurations, the engine depends on verified mathematical limits defined in `bounds_manifest.json`:

- **omega_bounds.prasad_sunitha.proof_bound**
  - **Description**: The mathematical lower bound on the number of prime factors of quasiperfect numbers proven by Prasad & Sunitha.

- **omega_bounds.prasad_sunitha.engine_justified_gap**
  - **Description**: The gap between the Prasad-Sunitha proved bound and the engine's capability.

- **omega_bounds.div_5_coprime_3.proof_bound**
  - **Description**: The mathematical lower bound on the number of prime factors of quasiperfect numbers divisible by 5 but coprime to 3 (Hagis & Cohen 1982).

- **omega_bounds.div_5_coprime_3.engine_justified_gap**
  - **Description**: The gap between the div_5_coprime_3 proved bound and the engine's capability.

- **omega_bounds.hagis1982.proof_bound**
  - **Description**: The baseline minimum number of prime factors proven by Hagis (1982).

- **omega_bounds.hagis1982.engine_justified_gap**
  - **Description**: The gap between the Hagis baseline bound and the engine.

- **search_bounds.target_max_log10.value**
  - **Description**: Upper log10 bound constraint for candidate searches.

- **search_bounds.sieve_limit.value**
  - **Description**: Sieve limit size used to find small prime factors during preprocessing.

- **search_bounds.max_exponent.value**
  - **Description**: Maximum allowable prime exponent checked during factor search.

- **search_bounds.prefix_stop_threshold.value**
  - **Description**: The numeric value threshold at which the prefix search stops checking deeper branches.

- **search_bounds.target_min_log10.value**
  - **Description**: Lower log10 bound constraint for candidate searches.

- **search_bounds.pollard_rho.iteration_limit**
  - **Description**: Maximum number of iteration steps performed by the Pollard-rho fallback algorithm.

- **search_bounds.pollard_rho.batch_size**
  - **Description**: Batch size for checking GCDs during Pollard-rho factorization.

- **search_bounds.raycast.chunk_size**
  - **Description**: Retained legacy manifest constant preserved for FFI and proof-manifest compatibility; GPU offloading has been removed and this value no longer triggers GPU execution.

- **search_bounds.prime_split_threshold.value**
  - **Description**: The prime split threshold parameter used to decouple mathematical proofs of infinite tail products from hardcoded static prime threshold values.

- **search_bounds.trial_division_limit.value**
  - **Description**: Trial division search limit used when attempting small prime factor discovery during search branch expansion.

- **euler_ceiling.num**
  - **Description**: Numerator of the Euler ceiling quotient bound for the gcd(N, 15) = 1 partition.

- **euler_ceiling.den**
  - **Description**: Denominator of the Euler ceiling quotient bound for the gcd(N, 15) = 1 partition.

- **euler_ceiling.div_5_coprime_3.num**
  - **Description**: Numerator of the Euler ceiling quotient bound for the 3 ∤ N and 5 | N partition.

- **euler_ceiling.div_5_coprime_3.den**
  - **Description**: Denominator of the Euler ceiling quotient bound for the 3 ∤ N and 5 | N partition.

- **euler_ceiling.div_3.num**
  - **Description**: Numerator of the Euler ceiling quotient bound for the 3 | N partition.

- **euler_ceiling.div_3.den**
  - **Description**: Denominator of the Euler ceiling quotient bound for the 3 | N partition.

- **euler_ceiling.div_33.num**
  - **Description**: Numerator of the Euler ceiling quotient bound for the 33 | N sub-partition.

- **euler_ceiling.div_33.den**
  - **Description**: Denominator of the Euler ceiling quotient bound for the 33 | N sub-partition.

- **euler_ceiling.coprime_105.num**
  - **Description**: Numerator of the Euler ceiling quotient bound for the gcd(N, 105) = 1 sub-partition.

- **euler_ceiling.coprime_105.den**
  - **Description**: Denominator of the Euler ceiling quotient bound for the gcd(N, 105) = 1 sub-partition.

- **euler_ceiling.coprime_3_div_19.num**
  - **Description**: Numerator of the Euler ceiling quotient bound for the 3 ∤ N and 19 | N sub-partition.

- **euler_ceiling.coprime_3_div_19.den**
  - **Description**: Denominator of the Euler ceiling quotient bound for the 3 ∤ N and 19 | N sub-partition.

- **overflow_threshold.num**
  - **Description**: Numerator of the overflow safety threshold ratio.

- **overflow_threshold.den**
  - **Description**: Denominator of the overflow safety threshold ratio.

- **prime_factor_list**
  - **Description**: Array of pre-loaded small prime numbers used during sieving operations.

- **static_suffix_bounds**
  - **Description**: Array of static limits mapping factors to their pre-calculated mathematical suffixes.

- **static_suffix_bounds_offset**
  - **Description**: 2D table of offset-indexed static Q64.64 suffix abundancy bounds for odd primes below `prime_split_threshold` (61), enabling unconditional pure-mode starvation pruning when the minimum remaining suffix prime is at least `oddPrime(offset)`.

- **conjectural_bounds.active**
  - **Description**: Flag to enable or disable the use of conjectural bounds (e.g. from the ABC Conjecture) during target search.

- **conjectural_bounds.target_max_log10_ceiling**
  - **Description**: The maximum upper log10 bound ceiling applied when conjectural bounds are active.

- **touchard_mod_24.modulus**
  - **Description**: The modulus used for checking Touchard congruence.

- **touchard_mod_24.residues**
  - **Description**: The valid mod-24 residue set for quasiperfect numbers.

- **crt_obstruction.moduli**
  - **Description**: The list of moduli used during Chinese Remainder Theorem (CRT) obstruction checks.

- **crt_obstruction.modulus_product**
  - **Description**: The product of the CRT moduli, defining the period of the obstruction pattern.

- **lattice_precision_tolerance**
  - **Description**: Precision tolerance threshold for floating point and lattice-based computations in the engine.

- **lattice_target_penalty_base**
  - **Description**: Base scaling penalty factor for target matrix columns in dynamic lattice reduction.

- **verified_bounds.milestones**
  - **Description**: Staged sharded proof-tree verification milestones (e.g., Hagis and Cohen 1982 and Alekseyev 2026) recording target log10 bounds, verification status, and bundle/root SHA-256 digests once verified.

## Auto-Instantiation & Fallback Defaults

When `load_profile()` executes, configuration files are managed automatically:

1. **Existing File**: If `profile.json` exists on disk, the engine loads it directly without modifying or overwriting its contents.
2. **Template Copy**: If `profile.json` does not exist, the engine checks for `rust-engine/profile.json.template` in the execution directory and copies it to `profile.json` before loading.
3. **Default Auto-Generation**: If `rust-engine/profile.json.template` is absent, the engine serializes `PerformanceProfile` default parameters into pretty-printed JSON and writes it to `profile.json`.
4. **Corrupt File / Write Error**: If `profile.json` is corrupt or unwritable, the engine logs a warning and falls back gracefully to in-memory safe defaults without modifying disk contents:
- pollard_rho_batch_size: 128
- active_prime_slots: 64
- engine_telemetry_interval_ms: 1000
- dashboard_telemetry_interval_ms: 250
