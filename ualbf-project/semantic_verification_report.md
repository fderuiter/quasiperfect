# Semantic Verification Report

This report explicitly links implemented Rust functions to their corresponding Lean 4 theorem proofs.

## 1. Pruning Starvation Logic
- **Lean Theorem:** `abundancy_starvation` and `is_starved_bound` in `lean4-proofs/UALBF/QPN/AbundancyBound.lean`
- **Lean FFI:** `ualbf_check_starvation_kill` in `lean4-proofs/UALBF/FFI.lean`
- **Rust Implementation:** `check_starvation_kill` in `rust-engine/src/pruning_dispatch.rs`

## 2. Fixed-Point Scaling Logic
- **Lean Theorem:** `scaleBoundCeil_conservative` in `lean4-proofs/UALBF/Pure/Fixed64.lean` (Provides the mathematical bridge proving that fixed-point integer rounding acts as a conservative upper bound for abstract rational multipliers)
- **Lean FFI:** `ualbf_static_suffix_bound_w0` and `ualbf_static_suffix_bound_w1` in `lean4-proofs/UALBF/FFI.lean`
- **Runtime Gateway Function:** `get_static_suffix_bound` in `rust-engine/src/lean_ffi.rs`

## 3. Epistemological Memory Boundary
- **Lean FFI:** `ualbf_compute_sigma` and `ualbf_cyclotomic_eval_pub` in `lean4-proofs/UALBF/FFI.lean`
- **Rust Implementation:** `compute_sigma_checked` and `cyclotomic_eval` in `rust-engine/src/lean_ffi.rs`
- **Data Integrity:** Fail-closed Lean 4 FFI boundary with build-time symbol auditing and zero silent fallback loops on verified builds.

## 4. Abbott-Aull Mod-5 Obstruction
- **Lean Theorem:** `rust_sieve_soundness_mod_5` in `lean4-proofs/UALBF/Engine/SieveSoundness.lean` and `ualbf_check_mod_5_soundness_ffi` in `lean4-proofs/UALBF/Engine/Mod5Bridge.lean`
- **Rust Implementation:** `check_mod_5` in `rust-engine/src/lean_ffi.rs` via `Mod5Obstruction` in `rust-engine/src/obstruction.rs`

## 5. Mod-3 Partitioned Sieve & Coprime-3 Reachability
- **Lean Theorem:** `rust_sieve_soundness_mod_3` in `lean4-proofs/UALBF/Engine/SieveSoundness.lean`, `ualbf_check_mod_3_soundness_ffi`, `qpn_coprime_3_sigma_mod_3`, and `coprime_3_reachability_soundness` in `lean4-proofs/UALBF/Engine/Mod3Bridge.lean`
- **Verus Specification:** Implemented as a component in the `ModularSieve` framework.
- **Rust Implementation:** `check_mod_3` in `rust-engine/src/lean_ffi.rs` via `get_component_static_rejection` in `rust-engine/src/obstruction.rs` and `can_reach_sigma_div_by_3` in `rust-engine/src/dfs_tree.rs`

