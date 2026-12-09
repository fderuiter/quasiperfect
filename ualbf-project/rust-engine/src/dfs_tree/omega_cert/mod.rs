//! Exhaustive `3 ∣ N, ω(N) ≤ k` (default `k = 7`, refuting `3 ∣ N, ω(N) = 7` to establish
//! `ω(N) ≥ 8`) and `gcd(N, 3) = 1, ω(N) ≤ k` certificate generator emitting:
//! - Mathlib-free sharded Lean 4 certificate modules (`Div3Omega8CertShard*.lean` +
//!   `Div3Omega8Cert.lean`, or `<Prefix>Shard*.lean` + `<Prefix>.lean`) compatible with
//!   `UALBF.QPN.HagisCohenCore` and `UALBF.QPN.HagisCohenVerifier` (zero TCB expansion,
//!   zero `sorry`, zero `native_decide`).
//! - A deterministic SHA-256-indexed proof-tree bundle (`manifest.json` + `shards/*.json`)
//!   following the `--emit-proof-tree-bundle` / `Bound10CertShard*.lean` sharding architecture.

mod bundle_io;
mod config;
mod lean_render;
mod model;
mod prime_table;
mod search;
mod sharding;
mod verifier;

/// Upper bound of `isPrimeCheck` in `UALBF/QPN/HagisCohenCore.lean` (`1026 * 1026`).
pub const CATTANEO_PRIME_CHECK_BOUND: u64 = 1026 * 1026;

/// Upper bound below which `isComposite` in `UALBF/QPN/HagisCohenCore.lean` is exact (`773^2 - 1`).
/// `hasDivTree n 7 5` tests divisors `5, 7, 11, 13, ..., 767, 769`.
pub const EXACT_IS_COMPOSITE_MAX: u64 = 773 * 773 - 1;

/// Default maximum AST node budget per emitted Lean 4 shard module so every shard
/// passes deterministic Lean 4 kernel reduction without memory blowup.
pub const DEFAULT_OMEGA_MAX_SHARD_NODES: usize = 64;

/// Default skeleton split depth before transitioning to independent parallel shards.
pub const DEFAULT_OMEGA_SHARD_DEPTH: usize = 2;

/// Default maximum recursion depth inside `build_omega_cert_inner`.
pub const DEFAULT_OMEGA_MAX_RECURSION_DEPTH: usize = 96;

/// Default maximum recursion depth at which nested Rayon work-stealing spawns parallel tasks.
pub const DEFAULT_OMEGA_PARALLEL_MAX_DEPTH: usize = 12;

/// Default minimum child-list width for spawning parallel iterators inside `build_omega_cert_inner`.
pub const DEFAULT_OMEGA_PARALLEL_MIN_BRANCH_WIDTH: usize = 2;

/// Subdirectory under `out_dir` storing incremental frontier checkpoints for resume.
pub const OMEGA_CHECKPOINT_DIR_NAME: &str = ".omega_checkpoints";

/// Maximum supported `omega_max` for CLI validation.
pub const MAX_SUPPORTED_OMEGA: usize = 15;

pub use bundle_io::emit_omega_sharded_cert;
#[allow(unused_imports)]
pub use config::{
    OmegaBundleManifest, OmegaCertError, OmegaCertSummary, OmegaSearchConfig,
    OmegaShardManifestEntry,
};
#[allow(unused_imports)]
pub use lean_render::infer_omega_lean_namespace;
#[allow(unused_imports)]
pub use model::{
    l_den_of, l_num_of, u_den_of, u_num_of, AbundancyState, BranchChild, CertBTree, EntryFactors,
    ExpWitness, MultilinearLift, OmegaCert, OmegaEntry, P5ExceptionVal, P6Witness,
};
#[allow(unused_imports)]
pub use prime_table::OmegaPrimeTable;
#[allow(unused_imports)]
pub use search::build_omega_cert;
#[allow(unused_imports)]
pub use sharding::SolvedSubCert;
#[allow(unused_imports)]
pub use verifier::{
    all_fixed, check_div6, check_exp_wit, check_p5_fast, has_div_tree, has_prime, is_abundant_nat,
    is_composite, is_prime_check, is_small_comp, is_small_comp_wheel, sigma_mod_list, sigma_pp,
    sigma_pp_mod, update_entry, verify_cert,
};

#[cfg(test)]
#[allow(unused_imports)]
pub(super) use bundle_io::{
    emit_omega_sharded_cert_with_stats, write_frontier_checkpoint, EmitOmegaStats,
};

#[cfg(test)]
#[allow(unused_imports)]
pub(super) use lean_render::{
    render_omega_assembly_module, render_omega_shard_module, write_nat_safe,
};
#[cfg(test)]
#[allow(unused_imports)]
pub(super) use search::{classify_branch_step, BranchDecision};
#[cfg(test)]
#[allow(unused_imports)]
pub(super) use sharding::{
    assign_uniform_fuels, build_skeleton, pack_into_shards, push_pending_leaf, skeleton_fuel,
    split_oversized_skeleton, PendingSubCert, SkeletonTree,
};
#[cfg(test)]
#[allow(unused_imports)]
pub(super) use verifier::p5_pmin_cap;
