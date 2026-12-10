pub mod bounds;
pub mod eval;
pub mod lean_callbacks;
pub mod lean_cert;
pub mod omega_cert;
pub mod proof_tree;

pub use bounds::{init_bounds, DfsTelemetry};
pub use eval::{
    explore_prefix_with_shutdown, resolve_lazy_factors, ExploreParams, LazyFactorError,
};
pub use lean_cert::emit_lean_sharded_cert;
pub use omega_cert::{
    emit_omega_sharded_cert, OmegaCertError, OmegaSearchConfig, DEFAULT_OMEGA_MAX_SHARD_NODES,
    DEFAULT_OMEGA_SHARD_DEPTH, MAX_SUPPORTED_OMEGA, OMEGA_CHECKPOINT_DIR_NAME,
};
pub use proof_tree::{
    build_adaptive_shard_unit, build_initial_skeleton_shards, compute_shard_levels,
    emit_adaptive_sharded_proof_tree_bundle, emit_bounded_proof_tree_checked,
    proof_tree_bundle_max_bound, AdaptiveShardConfig, AdaptiveShardOutcome, CertBranchState,
    ProofTreeError, ShardedBundleSummary, DEFAULT_ADAPTIVE_SPLIT_DEPTH_STEP,
    DEFAULT_MAX_SHARD_BYTES, DEFAULT_MAX_SHARD_NODES, DEFAULT_SHARD_DEPTH,
    PROOF_TREE_BUNDLE_MAX_LOG10, PROOF_TREE_MAX_BOUND,
};

#[cfg(test)]
mod tests;
