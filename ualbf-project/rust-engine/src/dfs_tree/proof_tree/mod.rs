mod builder;
mod bundle;
mod leaves;
mod math;
mod state;

use crate::types::{Uint, UintExt};
use serde::{Deserialize, Serialize};

/// Maximum supported in-memory monolithic bound for `--emit-proof-tree` (10^18).
pub const PROOF_TREE_MAX_BOUND: u128 = 1_000_000_000_000_000_000;

/// Maximum supported log10 bound for sharded `--emit-proof-tree-bundle` (10^45).
pub const PROOF_TREE_BUNDLE_MAX_LOG10: u32 = 45;

/// Default skeleton split depth before transitioning to independent shards.
pub const DEFAULT_SHARD_DEPTH: usize = 2;

/// Default adaptive node budget per shard before splitting into a sub-skeleton shard.
pub const DEFAULT_MAX_SHARD_NODES: u64 = 200_000;

/// Default adaptive serialized JSON byte budget per shard (32 MiB).
pub const DEFAULT_MAX_SHARD_BYTES: u64 = 32 * 1024 * 1024;

/// Default split depth step when a hot shard exceeds its node or byte budget.
pub const DEFAULT_ADAPTIVE_SPLIT_DEPTH_STEP: usize = 2;

/// Upper threshold below which Lean 4 `Core.isPrimeWithWitness` allows trial division
/// without an explicit Pocklington/BLS primality certificate (`1026^2 = 1_052_676`).
pub const TRIAL_DIV_PRIME_THRESHOLD: u64 = 1026 * 1026;

/// Upper threshold for suffix root `z` below which Lean 4 `Core.sigmaSquareWithWitness`
/// allows direct `sigmaNat (z^2)` without an explicit `FactorizationWitness`.
pub const TRIAL_DIV_SUFFIX_THRESHOLD: u64 = 1026;

/// Adaptive sharding budget configuration controlling node-count and serialized
/// byte-size ceilings per shard before splitting hot subtrees into nested sub-skeletons.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct AdaptiveShardConfig {
    pub initial_shard_depth: usize,
    pub max_shard_nodes: u64,
    pub max_shard_bytes: u64,
    pub split_depth_step: usize,
}

impl Default for AdaptiveShardConfig {
    fn default() -> Self {
        Self {
            initial_shard_depth: DEFAULT_SHARD_DEPTH,
            max_shard_nodes: DEFAULT_MAX_SHARD_NODES,
            max_shard_bytes: DEFAULT_MAX_SHARD_BYTES,
            split_depth_step: DEFAULT_ADAPTIVE_SPLIT_DEPTH_STEP,
        }
    }
}

/// Maximum supported `Uint` bound for sharded `--emit-proof-tree-bundle` (10^45).
pub fn proof_tree_bundle_max_bound() -> Uint {
    Uint::from_u32(10).pow(PROOF_TREE_BUNDLE_MAX_LOG10)
}

/// Structured errors returned during bounded or sharded proof-tree emission.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProofTreeError {
    Interrupted {
        nodes_visited: u64,
        leaves_pruned: u64,
    },
    ShardBudgetExceeded {
        nodes_visited: u64,
        estimated_bytes: u64,
    },
    ArithmeticOverflow {
        context: &'static str,
    },
    IoError {
        message: String,
    },
}

impl std::fmt::Display for ProofTreeError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Interrupted {
                nodes_visited,
                leaves_pruned,
            } => write!(
                f,
                "proof-tree emission interrupted by signal (nodes_visited={}, leaves_pruned={})",
                nodes_visited, leaves_pruned
            ),
            Self::ShardBudgetExceeded {
                nodes_visited,
                estimated_bytes,
            } => write!(
                f,
                "shard budget exceeded (nodes_visited={}, estimated_bytes={})",
                nodes_visited, estimated_bytes
            ),
            Self::ArithmeticOverflow { context } => {
                write!(
                    f,
                    "U512 arithmetic overflow during proof-tree emission ({})",
                    context
                )
            }
            Self::IoError { message } => {
                write!(f, "I/O error during proof-tree emission: {}", message)
            }
        }
    }
}

impl std::error::Error for ProofTreeError {}

#[cfg(test)]
pub use bundle::emit_sharded_proof_tree_bundle;
#[allow(unused_imports)]
pub use bundle::{
    build_adaptive_shard_unit, build_initial_skeleton_shards, compute_shard_levels,
    emit_adaptive_sharded_proof_tree_bundle, emit_bounded_proof_tree,
    emit_bounded_proof_tree_checked, AdaptiveShardOutcome, InitialSkeletonResult,
    ShardedBundleSummary,
};
#[allow(unused_imports)]
pub use leaves::{build_factorization_witness_if_needed, build_primality_cert_if_needed};
#[allow(unused_imports)]
pub use state::CertBranchState;

#[cfg(test)]
#[allow(unused_imports)]
pub(super) use builder::cert_bipartition_leaf_reason;
#[allow(unused_imports)]
pub(super) use builder::{
    build_proof_tree_node, build_skeleton_node, cert_bipartition_leaf_reason_with_state,
    PendingShard,
};
#[allow(unused_imports)]
pub(super) use leaves::{count_leaf_eliminated_branches, ProofTreeBuildCtx};
#[allow(unused_imports)]
pub(super) use math::{
    cert_check_single_prime_quadratic, cert_check_two_prime_terminal,
    cert_dynamic_next_prime_upper_bound, cert_find_abundancy_tail_kmax,
    cert_find_bad_mod8_prime_factor, cert_is_prime, cert_next_odd,
    cert_no_single_prime_square_solution, cert_sigma_nat_u128, cert_sigma_prime_pow,
    cert_uint_iroot4, cert_uint_isqrt,
};
