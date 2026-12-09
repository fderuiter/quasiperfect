mod builder;
mod bundle;
mod leaves;
mod math;
mod state;

use crate::types::{Uint, UintExt};

/// Maximum supported in-memory monolithic bound for `--emit-proof-tree` (10^18).
pub const PROOF_TREE_MAX_BOUND: u128 = 1_000_000_000_000_000_000;

/// Maximum supported log10 bound for sharded `--emit-proof-tree-bundle` (10^45).
pub const PROOF_TREE_BUNDLE_MAX_LOG10: u32 = 45;

/// Default skeleton split depth before transitioning to independent shards.
pub const DEFAULT_SHARD_DEPTH: usize = 2;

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

#[allow(unused_imports)]
pub use bundle::{
    emit_bounded_proof_tree, emit_bounded_proof_tree_checked, emit_sharded_proof_tree_bundle,
    ShardedBundleSummary,
};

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
    cert_check_single_prime_quadratic, cert_check_three_prime_terminal,
    cert_check_two_prime_terminal, cert_dynamic_next_prime_upper_bound,
    cert_find_abundancy_tail_kmax, cert_find_bad_mod8_prime_factor, cert_is_prime, cert_next_odd,
    cert_no_single_prime_square_solution, cert_sigma_nat_u128, cert_sigma_prime_pow,
    cert_uint_iroot4, cert_uint_isqrt,
};
#[allow(unused_imports)]
pub(super) use state::CertBranchState;
