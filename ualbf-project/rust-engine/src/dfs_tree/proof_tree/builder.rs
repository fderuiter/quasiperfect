use super::leaves::{try_close_as_leaf, ProofTreeBuildCtx};
use super::math::{
    cert_bipartition_leaf_reason, cert_dynamic_next_prime_upper_bound, cert_is_prime,
    cert_next_odd, cert_uint_isqrt,
};
use super::state::CertBranchState;
use super::ProofTreeError;
use crate::proof_tree_io::{CertBipartitionChild, CertLeafReason, CertMinPrimeChild, CertTreeNode};
use crate::types::{Uint, UintExt};

pub(in crate::dfs_tree) struct PendingShard {
    pub(in crate::dfs_tree) shard_id: String,
    pub(in crate::dfs_tree) rel_file: String,
    pub(in crate::dfs_tree) state: CertBranchState,
}

enum BranchingMode<'a> {
    Monolithic,
    Skeleton {
        depth: usize,
        shard_depth: usize,
        next_shard_idx: &'a mut usize,
        pending_shards: &'a mut Vec<PendingShard>,
    },
}

impl<'a> BranchingMode<'a> {
    fn descend(&mut self) -> BranchingMode<'_> {
        match self {
            BranchingMode::Monolithic => BranchingMode::Monolithic,
            BranchingMode::Skeleton {
                depth,
                shard_depth,
                next_shard_idx,
                pending_shards,
            } => BranchingMode::Skeleton {
                depth: *depth + 1,
                shard_depth: *shard_depth,
                next_shard_idx,
                pending_shards,
            },
        }
    }
}

fn build_node(
    state: &CertBranchState,
    bound: Uint,
    mode: &mut BranchingMode<'_>,
    ctx: &mut ProofTreeBuildCtx<'_>,
) -> Result<CertTreeNode, ProofTreeError> {
    ctx.record_visit()?;

    if let Some(reason) = try_close_as_leaf(state, bound, ctx)? {
        ctx.record_leaf();
        return Ok(CertTreeNode::Leaf { reason });
    }

    if let BranchingMode::Skeleton {
        depth,
        shard_depth,
        next_shard_idx,
        pending_shards,
    } = mode
    {
        if *depth >= *shard_depth {
            let shard_id = format!("shard_{:06}", **next_shard_idx);
            **next_shard_idx += 1;
            let rel_file = format!("shards/{}.json", shard_id);
            pending_shards.push(PendingShard {
                shard_id: shard_id.clone(),
                rel_file,
                state: state.clone(),
            });
            return Ok(CertTreeNode::ShardRef { shard_id });
        }
    }

    // 7. Resolve pending higher prime-power divisibility constraints `p^(2e) | N`
    //    (handles unbounded even exponents 2e = 2, 4, 6, 8, 10, ... without any max_exponent cap).
    if let Some(&(p, k)) = state.higher_divs.first() {
        let e = k / 2;
        let exact_state = state.with_exact(p, e)?;
        let higher_state = state.with_higher(p, e)?;
        ctx.record_visit()?;
        ctx.record_leaf();
        ctx.record_eliminated_branches(1);
        let exact = build_node(&exact_state, bound, &mut mode.descend(), ctx)?;
        let higher = build_node(&higher_state, bound, &mut mode.descend(), ctx)?;
        return Ok(CertTreeNode::SplitPrimePower {
            p,
            e,
            not_div: Box::new(CertTreeNode::Leaf {
                reason: CertLeafReason::TargetBound,
            }),
            exact: Box::new(exact),
            higher: Box::new(higher),
        });
    }

    // 8. Dynamic next-prime upper bound split (`SplitMinPrime`) when the abundancy + magnitude
    //    budget bounds the smallest remaining prime factor to a compact window `[m, p_max]`.
    if let Some(p_max) = cert_dynamic_next_prime_upper_bound(state, bound, 48) {
        let m = cert_next_odd(state.min_prime);
        let no_more_reason =
            cert_bipartition_leaf_reason(1, state.prefix_prod, state.sigma_prefix)?;
        ctx.record_visit()?;
        ctx.record_leaf();
        ctx.record_eliminated_branches(1);
        let no_more = CertTreeNode::Leaf {
            reason: no_more_reason,
        };

        let mut children = Vec::new();
        let mut p = m;
        while p <= p_max {
            ctx.tick()?;
            if cert_is_prime(p) && !state.has_exact_prime(p) && !state.has_excluded(p) {
                let child_state = state.with_min_prime_choice(p);
                let tree = build_node(&child_state, bound, &mut mode.descend(), ctx)?;
                children.push(CertMinPrimeChild { p, tree });
            }
            match p.checked_add(2) {
                Some(np) => p = np,
                None => break,
            }
        }

        let tail_state = state.with_min_prime(p_max.saturating_add(1));
        let tail = build_node(&tail_state, bound, &mut mode.descend(), ctx)?;
        return Ok(CertTreeNode::SplitMinPrime {
            p_max,
            no_more: Box::new(no_more),
            children,
            tail: Box::new(tail),
        });
    }

    // 9. Otherwise, split on the smallest unassigned odd prime `p >= min_prime`
    //    using `SplitPrimePower` (`not_div`, `exact p^2 || N`, `higher p^4 | N`),
    //    advancing `min_prime` monotonically across all three subtrees.
    let z_max_u = cert_uint_isqrt(bound / state.prefix_prod);
    let mut cand = cert_next_odd(state.min_prime);
    let mut split_prime = None;
    let mut iter = 0u64;
    while Uint::from_u64(cand) <= z_max_u {
        iter += 1;
        if (iter & 0x3FF) == 0 {
            ctx.tick()?;
        }
        if cert_is_prime(cand) && !state.has_exact_prime(cand) && !state.has_excluded(cand) {
            split_prime = Some(cand);
            break;
        }
        match cand.checked_add(2) {
            Some(next_cand) => cand = next_cand,
            None => break,
        }
    }

    if let Some(p) = split_prime {
        let not_div = build_node(&state.with_excluded(p), bound, &mut mode.descend(), ctx)?;
        let exact_state = state.with_exact(p, 1)?;
        let higher_state = state.with_higher(p, 1)?;
        let exact = build_node(&exact_state, bound, &mut mode.descend(), ctx)?;
        let higher = build_node(&higher_state, bound, &mut mode.descend(), ctx)?;
        return Ok(CertTreeNode::SplitPrimePower {
            p,
            e: 1,
            not_div: Box::new(not_div),
            exact: Box::new(exact),
            higher: Box::new(higher),
        });
    }

    // 10. Fallback exhaustive coprime prefix-suffix bipartition (only for tiny `z_max`).
    let z_max = z_max_u
        .try_as_u64()
        .ok_or(ProofTreeError::ArithmeticOverflow {
            context: "bipartition z_max u64",
        })?;
    let mut children = Vec::new();
    let mut z = 1u64;
    while z <= z_max {
        ctx.check_cancelled()?;
        let admissible = state.exact_vals.iter().all(|&(p, _)| !z.is_multiple_of(p))
            && state.excluded.iter().all(|&p| !z.is_multiple_of(p));
        if admissible {
            let reason = cert_bipartition_leaf_reason(z, state.prefix_prod, state.sigma_prefix)?;
            ctx.record_visit()?;
            ctx.record_leaf();
            ctx.record_eliminated_branches(1);
            children.push(CertBipartitionChild {
                z,
                tree: CertTreeNode::Leaf { reason },
            });
        }
        match z.checked_add(2) {
            Some(next_z) => z = next_z,
            None => break,
        }
    }

    Ok(CertTreeNode::SplitBipartition { z_max, children })
}

pub(in crate::dfs_tree) fn build_proof_tree_node(
    state: &CertBranchState,
    bound: Uint,
    ctx: &mut ProofTreeBuildCtx<'_>,
) -> Result<CertTreeNode, ProofTreeError> {
    build_node(state, bound, &mut BranchingMode::Monolithic, ctx)
}

pub(in crate::dfs_tree) fn build_skeleton_node(
    state: &CertBranchState,
    bound: Uint,
    depth: usize,
    shard_depth: usize,
    next_shard_idx: &mut usize,
    pending_shards: &mut Vec<PendingShard>,
    ctx: &mut ProofTreeBuildCtx<'_>,
) -> Result<CertTreeNode, ProofTreeError> {
    let mut mode = BranchingMode::Skeleton {
        depth,
        shard_depth,
        next_shard_idx,
        pending_shards,
    };
    build_node(state, bound, &mut mode, ctx)
}
