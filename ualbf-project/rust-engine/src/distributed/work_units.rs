use crate::types::{PrimePower, Uint, UintExt};

use super::protocol::RangeWorkUnit;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct WorkUnitExpansionState {
    pub(super) n_l: Uint,
    pub(super) s_l: Uint,
    pub(super) last_idx: usize,
    pub(super) factors: Vec<u64>,
}

/// Converts a set of prime-factor boundary paths into a complete, contiguous
/// sequence of `RangeWorkUnit` intervals (`[] -> p_0 -> p_1 -> ... -> []`).
pub(super) fn build_range_work_units(
    partition: crate::obstruction::Mod3Partition,
    mut paths: Vec<Vec<u64>>,
) -> Vec<RangeWorkUnit> {
    paths.sort();
    paths.dedup();

    let mut ranges = Vec::new();
    if paths.is_empty() {
        ranges.push(RangeWorkUnit {
            partition,
            start_bound: vec![],
            end_bound: vec![],
        });
    } else {
        ranges.push(RangeWorkUnit {
            partition,
            start_bound: vec![],
            end_bound: paths[0].clone(),
        });
        for i in 0..paths.len() - 1 {
            ranges.push(RangeWorkUnit {
                partition,
                start_bound: paths[i].clone(),
                end_bound: paths[i + 1].clone(),
            });
        }
        ranges.push(RangeWorkUnit {
            partition,
            start_bound: paths.last().unwrap().clone(),
            end_bound: vec![],
        });
    }
    ranges
}

pub fn generate_work_units(
    components: &[PrimePower],
    target_bound: &Uint,
    depth_limit: usize,
    partition: crate::obstruction::Mod3Partition,
) -> Vec<RangeWorkUnit> {
    let mut paths: Vec<Vec<u64>> = Vec::new();
    for (i, comp) in components.iter().enumerate() {
        if partition == crate::obstruction::Mod3Partition::DivisibleBy3 && comp.p != 3 {
            continue;
        }
        if partition == crate::obstruction::Mod3Partition::CoprimeTo3 && comp.p == 3 {
            continue;
        }
        let mut curr = WorkUnitExpansionState {
            n_l: comp.val,
            s_l: comp.sigma,
            last_idx: i + 1,
            factors: vec![comp.p],
        };
        expand_work_units(
            &mut curr,
            components,
            target_bound,
            depth_limit,
            0,
            &mut paths,
        );
    }

    build_range_work_units(partition, paths)
}

/// Checks primality for recursive work-unit prime boundary generation.
pub(super) fn is_small_odd_prime(n: u64) -> bool {
    if n < 2 || n.is_multiple_of(2) {
        return n == 2;
    }
    let mut d = 3u64;
    while d.saturating_mul(d) <= n {
        if n.is_multiple_of(d) {
            return false;
        }
        d += 2;
    }
    true
}

/// Recursively expands prime-factor prefix paths for complete subtree partitioning
/// without depending on a finite pre-sieved `components` array.
pub(super) fn expand_recursive_subtree_paths(
    prefix: &mut Vec<u64>,
    prefix_prod: Uint,
    min_next_prime: u64,
    target_bound: &Uint,
    depth_limit: usize,
    max_branch_primes: usize,
    paths: &mut Vec<Vec<u64>>,
) {
    if prefix_prod > *target_bound {
        return;
    }
    if prefix.len() > depth_limit {
        paths.push(prefix.clone());
        return;
    }
    let mut emitted = 0usize;
    let mut p = if min_next_prime <= 3 {
        3
    } else if min_next_prime.is_multiple_of(2) {
        min_next_prime + 1
    } else {
        min_next_prime
    };
    while emitted < max_branch_primes {
        if is_small_odd_prime(p) {
            let p_sq = Uint::from_u64(p) * Uint::from_u64(p);
            match prefix_prod.checked_mul(p_sq) {
                Some(next_prod) if next_prod <= *target_bound => {
                    prefix.push(p);
                    expand_recursive_subtree_paths(
                        prefix,
                        next_prod,
                        p + 2,
                        target_bound,
                        depth_limit,
                        max_branch_primes,
                        paths,
                    );
                    prefix.pop();
                    emitted += 1;
                }
                _ => break,
            }
        }
        match p.checked_add(2) {
            Some(next_p) => p = next_p,
            None => break,
        }
    }
}

/// Generates a complete, continuous partition of recursive search subtrees
/// (`[] -> p_0 -> p_1 -> ... -> []`) for `partition` directly from the dynamic
/// prime-square magnitude budget, without slicing a finite `components` array.
pub fn generate_recursive_work_units(
    target_bound: &Uint,
    depth_limit: usize,
    partition: crate::obstruction::Mod3Partition,
) -> Vec<RangeWorkUnit> {
    const MAX_BRANCH_PRIMES: usize = 32;
    let mut paths: Vec<Vec<u64>> = Vec::new();

    match partition {
        crate::obstruction::Mod3Partition::DivisibleBy3 => {
            let nine = Uint::from_u64(9);
            if nine <= *target_bound {
                let mut prefix = vec![3u64];
                expand_recursive_subtree_paths(
                    &mut prefix,
                    nine,
                    5,
                    target_bound,
                    depth_limit,
                    MAX_BRANCH_PRIMES,
                    &mut paths,
                );
            }
        }
        crate::obstruction::Mod3Partition::CoprimeTo3 => {
            let mut prefix = Vec::new();
            expand_recursive_subtree_paths(
                &mut prefix,
                Uint::one(),
                5,
                target_bound,
                depth_limit,
                MAX_BRANCH_PRIMES,
                &mut paths,
            );
        }
    }

    build_range_work_units(partition, paths)
}

pub(super) fn expand_work_units(
    curr: &mut WorkUnitExpansionState,
    components: &[PrimePower],
    target_bound: &Uint,
    depth_limit: usize,
    depth: usize,
    paths: &mut Vec<Vec<u64>>,
) {
    if curr.n_l > *target_bound {
        return;
    }
    if depth >= depth_limit {
        paths.push(curr.factors.clone());
        return;
    }

    let saved_n_l = curr.n_l;
    let saved_s_l = curr.s_l;
    let saved_last_idx = curr.last_idx;
    let saved_factors_len = curr.factors.len();

    for i in saved_last_idx..components.len() {
        let comp = &components[i];
        if !curr.factors.contains(&comp.p) {
            if let Some(next_n_l) = saved_n_l.checked_mul(comp.val) {
                if next_n_l <= *target_bound {
                    if let Some(next_s_l) = saved_s_l.checked_mul(comp.sigma) {
                        curr.n_l = next_n_l;
                        curr.s_l = next_s_l;
                        curr.last_idx = i + 1;
                        curr.factors.push(comp.p);

                        expand_work_units(
                            curr,
                            components,
                            target_bound,
                            depth_limit,
                            depth + 1,
                            paths,
                        );

                        curr.n_l = saved_n_l;
                        curr.s_l = saved_s_l;
                        curr.last_idx = saved_last_idx;
                        curr.factors.truncate(saved_factors_len);
                    }
                }
            }
        }
    }
}
