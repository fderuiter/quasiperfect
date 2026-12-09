#[allow(unused_imports)]
use super::bounds::*;
#[allow(unused_imports)]
use super::eval::*;
#[allow(unused_imports)]
use super::lean_callbacks::*;
#[allow(unused_imports)]
use super::proof_tree::*;
use super::*;
use crate::schema_generated::Prefix;
use crate::types::{Int, PrimePower, Uint, UintExt};
use std::collections::HashMap;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::Arc;

// -----------------------------------------------------------------------
// Test helpers
// -----------------------------------------------------------------------

pub(super) fn make_prime_power(p: u64, val: u64, sigma: u64) -> PrimePower {
    PrimePower {
        p,
        two_e: 2,
        val: Uint::from_u64(val),
        sigma: Uint::from_u64(sigma),
        sigma_factors: vec![],
        needs_rho: vec![],
        abundance_fp: ((sigma as u128) << 64) / (val as u128).max(1),
    }
}

pub(super) fn make_prefix(n_l: u64, s_l: u64, last_idx: usize) -> Prefix {
    Prefix {
        n_l: Uint::from_u64(n_l),
        s_l: Uint::from_u64(s_l),
        last_idx,
        factors: vec![],
        sigma_factors: vec![],
        sigma_factors_u64: vec![],
        active_mask: crate::state::BitSet::new(),
        sigma_mod24: (s_l % 24) as u32,
        sigma_mod72: (s_l % 72) as u8,
        sigma_mod5: (s_l % 5) as u8,
        special_factor_parity: 0,
        euler_num: Uint::one(),
        euler_den: Uint::one(),
        euler_overflowed: false,
    }
}

pub(super) fn make_active_primes() -> Arc<[AtomicU64]> {
    std::iter::repeat_with(|| AtomicU64::new(0))
        .take(crate::profile::get_profile().active_prime_slots)
        .collect::<Arc<[AtomicU64]>>()
}

pub(super) fn make_lazy_cache(len: usize) -> crate::backbone::LazyFactorCache {
    let mut v = Vec::with_capacity(len);
    for _ in 0..len {
        let lock: std::sync::OnceLock<Result<Vec<Uint>, LazyFactorError>> =
            std::sync::OnceLock::new();
        // Pre-populate: needs_rho is empty so no FFI needed
        let _ = lock.set(Ok(vec![]));
        v.push(lock);
    }
    Arc::new(v)
}

// Construct a DfsContext with:
//   - `curr` pointing to a local Prefix
//   - `components` slice
//   - sensible defaults for all counters and optional fields
//
// The body closure receives a raw u64 pointer (as expected by the extern "C" functions).
// After each extern C call returns, the caller reads back state by re-dereferencing
// the same pointer. This avoids aliasing between a safe mutable reference and raw pointer.
//
// Usage: `with_dfs_ctx!(curr=..., ..., |ptr| { ... unsafe { (*ptr as *const DfsContext).curr ... } })`
macro_rules! with_dfs_ctx {
    (
        curr = $curr:expr,
        components = $comps:expr,
        target_bound = $tb:expr,
        max_idx_3 = $mi3:expr,
        max_idx_5 = $mi5:expr,
        saved_states = $ss:expr,
        $body:expr
    ) => {
        with_dfs_ctx!(
            curr = $curr,
            components = $comps,
            target_bound = $tb,
            max_idx_3 = $mi3,
            max_idx_5 = $mi5,
            saved_states = $ss,
            partition = crate::obstruction::Mod3Partition::DivisibleBy3,
            $body
        )
    };
    (
        curr = $curr:expr,
        components = $comps:expr,
        target_bound = $tb:expr,
        max_idx_3 = $mi3:expr,
        max_idx_5 = $mi5:expr,
        saved_states = $ss:expr,
        partition = $part:expr,
        $body:expr
    ) => {{
        crate::lean_ffi::initialize_lean_runtime();
        let count = AtomicUsize::new(0);
        let pruned_count = AtomicUsize::new(0);
        let abundance_pruned = AtomicUsize::new(0);
        let completed_weight_scaled = AtomicUsize::new(0);
        let math_interruptions = AtomicUsize::new(0);
        let boundary_pruned = AtomicUsize::new(0);
        let active_primes = make_active_primes();
        let sigma_cache: crate::math_utils::SigmaCache = HashMap::new();
        let stop_threshold = Uint::from_u128(u128::MAX);
        let target_min = Uint::from_u64(1);
        let lazy_cache = make_lazy_cache($comps.len());
        let backbone = crate::backbone::SearchBackbone::new($comps, &lazy_cache);
        let suffix_abundance: Vec<u128> = vec![3u128 << 64; 129];
        let illegal_valuations: Vec<(crate::types::Int, crate::types::Int)> = vec![];

        let undo_stride = $curr.active_mask.len();
        let mut ctx = DfsContext {
            start_bound: None,
            end_bound: None,
            curr: &mut $curr,
            components: $comps,
            stop_threshold: &stop_threshold,
            target_min: &target_min,
            target_bound: &$tb,
            illegal_valuations: &illegal_valuations,
            suffix_abundance: &suffix_abundance,
            count: &count,
            pruned_count: &pruned_count,
            abundance_pruned: &abundance_pruned,
            boundary_pruned: &boundary_pruned,
            completed_weight_scaled: &completed_weight_scaled,
            math_interruptions: &math_interruptions,
            total_weight_scaled: 1000,
            active_primes: &active_primes,
            sigma_cache: &sigma_cache,
            reporter: None,
            max_idx_3: $mi3,
            max_idx_5: $mi5,
            lazy_cache: &lazy_cache,
            backbone: &backbone,
            saved_states: $ss,
            undo_slab: vec![0u64; 64 * undo_stride],
            undo_stride,
            dyn_min_factors: 7,
            should_explore_memo: false,
            trace_tx: None,
            trace_sink: None,
            work_unit_id: 0,
            step_counter: std::sync::atomic::AtomicU64::new(0),
            shutdown_flag: None,
            partition: $part,
        };

        // Pass the raw pointer only; the closure reads state back through the same pointer.
        let ctx_ptr = &mut ctx as *mut DfsContext as u64;
        $body(ctx_ptr)
    }};
}

/// Read a field from the DfsContext via DfsContextRef (for use after extern C calls).
pub(super) fn ctx_n_l(ptr: u64) -> Uint {
    DfsContextRef::from_handle(ptr)
        .expect("valid DfsContext handle")
        .n_l()
}
pub(super) fn ctx_s_l(ptr: u64) -> Uint {
    DfsContextRef::from_handle(ptr)
        .expect("valid DfsContext handle")
        .s_l()
}
pub(super) fn ctx_last_idx(ptr: u64) -> usize {
    DfsContextRef::from_handle(ptr)
        .expect("valid DfsContext handle")
        .last_idx()
}
pub(super) fn ctx_factors(ptr: u64) -> Vec<u64> {
    DfsContextRef::from_handle(ptr)
        .expect("valid DfsContext handle")
        .factors()
        .to_vec()
}
pub(super) fn ctx_saved_states_len(ptr: u64) -> usize {
    DfsContextRef::from_handle(ptr)
        .expect("valid DfsContext handle")
        .saved_states_len()
}

pub(super) fn run_try_push_with_fresh_lazy_cache(
    comp: PrimePower,
) -> (bool, usize, Uint, Uint, usize) {
    crate::lean_ffi::initialize_lean_runtime();
    let mut curr = make_prefix(1, 1, 0);
    let comps = vec![comp];
    let tb = Uint::from_u128(u128::MAX);
    let lazy_cache: crate::backbone::LazyFactorCache = Arc::new(vec![std::sync::OnceLock::new()]);
    let backbone = crate::backbone::SearchBackbone::new(&comps, &lazy_cache);
    let count = AtomicUsize::new(0);
    let pruned_count = AtomicUsize::new(0);
    let abundance_pruned = AtomicUsize::new(0);
    let boundary_pruned = AtomicUsize::new(0);
    let completed_weight_scaled = AtomicUsize::new(0);
    let math_interruptions = AtomicUsize::new(0);
    let active_primes = make_active_primes();
    let sigma_cache: crate::math_utils::SigmaCache = HashMap::new();
    let stop_threshold = Uint::from_u128(u128::MAX);
    let target_min = Uint::from_u64(1);
    let suffix_abundance: Vec<u128> = vec![3u128 << 64; 129];
    let illegal_valuations: Vec<(crate::types::Int, crate::types::Int)> = vec![];

    let undo_stride = curr.active_mask.len();
    let mut dfs_ctx = DfsContext {
        start_bound: None,
        end_bound: None,
        curr: &mut curr,
        components: &comps,
        stop_threshold: &stop_threshold,
        target_min: &target_min,
        target_bound: &tb,
        illegal_valuations: &illegal_valuations,
        suffix_abundance: &suffix_abundance,
        count: &count,
        pruned_count: &pruned_count,
        abundance_pruned: &abundance_pruned,
        boundary_pruned: &boundary_pruned,
        completed_weight_scaled: &completed_weight_scaled,
        math_interruptions: &math_interruptions,
        total_weight_scaled: 1000,
        active_primes: &active_primes,
        sigma_cache: &sigma_cache,
        reporter: None,
        max_idx_3: 0,
        max_idx_5: 0,
        lazy_cache: &lazy_cache,
        backbone: &backbone,
        partition: crate::obstruction::Mod3Partition::CoprimeTo3,
        saved_states: vec![],
        undo_slab: vec![0u64; 64 * undo_stride],
        undo_stride,
        dyn_min_factors: 7,
        should_explore_memo: false,
        trace_tx: None,
        trace_sink: None,
        work_unit_id: 0,
        step_counter: std::sync::atomic::AtomicU64::new(0),
        shutdown_flag: None,
    };

    let ptr = &mut dfs_ctx as *mut DfsContext as u64;
    let pushed = __rust_dfs_try_push(ptr, 0);
    (
        pushed,
        math_interruptions.load(Ordering::Relaxed),
        dfs_ctx.curr.n_l,
        dfs_ctx.curr.s_l,
        dfs_ctx.saved_states.len(),
    )
}

pub(super) fn make_test_prime_power(p: u64, two_e: u32) -> PrimePower {
    let mut val = 1u128;
    for _ in 0..two_e {
        val = val.saturating_mul(p as u128);
    }
    let mut sigma = 0u128;
    let mut current_pow = 1u128;
    for _ in 0..=two_e {
        sigma = sigma.saturating_add(current_pow);
        current_pow = current_pow.saturating_mul(p as u128);
    }
    let abundance_fp = (sigma << 64).checked_div(val).unwrap_or(1u128 << 64);
    PrimePower {
        p,
        two_e,
        val: Uint::from_u128(val),
        sigma: Uint::from_u128(sigma),
        sigma_factors: vec![],
        needs_rho: vec![],
        abundance_fp,
    }
}

pub(super) fn build_small_standalone_components() -> Vec<PrimePower> {
    let target_bound = Uint::from_u32(10).pow(43);
    let mut comps = crate::sieve::phase1_global_annihilation_sieve(
        100,
        2,
        target_bound,
        crate::obstruction::Mod3Partition::DivisibleBy3,
    )
    .components;
    comps.sort_by_key(|c| std::cmp::Reverse(c.abundance_fp));
    comps
}

pub(super) struct TempTestDir(std::path::PathBuf);
impl TempTestDir {
    pub(super) fn new(prefix: &str) -> Self {
        static COUNTER: AtomicU64 = AtomicU64::new(0);
        let id = COUNTER.fetch_add(1, Ordering::Relaxed);
        let path =
            std::env::temp_dir().join(format!("ualbf_{}_{}_{}", prefix, std::process::id(), id));
        let _ = std::fs::remove_dir_all(&path);
        std::fs::create_dir_all(&path).expect("create temp test dir");
        Self(path)
    }
    pub(super) fn path(&self) -> &std::path::Path {
        &self.0
    }
}
impl Drop for TempTestDir {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.0);
    }
}

pub(super) fn collect_tree_stats(
    node: &crate::proof_tree_io::CertTreeNode,
    max_exp_by_prime: &mut std::collections::HashMap<u64, u32>,
    saw_abundancy_tail: &mut bool,
    saw_split_min_prime: &mut bool,
) {
    use crate::proof_tree_io::{CertLeafReason, CertTreeNode};
    match node {
        CertTreeNode::Leaf { reason } => {
            if matches!(reason, CertLeafReason::AbundancyTailBound { .. }) {
                *saw_abundancy_tail = true;
            }
        }
        CertTreeNode::SplitPrimePower {
            p,
            e,
            not_div,
            exact,
            higher,
        } => {
            let entry = max_exp_by_prime.entry(*p).or_insert(0);
            if *e > *entry {
                *entry = *e;
            }
            collect_tree_stats(
                not_div,
                max_exp_by_prime,
                saw_abundancy_tail,
                saw_split_min_prime,
            );
            collect_tree_stats(
                exact,
                max_exp_by_prime,
                saw_abundancy_tail,
                saw_split_min_prime,
            );
            collect_tree_stats(
                higher,
                max_exp_by_prime,
                saw_abundancy_tail,
                saw_split_min_prime,
            );
        }
        CertTreeNode::SplitMinPrime {
            no_more,
            children,
            tail,
            ..
        } => {
            *saw_split_min_prime = true;
            collect_tree_stats(
                no_more,
                max_exp_by_prime,
                saw_abundancy_tail,
                saw_split_min_prime,
            );
            for child in children {
                collect_tree_stats(
                    &child.tree,
                    max_exp_by_prime,
                    saw_abundancy_tail,
                    saw_split_min_prime,
                );
            }
            collect_tree_stats(
                tail,
                max_exp_by_prime,
                saw_abundancy_tail,
                saw_split_min_prime,
            );
        }
        CertTreeNode::SplitBipartition { children, .. } => {
            for child in children {
                collect_tree_stats(
                    &child.tree,
                    max_exp_by_prime,
                    saw_abundancy_tail,
                    saw_split_min_prime,
                );
            }
        }
        CertTreeNode::BranchNextPrime {
            no_more,
            children,
            tail,
            ..
        } => {
            collect_tree_stats(
                no_more,
                max_exp_by_prime,
                saw_abundancy_tail,
                saw_split_min_prime,
            );
            for child in children {
                collect_tree_stats(
                    &child.tree,
                    max_exp_by_prime,
                    saw_abundancy_tail,
                    saw_split_min_prime,
                );
            }
            collect_tree_stats(
                tail,
                max_exp_by_prime,
                saw_abundancy_tail,
                saw_split_min_prime,
            );
        }
        CertTreeNode::ShardRef { .. } => {}
    }
}

pub(super) fn make_sigma_conflict_fixture() -> Vec<PrimePower> {
    // Primes with known forward-sigma and reverse-sigma conflicts:
    // - 3^2:  sigma = 13            (forward conflict with 13)
    // - 5^2:  sigma = 31            (forward conflict with 31)
    // - 7^2:  sigma = 57 = 3 * 19   (reverse conflict with 3; forward conflict with 19)
    // - 11^2: sigma = 133 = 7 * 19  (forward conflict with 7, 19)
    // - 13^2: sigma = 183 = 3 * 61  (forward/reverse conflict with 3)
    // - 17^2: sigma = 307           (compatible with 3, 5, 11)
    // - 19^2: sigma = 381 = 3 * 127 (reverse conflict with 3, 7, 11)
    // - 23^2: sigma = 553 = 7 * 79  (forward conflict with 7)
    // - 29^2: sigma = 871 = 13 * 67 (forward conflict with 13)
    // - 31^2: sigma = 993 = 3 * 331 (reverse conflict with 3, 5)
    let specs: &[(u64, u64, u64, &[u64])] = &[
        (3, 9, 13, &[13]),
        (5, 25, 31, &[31]),
        (7, 49, 57, &[3, 19]),
        (11, 121, 133, &[7, 19]),
        (13, 169, 183, &[3, 61]),
        (17, 289, 307, &[307]),
        (19, 361, 381, &[3, 127]),
        (23, 529, 553, &[7, 79]),
        (29, 841, 871, &[13, 67]),
        (31, 961, 993, &[3, 331]),
    ];
    specs
        .iter()
        .map(|&(p, val, sigma, s_factors)| {
            let val_u = Uint::from_u64(val);
            let sigma_u = Uint::from_u64(sigma);
            let shifted = sigma_u << 64;
            let div_res: Uint = shifted / val_u;
            let mut ab = div_res.as_u128();
            if shifted % val_u != Uint::zero() {
                ab += 1;
            }
            PrimePower {
                p,
                two_e: 2,
                val: val_u,
                sigma: sigma_u,
                sigma_factors: s_factors.iter().map(|&f| Uint::from_u64(f)).collect(),
                needs_rho: vec![],
                abundance_fp: ab,
            }
        })
        .collect()
}

mod active_mask_dfs;
mod bounds_ffi;
mod candidate_and_raycast;
mod context_stack;
mod evaluation_e2e;
mod offset_suffix_bounds;
mod omega_render_io;
mod omega_search_sharding;
mod omega_verifier;
mod proof_tree;
mod pruning_and_reachability;
mod pruning_rules_euler;
mod touchard_and_bounds;
mod trace_gating;
