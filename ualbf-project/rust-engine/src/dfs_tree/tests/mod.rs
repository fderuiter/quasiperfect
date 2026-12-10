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
            ..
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

pub(super) struct TestEvalContextBuilder<'a> {
    components: &'a [PrimePower],
    backbone: &'a crate::backbone::SearchBackbone,
    default_stop_threshold: Uint,
    default_target_min: Uint,
    default_target_bound: Uint,
    default_illegal_valuations: Vec<(Int, Int)>,
    default_suffix_abundance: Vec<u128>,
    default_count: AtomicUsize,
    default_pruned_count: AtomicUsize,
    default_abundance_pruned: AtomicUsize,
    default_completed_weight_scaled: AtomicUsize,
    default_math_interruptions: AtomicUsize,
    default_active_primes: Arc<[AtomicU64]>,
    default_sigma_cache: crate::math_utils::SigmaCache,
    default_step_counter: AtomicU64,
    stop_threshold: Option<&'a Uint>,
    target_min: Option<&'a Uint>,
    target_bound: Option<&'a Uint>,
    illegal_valuations: Option<&'a [(Int, Int)]>,
    suffix_abundance: Option<&'a [u128]>,
    count: Option<&'a AtomicUsize>,
    pruned_count: Option<&'a AtomicUsize>,
    abundance_pruned: Option<&'a AtomicUsize>,
    completed_weight_scaled: Option<&'a AtomicUsize>,
    math_interruptions: Option<&'a AtomicUsize>,
    total_weight_scaled: usize,
    active_primes: Option<&'a Arc<[AtomicU64]>>,
    sigma_cache: Option<&'a crate::math_utils::SigmaCache>,
    reporter: Option<&'a crossbeam_channel::Sender<crate::events::SearchEvent>>,
    max_idx_3: usize,
    max_idx_5: usize,
    trace_tx: Option<&'a dyn crate::trace::TraceEmitter>,
    work_unit_id: usize,
    step_counter: Option<&'a AtomicU64>,
    partition: crate::obstruction::Mod3Partition,
}

#[allow(dead_code)]
impl<'a> TestEvalContextBuilder<'a> {
    pub(super) fn new(
        components: &'a [PrimePower],
        backbone: &'a crate::backbone::SearchBackbone,
    ) -> Self {
        Self {
            components,
            backbone,
            default_stop_threshold: Uint::from_u128(u128::MAX),
            default_target_min: Uint::from_u64(1),
            default_target_bound: Uint::from_u128(u128::MAX),
            default_illegal_valuations: Vec::new(),
            default_suffix_abundance: vec![3u128 << 64; 129],
            default_count: AtomicUsize::new(0),
            default_pruned_count: AtomicUsize::new(0),
            default_abundance_pruned: AtomicUsize::new(0),
            default_completed_weight_scaled: AtomicUsize::new(0),
            default_math_interruptions: AtomicUsize::new(0),
            default_active_primes: make_active_primes(),
            default_sigma_cache: HashMap::new(),
            default_step_counter: AtomicU64::new(0),
            stop_threshold: None,
            target_min: None,
            target_bound: None,
            illegal_valuations: None,
            suffix_abundance: None,
            count: None,
            pruned_count: None,
            abundance_pruned: None,
            completed_weight_scaled: None,
            math_interruptions: None,
            total_weight_scaled: 1000,
            active_primes: None,
            sigma_cache: None,
            reporter: None,
            max_idx_3: 0,
            max_idx_5: 0,
            trace_tx: None,
            work_unit_id: 0,
            step_counter: None,
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        }
    }

    pub(super) fn stop_threshold(mut self, v: &'a Uint) -> Self {
        self.stop_threshold = Some(v);
        self
    }

    pub(super) fn target_min(mut self, v: &'a Uint) -> Self {
        self.target_min = Some(v);
        self
    }

    pub(super) fn target_bound(mut self, v: &'a Uint) -> Self {
        self.target_bound = Some(v);
        self
    }

    pub(super) fn illegal_valuations(mut self, v: &'a [(Int, Int)]) -> Self {
        self.illegal_valuations = Some(v);
        self
    }

    pub(super) fn suffix_abundance(mut self, v: &'a [u128]) -> Self {
        self.suffix_abundance = Some(v);
        self
    }

    pub(super) fn count(mut self, v: &'a AtomicUsize) -> Self {
        self.count = Some(v);
        self
    }

    pub(super) fn pruned_count(mut self, v: &'a AtomicUsize) -> Self {
        self.pruned_count = Some(v);
        self
    }

    pub(super) fn abundance_pruned(mut self, v: &'a AtomicUsize) -> Self {
        self.abundance_pruned = Some(v);
        self
    }

    pub(super) fn completed_weight_scaled(mut self, v: &'a AtomicUsize) -> Self {
        self.completed_weight_scaled = Some(v);
        self
    }

    pub(super) fn math_interruptions(mut self, v: &'a AtomicUsize) -> Self {
        self.math_interruptions = Some(v);
        self
    }

    pub(super) fn total_weight_scaled(mut self, v: usize) -> Self {
        self.total_weight_scaled = v;
        self
    }

    pub(super) fn active_primes(mut self, v: &'a Arc<[AtomicU64]>) -> Self {
        self.active_primes = Some(v);
        self
    }

    pub(super) fn sigma_cache(mut self, v: &'a crate::math_utils::SigmaCache) -> Self {
        self.sigma_cache = Some(v);
        self
    }

    pub(super) fn reporter(
        mut self,
        v: Option<&'a crossbeam_channel::Sender<crate::events::SearchEvent>>,
    ) -> Self {
        self.reporter = v;
        self
    }

    pub(super) fn max_idx_3(mut self, v: usize) -> Self {
        self.max_idx_3 = v;
        self
    }

    pub(super) fn max_idx_5(mut self, v: usize) -> Self {
        self.max_idx_5 = v;
        self
    }

    pub(super) fn trace_tx(mut self, v: Option<&'a dyn crate::trace::TraceEmitter>) -> Self {
        self.trace_tx = v;
        self
    }

    pub(super) fn work_unit_id(mut self, v: usize) -> Self {
        self.work_unit_id = v;
        self
    }

    pub(super) fn step_counter(mut self, v: &'a AtomicU64) -> Self {
        self.step_counter = Some(v);
        self
    }

    pub(super) fn partition(mut self, v: crate::obstruction::Mod3Partition) -> Self {
        self.partition = v;
        self
    }

    pub(super) fn build(&self) -> EvalContext<'_> {
        EvalContext {
            components: self.components,
            stop_threshold: self.stop_threshold.unwrap_or(&self.default_stop_threshold),
            target_min: self.target_min.unwrap_or(&self.default_target_min),
            target_bound: self.target_bound.unwrap_or(&self.default_target_bound),
            illegal_valuations: self
                .illegal_valuations
                .unwrap_or(&self.default_illegal_valuations),
            suffix_abundance: self
                .suffix_abundance
                .unwrap_or(&self.default_suffix_abundance),
            count: self.count.unwrap_or(&self.default_count),
            pruned_count: self.pruned_count.unwrap_or(&self.default_pruned_count),
            abundance_pruned: self
                .abundance_pruned
                .unwrap_or(&self.default_abundance_pruned),
            completed_weight_scaled: self
                .completed_weight_scaled
                .unwrap_or(&self.default_completed_weight_scaled),
            math_interruptions: self
                .math_interruptions
                .unwrap_or(&self.default_math_interruptions),
            total_weight_scaled: self.total_weight_scaled,
            active_primes: self.active_primes.unwrap_or(&self.default_active_primes),
            sigma_cache: self.sigma_cache.unwrap_or(&self.default_sigma_cache),
            reporter: self.reporter,
            max_idx_3: self.max_idx_3,
            max_idx_5: self.max_idx_5,
            backbone: self.backbone,
            trace_tx: self.trace_tx,
            work_unit_id: self.work_unit_id,
            step_counter: self.step_counter.unwrap_or(&self.default_step_counter),
            partition: self.partition,
        }
    }
}

mod active_mask_dfs;
mod bounds_ffi;
mod candidate_and_raycast;
mod context_stack;
mod evaluation_e2e;
mod offset_suffix_bounds;
mod proof_tree;
mod pruning_and_reachability;
mod pruning_rules_euler;
mod touchard_and_bounds;
mod trace_gating;
