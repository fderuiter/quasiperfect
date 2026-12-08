#![allow(clippy::too_many_arguments)]

#[no_mangle]
pub extern "C" fn _rust_dfs_get_components_len(
    ctx: u64,
    _w: *mut crate::lean_ffi::lean_object,
) -> *mut crate::lean_ffi::lean_object {
    let res = crate::ffi_boundary::catch_ffi_panic(0, || __rust_dfs_get_components_len(ctx));
    unsafe { crate::lean_ffi::rs_lean_io_result_mk_ok(crate::lean_ffi::rs_lean_box_uint32(res)) }
}

#[no_mangle]
pub extern "C" fn _rust_dfs_get_curr_last_idx(
    ctx: u64,
    _w: *mut crate::lean_ffi::lean_object,
) -> *mut crate::lean_ffi::lean_object {
    let res = crate::ffi_boundary::catch_ffi_panic(0, || __rust_dfs_get_curr_last_idx(ctx));
    unsafe { crate::lean_ffi::rs_lean_io_result_mk_ok(crate::lean_ffi::rs_lean_box_uint32(res)) }
}

#[no_mangle]
pub extern "C" fn _rust_dfs_try_push(
    ctx: u64,
    i: u32,
    _w: *mut crate::lean_ffi::lean_object,
) -> *mut crate::lean_ffi::lean_object {
    let res = crate::ffi_boundary::catch_ffi_panic(false, || __rust_dfs_try_push(ctx, i));
    unsafe { crate::lean_ffi::rs_lean_io_result_mk_ok(crate::lean_ffi::rs_lean_box_bool(res)) }
}

#[no_mangle]
pub extern "C" fn _rust_dfs_pop(
    ctx: u64,
    _w: *mut crate::lean_ffi::lean_object,
) -> *mut crate::lean_ffi::lean_object {
    crate::ffi_boundary::catch_ffi_panic((), || __rust_dfs_pop(ctx));
    unsafe { crate::lean_ffi::rs_lean_io_result_mk_ok(crate::lean_ffi::rs_lean_box_unit()) }
}

#[no_mangle]
pub extern "C" fn _rust_dfs_get_prasad_sunitha_info(
    ctx: u64,
    _w: *mut crate::lean_ffi::lean_object,
) -> *mut crate::lean_ffi::lean_object {
    let res = crate::ffi_boundary::catch_ffi_panic(0, || __rust_dfs_get_prasad_sunitha_info(ctx));
    unsafe { crate::lean_ffi::rs_lean_io_result_mk_ok(crate::lean_ffi::rs_lean_box_uint32(res)) }
}

#[no_mangle]
pub extern "C" fn _rust_dfs_check_evaluate(
    ctx: u64,
    baseline_min: u32,
    _w: *mut crate::lean_ffi::lean_object,
) -> *mut crate::lean_ffi::lean_object {
    let res = crate::ffi_boundary::catch_ffi_panic(false, || {
        __rust_dfs_check_evaluate(ctx, baseline_min)
    });
    unsafe { crate::lean_ffi::rs_lean_io_result_mk_ok(crate::lean_ffi::rs_lean_box_bool(res)) }
}

use crate::schema_generated::Prefix;

use crate::math_utils::SigmaCache;
use crate::types::UintExt;
use crate::types::{Int, PrimePower, Uint};

use rayon::prelude::*;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::Arc;

use crate::raycast::{phase4_exact_ray_casting, RaycastOutcome};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PrimeTracker {
    pub p: u64,
    pub two_e: u32,
    pub abundance_fp: u128,
}

#[derive(Clone, Debug)]
pub struct SuffixPrimeCollector {
    pub unique_primes: smallvec::SmallVec<[PrimeTracker; 32]>,
}

impl Default for SuffixPrimeCollector {
    fn default() -> Self {
        Self::new()
    }
}

impl SuffixPrimeCollector {
    pub fn new() -> Self {
        Self {
            unique_primes: smallvec::SmallVec::new(),
        }
    }

    pub fn collect_from_mask(&mut self, mask: &[u64], start_idx: usize, components: &[PrimePower]) {
        let mut block_idx = start_idx / 64;
        if block_idx < mask.len() {
            let mut block = mask[block_idx] & (!0 << (start_idx % 64));
            'blocks: loop {
                while block != 0 {
                    let tz = block.trailing_zeros();
                    let j = block_idx * 64 + tz as usize;
                    if j >= components.len() {
                        break 'blocks;
                    }
                    let comp = &components[j];

                    if let Some(existing) = self
                        .unique_primes
                        .iter_mut()
                        .find(|entry| entry.p == comp.p)
                    {
                        if comp.two_e > existing.two_e {
                            existing.two_e = comp.two_e;
                            existing.abundance_fp = comp.abundance_fp;
                        }
                    } else {
                        self.unique_primes.push(PrimeTracker {
                            p: comp.p,
                            two_e: comp.two_e,
                            abundance_fp: comp.abundance_fp,
                        });
                    }

                    block &= block - 1; // clear lowest set bit
                }
                block_idx += 1;
                if block_idx >= mask.len() {
                    break;
                }
                block = mask[block_idx];
            }
        }
    }

    pub fn get_abundances_sorted_descending(&self) -> smallvec::SmallVec<[u128; 32]> {
        let mut abundances = smallvec::SmallVec::<[u128; 32]>::new();
        for entry in &self.unique_primes {
            abundances.push(entry.abundance_fp);
        }
        abundances.sort_unstable_by(|a, b| b.cmp(a)); // descending order
        abundances
    }
}

/// Thread-local generation-stamped scratch buffer for O(M) suffix prime collection
/// keyed by `SearchBackbone::component_prime_id` with zero per-node heap allocations.
struct SuffixScratch {
    generation: u32,
    seen_gen: Vec<u32>,
    best_two_e: Vec<u32>,
    best_abundance_fp: Vec<u128>,
    touched_ids: Vec<u32>,
    abundances: Vec<u128>,
}

impl SuffixScratch {
    fn new() -> Self {
        Self {
            generation: 0,
            seen_gen: Vec::new(),
            best_two_e: Vec::new(),
            best_abundance_fp: Vec::new(),
            touched_ids: Vec::new(),
            abundances: Vec::new(),
        }
    }

    #[inline]
    fn ensure_capacity(&mut self, num_unique_primes: usize) {
        if self.seen_gen.len() < num_unique_primes {
            self.seen_gen.resize(num_unique_primes, 0);
            self.best_two_e.resize(num_unique_primes, 0);
            self.best_abundance_fp.resize(num_unique_primes, 0);
        }
    }

    #[inline]
    fn next_generation(&mut self) -> u32 {
        self.generation = self.generation.wrapping_add(1);
        if self.generation == 0 {
            self.seen_gen.fill(0);
            self.generation = 1;
        }
        self.generation
    }

    fn collect_from_mask(
        &mut self,
        mask: &[u64],
        start_idx: usize,
        components: &[PrimePower],
        component_prime_id: &[u32],
        num_unique_primes: usize,
    ) {
        self.ensure_capacity(num_unique_primes);
        let gen = self.next_generation();
        self.touched_ids.clear();
        self.abundances.clear();

        let mut block_idx = start_idx / 64;
        if block_idx < mask.len() {
            let mut block = mask[block_idx] & (!0u64 << (start_idx % 64));
            'blocks: loop {
                while block != 0 {
                    let tz = block.trailing_zeros();
                    let j = block_idx * 64 + tz as usize;
                    if j >= components.len() {
                        break 'blocks;
                    }
                    let comp = &components[j];
                    let pid = component_prime_id[j] as usize;
                    if self.seen_gen[pid] != gen {
                        self.seen_gen[pid] = gen;
                        self.best_two_e[pid] = comp.two_e;
                        self.best_abundance_fp[pid] = comp.abundance_fp;
                        self.touched_ids.push(pid as u32);
                    } else if comp.two_e > self.best_two_e[pid] {
                        self.best_two_e[pid] = comp.two_e;
                        self.best_abundance_fp[pid] = comp.abundance_fp;
                    }
                    block &= block - 1;
                }
                block_idx += 1;
                if block_idx >= mask.len() {
                    break;
                }
                block = mask[block_idx];
            }
        }

        for &pid in &self.touched_ids {
            self.abundances.push(self.best_abundance_fp[pid as usize]);
        }
    }

    fn compute_best_achievable_fp(
        &mut self,
        mask: &[u64],
        start_idx: usize,
        components: &[PrimePower],
        backbone: &crate::backbone::SearchBackbone,
        max_allowed: usize,
    ) -> (u128, bool) {
        if max_allowed == 0 {
            return (1u128 << 64, false);
        }

        self.collect_from_mask(
            mask,
            start_idx,
            components,
            &backbone.component_prime_id,
            backbone.num_unique_primes,
        );

        let num_available = self.abundances.len();
        let top_k = max_allowed.min(num_available);
        if max_allowed < num_available {
            self.abundances
                .select_nth_unstable_by(max_allowed, |a, b| b.cmp(a));
        }
        self.abundances[..top_k].sort_unstable_by(|a, b| b.cmp(a));

        #[cfg(any(debug_assertions, test))]
        verify_differential_legacy_abundances(
            &self.abundances[..top_k],
            num_available,
            mask,
            start_idx,
            components,
        );

        compute_best_15_from_top_abundances(
            &self.abundances[..top_k],
            num_available,
            max_allowed,
            backbone.tail_multiplier_fp,
        )
    }
}

thread_local! {
    static SUFFIX_SCRATCH: std::cell::RefCell<SuffixScratch> =
        std::cell::RefCell::new(SuffixScratch::new());
}

#[cfg(any(debug_assertions, test))]
fn verify_differential_legacy_abundances(
    top_abundances: &[u128],
    num_available: usize,
    mask: &[u64],
    start_idx: usize,
    components: &[PrimePower],
) {
    let is_sorted_descending = components
        .windows(2)
        .all(|w| w[0].abundance_fp >= w[1].abundance_fp);
    if !is_sorted_descending {
        return;
    }
    let mut legacy_abundances = smallvec::SmallVec::<[u128; 32]>::new();
    let mut current_p = 0;
    let mut current_best = 1u128 << 64;

    let mut block_idx = start_idx / 64;
    if block_idx < mask.len() {
        let mut block = mask[block_idx] & (!0u64 << (start_idx % 64));
        'blocks: loop {
            while block != 0 {
                let tz = block.trailing_zeros();
                let j = block_idx * 64 + tz as usize;
                if j >= components.len() {
                    break 'blocks;
                }
                let comp = &components[j];

                if comp.p != current_p {
                    if current_p != 0 && current_best > (1u128 << 64) {
                        legacy_abundances.push(current_best);
                    }
                    current_p = comp.p;
                    current_best = 1u128 << 64;
                }
                if comp.abundance_fp > current_best {
                    current_best = comp.abundance_fp;
                }
                block &= block - 1;
            }
            block_idx += 1;
            if block_idx >= mask.len() {
                break;
            }
            block = mask[block_idx];
        }
    }
    if current_p != 0 && current_best > (1u128 << 64) {
        legacy_abundances.push(current_best);
    }

    assert_eq!(
        num_available,
        legacy_abundances.len(),
        "Differential validation failed: indexed scratch unique prime count does not match contiguous-grouping!"
    );
    assert_eq!(
        top_abundances,
        &legacy_abundances[..top_abundances.len()],
        "Differential validation failed: indexed scratch top abundances do not match contiguous-grouping!"
    );
}

#[inline]
fn compute_best_15_from_top_abundances(
    top_abundances: &[u128],
    num_available: usize,
    max_allowed: usize,
    tail_multiplier_fp: Uint,
) -> (u128, bool) {
    let tail_padded = num_available < max_allowed;
    let offset = (Uint::one() << 64) - Uint::one();
    let mut best_15: Uint = Uint::one() << 64;
    for &ab in top_abundances {
        let ab_u256 = Uint::from_u128(ab);
        let prod = best_15.checked_mul(ab_u256).unwrap_or(Uint::MAX);
        best_15 = prod.checked_add(offset).unwrap_or(Uint::MAX) >> 64;
    }

    if tail_padded {
        let missing_slots = max_allowed - num_available;
        for _ in 0..missing_slots {
            let prod = best_15.checked_mul(tail_multiplier_fp).unwrap_or(Uint::MAX);
            best_15 = prod.checked_add(offset).unwrap_or(Uint::MAX) >> 64;
        }
    }

    (best_15.as_u128(), tail_padded)
}

fn compute_dynamic_best_achievable_fp(
    mask: &[u64],
    start_idx: usize,
    components: &[PrimePower],
    backbone: &crate::backbone::SearchBackbone,
    max_allowed: usize,
) -> (u128, bool) {
    if max_allowed == 0 {
        return (1u128 << 64, false);
    }

    if backbone.component_prime_id.len() == components.len() {
        SUFFIX_SCRATCH.with(|scratch| {
            scratch.borrow_mut().compute_best_achievable_fp(
                mask,
                start_idx,
                components,
                backbone,
                max_allowed,
            )
        })
    } else {
        // Fallback for synthetic tests where backbone was built for a different slice length.
        let mut collector = SuffixPrimeCollector::new();
        collector.collect_from_mask(mask, start_idx, components);
        let best_abundances = collector.get_abundances_sorted_descending();
        let num_available = best_abundances.len();
        let top_k = max_allowed.min(num_available);

        #[cfg(any(debug_assertions, test))]
        verify_differential_legacy_abundances(
            &best_abundances[..top_k],
            num_available,
            mask,
            start_idx,
            components,
        );

        compute_best_15_from_top_abundances(
            &best_abundances[..top_k],
            num_available,
            max_allowed,
            backbone.tail_multiplier_fp,
        )
    }
}

use std::sync::OnceLock;

#[cfg(not(test))]
static MIN_PRIME_FACTORS: OnceLock<usize> = OnceLock::new();
static MIN_PRIME_FACTORS_PROOF: OnceLock<usize> = OnceLock::new();
static PRASAD_SUNITHA_BOUND: OnceLock<usize> = OnceLock::new();
static DIV_5_COPRIME_3_BOUND: OnceLock<usize> = OnceLock::new();
static TARGET_ABUNDANCE_NUM: OnceLock<u64> = OnceLock::new();
static TARGET_ABUNDANCE_DEN: OnceLock<u64> = OnceLock::new();

pub fn init_bounds() {
    crate::lean_ffi::initialize_lean_runtime();
    let min_pf_proof = crate::lean_ffi::get_baseline_min_prime_factors_proof_bound();
    if min_pf_proof == 0 {
        panic!("Failed to resolve baseline min prime factors proof bound from proof bridge");
    }
    MIN_PRIME_FACTORS_PROOF.set(min_pf_proof).unwrap();

    #[cfg(not(test))]
    {
        let min_pf = crate::lean_ffi::get_baseline_min_prime_factors();
        if min_pf == 0 {
            panic!("Failed to resolve baseline min prime factors from proof bridge");
        }
        MIN_PRIME_FACTORS.set(min_pf).unwrap();
    }

    let ps_bound = crate::lean_ffi::get_prasad_sunitha_bound();
    if ps_bound == 0 {
        panic!("Failed to resolve Prasad & Sunitha bound from proof bridge");
    }
    PRASAD_SUNITHA_BOUND.set(ps_bound).unwrap();

    let div_5_bound = crate::lean_ffi::get_div_5_coprime_3_bound();
    if div_5_bound == 0 {
        panic!("Failed to resolve div 5 coprime 3 bound from proof bridge");
    }
    DIV_5_COPRIME_3_BOUND.set(div_5_bound).unwrap();

    let num = crate::lean_ffi::get_target_abundance_num();
    let den = crate::lean_ffi::get_target_abundance_den();
    if num == 0 || den == 0 {
        panic!("Failed to resolve target abundance from proof bridge");
    }
    TARGET_ABUNDANCE_NUM.set(num).unwrap();
    TARGET_ABUNDANCE_DEN.set(den).unwrap();
}

pub fn get_min_prime_factors_proof_bound() -> usize {
    crate::lean_ffi::initialize_lean_runtime();
    *MIN_PRIME_FACTORS_PROOF.get_or_init(|| {
        let v = crate::lean_ffi::get_baseline_min_prime_factors_proof_bound();
        if v == 0 {
            panic!("Failed to resolve baseline min prime factors proof bound from proof bridge");
        }
        v
    })
}

pub fn get_min_prime_factors() -> usize {
    crate::lean_ffi::initialize_lean_runtime();
    #[cfg(test)]
    {
        let v = crate::lean_ffi::get_baseline_min_prime_factors();
        if v == 0 {
            panic!("Failed to resolve baseline min prime factors from proof bridge");
        }
        v
    }
    #[cfg(not(test))]
    {
        *MIN_PRIME_FACTORS.get_or_init(|| {
            let v = crate::lean_ffi::get_baseline_min_prime_factors();
            if v == 0 {
                panic!("Failed to resolve baseline min prime factors from proof bridge");
            }
            v
        })
    }
}

pub fn get_prasad_sunitha_bound() -> usize {
    crate::lean_ffi::initialize_lean_runtime();
    *PRASAD_SUNITHA_BOUND.get_or_init(|| {
        let v = crate::lean_ffi::get_prasad_sunitha_bound();
        if v == 0 {
            panic!("Failed to resolve Prasad & Sunitha bound from proof bridge");
        }
        v
    })
}

pub fn get_div_5_coprime_3_bound() -> usize {
    crate::lean_ffi::initialize_lean_runtime();
    *DIV_5_COPRIME_3_BOUND.get_or_init(|| {
        let v = crate::lean_ffi::get_div_5_coprime_3_bound();
        if v == 0 {
            panic!("Failed to resolve div 5 coprime 3 bound from proof bridge");
        }
        v
    })
}

pub fn get_target_abundance_num() -> u64 {
    crate::lean_ffi::initialize_lean_runtime();
    *TARGET_ABUNDANCE_NUM.get_or_init(|| {
        let v = crate::lean_ffi::get_target_abundance_num();
        if v == 0 {
            panic!("Failed to resolve target abundance num from proof bridge");
        }
        v
    })
}

pub fn get_target_abundance_den() -> u64 {
    crate::lean_ffi::initialize_lean_runtime();
    *TARGET_ABUNDANCE_DEN.get_or_init(|| {
        let v = crate::lean_ffi::get_target_abundance_den();
        if v == 0 {
            panic!("Failed to resolve target abundance den from proof bridge");
        }
        v
    })
}

// The target abundance ratio for a QPN: σ(N)/N = 2 + 1/N ≈ 2.
// DFS depths below the parallel threshold spawn parallel child tasks via Rayon;
// depths at or above the threshold use sequential push/pop recursion.

pub struct DfsTelemetry {
    pub total_branches: usize,
    pub abundance_pruned: usize,
    pub raycast_pruned: usize,
    #[cfg_attr(not(feature = "signing"), allow(dead_code))]
    pub search_space_density: f64,
    pub math_interruptions: usize,
    pub boundary_pruned: usize,
}

#[allow(dead_code)]
fn should_enable_trace(enable_trace_flag: bool) -> bool {
    cfg!(feature = "signing") || enable_trace_flag
}

#[allow(dead_code)]
pub fn phase2_and_4_fused(
    components: &[PrimePower],
    stop_threshold: &Uint,
    target_min: &Uint,
    target_bound: &Uint,
    illegal_valuations: &[(Int, Int)],
    suffix_abundance: &[u128],
    sigma_cache: &SigmaCache,
    reporter: Option<&crossbeam_channel::Sender<crate::events::SearchEvent>>,
    partition: crate::obstruction::Mod3Partition,
    trace_path: &str,
) -> DfsTelemetry {
    let trace_enabled = should_enable_trace(crate::policy::get_safe_config().enable_trace);
    phase2_and_4_fused_with_trace(
        components,
        stop_threshold,
        target_min,
        target_bound,
        illegal_valuations,
        suffix_abundance,
        sigma_cache,
        reporter,
        partition,
        trace_enabled,
        trace_path,
    )
}

#[allow(dead_code, clippy::too_many_arguments)]
fn phase2_and_4_fused_with_trace(
    components: &[PrimePower],
    stop_threshold: &Uint,
    target_min: &Uint,
    target_bound: &Uint,
    illegal_valuations: &[(Int, Int)],
    suffix_abundance: &[u128],
    sigma_cache: &SigmaCache,
    reporter: Option<&crossbeam_channel::Sender<crate::events::SearchEvent>>,
    partition: crate::obstruction::Mod3Partition,
    trace_enabled: bool,
    trace_path: &str,
) -> DfsTelemetry {
    if let Some(r) = reporter {
        let _ = r.send(crate::events::SearchEvent::Phase {
            phase: 2,
            name: format!(
                "Fused DFS Construction & Ray-Casting ({})",
                partition.as_str()
            ),
        });
    }

    // Pre-compute the highest index where 3 and 5 appear in the sorted components
    // array. This turns the O(N) linear scan into an O(1) lookup inside explore_prefix.
    let max_idx_3 = components.iter().rposition(|c| c.p == 3).unwrap_or(0);
    let max_idx_5 = components.iter().rposition(|c| c.p == 5).unwrap_or(0);

    let count = AtomicUsize::new(0);
    let pruned_count = AtomicUsize::new(0);
    let abundance_pruned = AtomicUsize::new(0);
    let boundary_pruned = AtomicUsize::new(0);
    let completed_weight_scaled = AtomicUsize::new(0);
    let math_interruptions = AtomicUsize::new(0);
    let total_weight_scaled: usize = components
        .iter()
        .map(|c| (10_000_000.0 / ((c.p as f64) * (c.p as f64))) as usize)
        .sum();

    // Lock-free active-primes telemetry: fixed array of AtomicU64 slots.
    // Each parallel task claims a slot on entry and clears it on exit.
    let active_primes: Arc<[AtomicU64]> = std::iter::repeat_with(|| AtomicU64::new(0))
        .take(crate::profile::get_profile().active_prime_slots)
        .collect::<Arc<[AtomicU64]>>();

    let trace_writer = trace_enabled.then(|| crate::trace::TraceWriter::new(trace_path));
    let trace_tx = trace_writer.as_ref().map(|tw| tw.sender.clone());
    let lazy_cache: crate::backbone::LazyFactorCache = Arc::new(
        std::iter::repeat_with(std::sync::OnceLock::new)
            .take(components.len())
            .collect(),
    );
    let backbone = Arc::new(crate::backbone::SearchBackbone::new(
        components,
        &lazy_cache,
    ));

    // Top-level parallelism over components
    (0..components.len()).into_par_iter().for_each(|i| {
        let comp = &components[i];
        // In DivisibleBy3 mode, every candidate N must be divisible by 3, so every
        // root prefix must start with a p = 3 component (highest abundance, ordered first).
        if partition == crate::obstruction::Mod3Partition::DivisibleBy3 && comp.p != 3 {
            return;
        }
        // In CoprimeTo3 mode, p = 3 is excluded from the partition.
        if partition == crate::obstruction::Mod3Partition::CoprimeTo3 && comp.p == 3 {
            return;
        }

        let extra_factors = match resolve_lazy_factors(comp, &lazy_cache[i]) {
            Ok(factors) => factors,
            Err(LazyFactorError::Mod8Obstruction) => {
                let w = (10_000_000.0 / ((comp.p as f64) * (comp.p as f64))) as usize;
                completed_weight_scaled.fetch_add(w, Ordering::Relaxed);
                return;
            }
            Err(LazyFactorError::FactorizationIncomplete) => {
                math_interruptions.fetch_add(1, Ordering::Relaxed);
                let w = (10_000_000.0 / ((comp.p as f64) * (comp.p as f64))) as usize;
                completed_weight_scaled.fetch_add(w, Ordering::Relaxed);
                return;
            }
        };

        // Claim an active-prime slot (lock-free)
        let slot = claim_active_slot(&active_primes, comp.p);

        let mut curr = Prefix {
            n_l: comp.val,
            s_l: comp.sigma,
            last_idx: i + 1,
            factors: vec![comp.p],
            sigma_factors_u64: {
                let mut su = Vec::new();
                for sf in &comp.sigma_factors {
                    if *sf <= Uint::from_u128((u64::MAX) as u128) {
                        su.push(sf.as_u64());
                    }
                }
                for sf in &extra_factors {
                    if *sf <= Uint::from_u128((u64::MAX) as u128) {
                        su.push(sf.as_u64());
                    }
                }
                su
            },
            sigma_factors: {
                let mut sf = comp.sigma_factors.clone();
                sf.extend_from_slice(&extra_factors);
                sf
            },
            active_mask: backbone.compatibility_matrix[i].clone().into(),
            sigma_mod24: (comp.sigma % Uint::from_u64(24)).as_u32(),
        };

        explore_prefix(
            None,
            None,
            &mut curr,
            components,
            stop_threshold,
            target_min,
            target_bound,
            illegal_valuations,
            suffix_abundance,
            &count,
            &pruned_count,
            &abundance_pruned,
            &boundary_pruned,
            &completed_weight_scaled,
            &math_interruptions,
            total_weight_scaled,
            &active_primes,
            0,
            sigma_cache,
            reporter,
            max_idx_3,
            max_idx_5,
            &lazy_cache,
            &backbone,
            trace_tx.as_ref(),
            i,
            partition,
        );

        let w = (10_000_000.0 / ((comp.p as f64) * (comp.p as f64))) as usize;
        completed_weight_scaled.fetch_add(w, Ordering::Relaxed);

        // Release active-prime slot (lock-free)
        release_active_slot(&active_primes, slot, comp.p);
    });

    let ap = abundance_pruned.load(Ordering::Relaxed);
    let total_branches = count.load(Ordering::Relaxed);
    let rp = pruned_count.load(Ordering::Relaxed);
    let bp = boundary_pruned.load(Ordering::Relaxed);
    drop(trace_tx);
    if let Some(tw) = trace_writer {
        let _ = tw.finish();
    }
    let density = (total_branches as f64) / (total_weight_scaled as f64 + 1.0); // simple proxy for density
    if let Some(r) = reporter {
        let _ = r.send(crate::events::SearchEvent::DFSComplete {
            total_branches,
            ap,
            rp,
            bp,
            math_interruptions: math_interruptions.load(Ordering::Relaxed),
            range: crate::distributed::RangeWorkUnit {
                partition,
                start_bound: vec![],
                end_bound: vec![],
            },
        });
    }
    DfsTelemetry {
        total_branches,
        abundance_pruned: ap,
        raycast_pruned: rp,
        search_space_density: density,
        math_interruptions: math_interruptions.load(Ordering::Relaxed),
        boundary_pruned: bp,
    }
}

/// Claims the first available slot in the active-primes array.
/// Returns the slot index.
#[allow(dead_code)]
fn claim_active_slot(slots: &[AtomicU64], prime: u64) -> usize {
    for (idx, slot) in slots.iter().enumerate() {
        if slot
            .compare_exchange(0, prime, Ordering::Relaxed, Ordering::Relaxed)
            .is_ok()
        {
            return idx;
        }
    }
    // Fallback: if all slots are full (shouldn't happen with 64 slots), just overwrite last
    let last_idx = slots.len() - 1;
    slots[last_idx].store(prime, Ordering::Relaxed);
    last_idx
}

/// Releases a slot in the active-primes array.
#[allow(dead_code)]
fn release_active_slot(slots: &[AtomicU64], idx: usize, prime: u64) {
    let _ = slots[idx].compare_exchange(prime, 0, Ordering::Relaxed, Ordering::Relaxed);
}

/// Collects the currently active primes from the lock-free array (for display).
fn read_active_primes(slots: &[AtomicU64]) -> Vec<u64> {
    let mut primes: Vec<u64> = slots
        .iter()
        .map(|s| s.load(Ordering::Relaxed))
        .filter(|&v| v != 0)
        .collect();
    primes.sort_unstable();
    primes
}

/// Checks whether any remaining active component `j >= start_idx` in `mask` has `3 | σ(p^(2e))`.
/// Used in the `CoprimeTo3` (`3 ∤ N`) partition where `σ(N) = 2N + 1 ≡ 0 (mod 3)` requires
/// at least one component with `3 | σ(p^(2e))` (`coprime_3_reachability_soundness`).
fn can_reach_sigma_div_by_3(mask: &[u64], start_idx: usize, components: &[PrimePower]) -> bool {
    let three = Uint::from_u64(3);
    let mut block_idx = start_idx / 64;
    if block_idx < mask.len() {
        let mut block = mask[block_idx] & (!0u64 << (start_idx % 64));
        loop {
            while block != 0 {
                let tz = block.trailing_zeros();
                let j = block_idx * 64 + tz as usize;
                if j < components.len() && components[j].sigma % three == Uint::zero() {
                    return true;
                }
                block &= block - 1;
            }
            block_idx += 1;
            if block_idx >= mask.len() {
                break;
            }
            block = mask[block_idx];
        }
    }
    false
}

pub fn check_and_evaluate_node(
    curr: &mut Prefix,
    components: &[PrimePower],
    stop_threshold: &Uint,
    target_min: &Uint,
    target_bound: &Uint,
    illegal_valuations: &[(Int, Int)],
    suffix_abundance: &[u128],
    count: &AtomicUsize,
    pruned_count: &AtomicUsize,
    abundance_pruned: &AtomicUsize,
    completed_weight_scaled: &AtomicUsize,
    math_interruptions: &AtomicUsize,
    total_weight_scaled: usize,
    active_primes: &Arc<[AtomicU64]>,
    sigma_cache: &SigmaCache,
    reporter: Option<&crossbeam_channel::Sender<crate::events::SearchEvent>>,
    max_idx_3: usize,
    max_idx_5: usize,
    backbone: &crate::backbone::SearchBackbone,
    trace_tx: Option<&dyn crate::trace::TraceEmitter>,
    work_unit_id: usize,
    step_counter: &AtomicU64,
    partition: crate::obstruction::Mod3Partition,
) -> bool {
    if curr.n_l > *target_bound {
        if let Some(tx) = trace_tx {
            let mut f_vec = smallvec::SmallVec::new();
            f_vec.extend_from_slice(&curr.factors);
            let step_index = step_counter.fetch_add(1, Ordering::Relaxed);
            tx.emit_trace_event(crate::trace::TraceEvent {
                work_unit_id,
                step_index,
                partition: Some(partition),
                factors: f_vec,
                n_l: curr.n_l,
                s_l: curr.s_l,
                reason: crate::trace::PruneReason::TargetBound,
                verification_status: "lean: UALBF.Engine.ruleA_safe",
            });
        }
        return false;
    }

    // Direct QPN leaf check: if this prefix itself is in [target_min, target_bound] and
    // satisfies sigma(N) == 2N + 1, report it before any pruning or raycast fallback.
    if curr.n_l >= *target_min {
        let is_qpn = match curr
            .n_l
            .checked_mul(Uint::from_u32(2))
            .and_then(|v| v.checked_add(Uint::one()))
        {
            Some(two_n_plus_1) => curr.s_l == two_n_plus_1,
            None => {
                let n_big = crate::biguint_verify::uint_to_biguint(curr.n_l);
                let s_big = crate::biguint_verify::uint_to_biguint(curr.s_l);
                s_big == (&n_big << 1usize) + num_bigint::BigUint::from(1u32)
            }
        };
        if is_qpn {
            if let Some(r) = reporter {
                let _ = r.send(crate::events::SearchEvent::Candidate {
                    len: curr.factors.len(),
                    factors_str: curr.n_l.to_string(),
                    rem_str: String::new(),
                });
            }
            return false;
        }
    }

    // Touchard mod-24 filter reachability check dispatched through proof mode guard
    if crate::pruning_dispatch::dispatch_touchard_reachability_check(
        curr.sigma_mod24,
        &curr.active_mask,
        curr.last_idx,
        components,
    ) {
        abundance_pruned.fetch_add(1, Ordering::Relaxed);
        if let Some(tx) = trace_tx {
            let mut f_vec = smallvec::SmallVec::new();
            f_vec.extend_from_slice(&curr.factors);
            let step_index = step_counter.fetch_add(1, Ordering::Relaxed);
            tx.emit_trace_event(crate::trace::TraceEvent {
                work_unit_id,
                step_index,
                partition: Some(partition),
                factors: f_vec,
                n_l: curr.n_l,
                s_l: curr.s_l,
                reason: crate::trace::PruneReason::Touchard {
                    sigma_mod24: curr.sigma_mod24,
                },
                verification_status: "lean: UALBF.Engine.TouchardBridge.reachability_soundness",
            });
        }
        return false;
    }

    // CoprimeTo3 (3 ∤ N) reachability check: N = m^2 ≡ 1 (mod 3) => σ(N) = 2N + 1 ≡ 0 (mod 3),
    // so if 3 ∤ σ(n_l), no omitted prime q > max_prime_in_sieve can fit within target_bound,
    // and no remaining active component satisfies 3 | σ(p^(2e)), prune.
    if partition == crate::obstruction::Mod3Partition::CoprimeTo3 {
        let s_l_mod3 = (curr.s_l % Uint::from_u64(3)).as_u32() as u8;
        let next_omitted_p = Uint::from_u64(backbone.max_prime_in_sieve.max(3).saturating_add(2));
        let omitted_prime_fits = next_omitted_p
            .checked_mul(next_omitted_p)
            .and_then(|sq| curr.n_l.checked_mul(sq))
            .is_some_and(|prod| prod <= *target_bound);
        if s_l_mod3 != 0
            && !omitted_prime_fits
            && !can_reach_sigma_div_by_3(&curr.active_mask, curr.last_idx, components)
        {
            abundance_pruned.fetch_add(1, Ordering::Relaxed);
            if let Some(tx) = trace_tx {
                let mut f_vec = smallvec::SmallVec::new();
                f_vec.extend_from_slice(&curr.factors);
                let step_index = step_counter.fetch_add(1, Ordering::Relaxed);
                tx.emit_trace_event(crate::trace::TraceEvent {
                    work_unit_id,
                    step_index,
                    partition: Some(partition),
                    factors: f_vec,
                    n_l: curr.n_l,
                    s_l: curr.s_l,
                    reason: crate::trace::PruneReason::Mod3Reachability { s_l_mod3 },
                    verification_status:
                        "lean: UALBF.Engine.Mod3Bridge.coprime_3_reachability_soundness",
                });
            }
            return false;
        }
    }
    if curr.factors.len() >= 4 {
        if let Some(r) = reporter {
            let factors_str = curr
                .factors
                .iter()
                .map(|f| f.to_string())
                .collect::<Vec<_>>()
                .join(",");
            let _ = r.send(crate::events::SearchEvent::Prefix {
                len: curr.factors.len(),
                factors_str,
            });
        }
    }

    // Unconditional Starvation Kill: Can we reach 2.0 if we add the mathematical
    // maximum possible number of allowed factors?

    // Calculate the maximum number of new prime factors we can possibly add
    // without exceeding the target_bound over the full universe of odd prime powers.
    let max_allowed_universe = backbone.max_allowed_factors(curr.last_idx, curr.n_l, *target_bound);

    // Only execute static unconditional starvation when suffix_abundance covers max_allowed_universe.
    // Never clamp max_allowed_universe downward, as doing so would underestimate static_best_remaining.
    let static_best_remaining = if max_allowed_universe < suffix_abundance.len() {
        let bound = suffix_abundance[max_allowed_universe];
        let target_num = get_target_abundance_num();
        let target_den = get_target_abundance_den();

        let pruned = crate::pruning_dispatch::dispatch_starvation_check(
            curr.s_l, curr.n_l, bound, target_num, target_den,
        );

        if pruned {
            abundance_pruned.fetch_add(1, Ordering::Relaxed);
            if let Some(tx) = trace_tx {
                let static_best_u256 = Uint::from_u128(bound);
                let target_num_u = Uint::from_u64(target_num);
                let target_den_u = Uint::from_u64(target_den);
                let lhs = curr.s_l * static_best_u256 * target_den_u;
                let rhs = (curr.n_l * target_num_u) << 64;
                let mut f_vec = smallvec::SmallVec::new();
                f_vec.extend_from_slice(&curr.factors);
                let step_index = step_counter.fetch_add(1, Ordering::Relaxed);
                tx.emit_trace_event(crate::trace::TraceEvent {
                    work_unit_id,
                    step_index,
                    partition: Some(partition),
                    factors: f_vec,
                    n_l: curr.n_l,
                    s_l: curr.s_l,
                    reason: crate::trace::PruneReason::UnconditionalStarvation {
                        max_allowed: max_allowed_universe,
                        static_best_remaining: bound,
                        lhs,
                        rhs,
                    },
                    verification_status: "conditional: UALBF.QPN.AbundancyBound.abundancy_starvation (suffix bound assumed)",
                });
            }
            return false;
        }
        bound
    } else {
        u128::MAX
    };
    let max_allowed = max_allowed_universe;

    // Exact QPN Prefix Check: if N_L > 0 and sigma(N_L) == 2 * N_L + 1,
    // emit a Candidate event regardless of target_min and skip proper extensions (N_R > 1),
    // which are ruled out by abundancy_overflow_proper_extension_not_qpn.
    if curr.n_l > Uint::zero() {
        let exact_qpn_sigma = curr
            .n_l
            .checked_mul(Uint::from_u64(2))
            .and_then(|v| v.checked_add(Uint::one()));
        if exact_qpn_sigma == Some(curr.s_l) {
            if let Some(r) = reporter {
                let event = crate::events::SearchEvent::Candidate {
                    len: curr.factors.len(),
                    factors_str: curr.n_l.to_string(),
                    rem_str: "".to_string(),
                };
                let _ = r.send(event);
            }
            return false;
        }
    }

    // Overflow Kill: Instantly drop if running sigma exceeds 2 * n_l + 1
    // (s_l * target_den > n_l * target_num + target_den)
    if crate::universal_bounds::cpu_check_abundancy_overflow(
        &curr.s_l,
        &curr.n_l,
        get_target_abundance_num(),
        get_target_abundance_den(),
    ) {
        abundance_pruned.fetch_add(1, Ordering::Relaxed);
        if let Some(tx) = trace_tx {
            let overflow_den_u = Uint::from_u64(get_target_abundance_den());
            let overflow_num_u = Uint::from_u64(get_target_abundance_num());
            let mut f_vec = smallvec::SmallVec::new();
            f_vec.extend_from_slice(&curr.factors);
            let step_index = step_counter.fetch_add(1, Ordering::Relaxed);
            tx.emit_trace_event(crate::trace::TraceEvent {
                work_unit_id,
                step_index,
                partition: Some(partition),
                factors: f_vec,
                n_l: curr.n_l,
                s_l: curr.s_l,
                reason: crate::trace::PruneReason::OverflowKill {
                    s_l_mul: curr.s_l * overflow_den_u,
                    n_l_mul: curr.n_l * overflow_num_u,
                },
                verification_status: "lean: UALBF.QPN.AbundancyBound.abundancy_overflow_kill_sound",
            });
        }
        return false;
    }

    // Euler Ceiling diagnostic telemetry from the logic layer (trace-only, non-pruning).
    if let Some(tx) = trace_tx {
        let (euler_num, euler_den) = crate::lean_ffi::get_euler_ceiling();
        let mut num = Uint::one();
        let mut den = Uint::one();
        for &p in &curr.factors {
            num *= Uint::from_u64(p);
            den *= Uint::from_u64(p - 1);
        }
        if !crate::universal_bounds::cpu_check_euler_ceiling(&num, &den, &euler_num, &euler_den) {
            let mut f_vec = smallvec::SmallVec::new();
            f_vec.extend_from_slice(&curr.factors);
            let step_index = step_counter.fetch_add(1, Ordering::Relaxed);
            tx.emit_trace_event(crate::trace::TraceEvent {
                work_unit_id,
                step_index,
                partition: Some(partition),
                factors: f_vec,
                n_l: curr.n_l,
                s_l: curr.s_l,
                reason: crate::trace::PruneReason::EulerCeiling {
                    num,
                    den,
                    euler_num,
                    euler_den,
                },
                verification_status: "diagnostic: Euler ceiling telemetry (non-pruning)",
            });
        }
    }

    // The Component Dependency Graph (CDG) "forced cascade" prune was removed (#566).
    // It multiplied the abundancies of every component with p ≡ 1 (mod d), d | 2e+1,
    // into the prefix as if those primes were forced factors of N. The Lean theorem it
    // cited (`CyclotomicGraph.forced_inclusion`) only shows that *some* such prime
    // divides σ(N), and for a quasiperfect N, σ(N) = 2N + 1 is coprime to N, so that
    // prime is excluded from N rather than forced into it. The prune overestimated the
    // achievable abundancy and could discard valid branches.

    // Dynamically calculate the maximum achievable abundancy from active suffix primes.
    let (dynamic_best_achievable_fp, tail_padded) = if !curr.factors.is_empty() {
        compute_dynamic_best_achievable_fp(
            &curr.active_mask,
            curr.last_idx,
            components,
            backbone,
            max_allowed,
        )
    } else {
        (static_best_remaining, false)
    };

    // Dynamic Starvation Kill based on modular divisibility chains
    let target_num = get_target_abundance_num();
    let target_den = get_target_abundance_den();

    let pruned = crate::pruning_dispatch::dispatch_starvation_check(
        curr.s_l,
        curr.n_l,
        dynamic_best_achievable_fp,
        target_num,
        target_den,
    );

    if pruned {
        abundance_pruned.fetch_add(1, Ordering::Relaxed);
        if let Some(tx) = trace_tx {
            let dyn_best_u256 = Uint::from_u128(dynamic_best_achievable_fp);
            let target_num_u = Uint::from_u64(target_num);
            let target_den_u = Uint::from_u64(target_den);
            let lhs_dyn = curr.s_l * dyn_best_u256 * target_den_u;
            let rhs_dyn = (curr.n_l * target_num_u) << 64;
            let mut f_vec = smallvec::SmallVec::new();
            f_vec.extend_from_slice(&curr.factors);
            let step_index = step_counter.fetch_add(1, Ordering::Relaxed);
            tx.emit_trace_event(crate::trace::TraceEvent {
                work_unit_id,
                step_index,
                partition: Some(partition),
                factors: f_vec,
                n_l: curr.n_l,
                s_l: curr.s_l,
                reason: crate::trace::PruneReason::DynamicStarvation {
                    dynamic_best_achievable_fp,
                    lhs: lhs_dyn,
                    rhs: rhs_dyn,
                    tail_padded,
                },
                verification_status: "conditional: UALBF.QPN.AbundancyBound.abundancy_starvation (dynamic suffix bound assumed)",
            });
        }
        return false;
    }

    let factor_3_present = curr.factors.contains(&3);
    let factor_5_present = curr.factors.contains(&5);
    let factor_3_starved = partition == crate::obstruction::Mod3Partition::CoprimeTo3
        || (!factor_3_present && (curr.last_idx > max_idx_3));
    let factor_5_starved = !factor_5_present && (curr.last_idx > max_idx_5);
    let can_still_commit_3 = partition == crate::obstruction::Mod3Partition::DivisibleBy3
        && !factor_3_present
        && curr.last_idx <= max_idx_3;
    let can_still_commit_5 = !factor_5_present && curr.last_idx <= max_idx_5;

    let prasad_sunitha_bound = get_prasad_sunitha_bound();
    let baseline_proof_bound = get_min_prime_factors_proof_bound();
    let baseline_min_val = get_min_prime_factors();
    let div_5_coprime_3_bound = get_div_5_coprime_3_bound();
    // Universe-sound upper bound on remaining distinct odd prime factors fitting within target_bound.
    let remaining_components = max_allowed_universe;

    let hypothetical_len = curr.factors.len()
        + (usize::from(can_still_commit_3) + usize::from(can_still_commit_5))
            .max(remaining_components);
    let (baseline_min, is_coprime_15, is_coprime_3) = if factor_3_starved && factor_5_starved {
        (prasad_sunitha_bound, true, true)
    } else if factor_3_starved {
        (div_5_coprime_3_bound, false, true)
    } else {
        (baseline_min_val, false, false)
    };

    let ps_satisfied = hypothetical_len >= baseline_min;

    if !ps_satisfied {
        let verification_status = if is_coprime_15 {
            "lean: UALBF.Engine.prasad_sunitha_component_bound_qpn"
        } else if is_coprime_3 {
            "lean: UALBF.Engine.coprime_3_component_bound_qpn"
        } else if hypothetical_len < baseline_proof_bound {
            "lean: UALBF.Engine.baseline_component_bound_qpn"
        } else {
            "unproven: Hagis & Cohen (1982) 7-factor bound assumed for 3 | N"
        };
        if let Some(tx) = trace_tx {
            let mut f_vec = smallvec::SmallVec::new();
            f_vec.extend_from_slice(&curr.factors);
            let step_index = step_counter.fetch_add(1, Ordering::Relaxed);
            tx.emit_trace_event(crate::trace::TraceEvent {
                work_unit_id,
                step_index,
                partition: Some(partition),
                factors: f_vec,
                n_l: curr.n_l,
                s_l: curr.s_l,
                reason: crate::trace::PruneReason::MinFactors {
                    dynamic_min_factors: baseline_min,
                    curr_factors: curr.factors.len(),
                    remaining_components,
                },
                verification_status,
            });
        }
        return false;
    }

    // LLL lattice pruning (`crate::lattice::lll_prune_decision`) is excluded from certified search
    // paths because its SVP basis only covers remaining entries in the finite `components` slice
    // and does not bound the infinite tail of omitted prime powers above the prefix table.

    if curr.n_l >= *stop_threshold || curr.last_idx >= components.len() {
        let c = count.fetch_add(1, Ordering::Relaxed) + 1;
        let now_ms = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .unwrap()
            .as_millis() as u64;
        let last = LAST_TELEMETRY.load(std::sync::atomic::Ordering::Relaxed);
        if c.is_multiple_of(1024)
            && now_ms - last >= crate::profile::get_profile().engine_telemetry_interval_ms
            && LAST_TELEMETRY
                .compare_exchange(
                    last,
                    now_ms,
                    std::sync::atomic::Ordering::Relaxed,
                    std::sync::atomic::Ordering::Relaxed,
                )
                .is_ok()
        {
            if crate::lean_ffi::is_conjectural_active() {
                let ceiling = crate::lean_ffi::get_conjectural_max_log10_ceiling() as f64;
                let bits = 512 - curr.n_l.leading_zeros();
                let curr_log = (bits as f64) * std::f64::consts::LOG10_2;
                let remaining = if ceiling > curr_log {
                    ceiling - curr_log
                } else {
                    0.0
                };
                let pct_remaining = if ceiling > 0.0 {
                    (remaining / ceiling) * 100.0
                } else {
                    0.0
                };
                println!("PROGRESS|CONJECTURAL_DISTANCE|remaining_distance={:.4}|percentage_remaining={:.2}%", remaining, pct_remaining);
            }
            if let Some(r) = reporter {
                let pr = pruned_count.load(Ordering::Relaxed);
                let comp = completed_weight_scaled.load(Ordering::Relaxed);
                let ap = abundance_pruned.load(Ordering::Relaxed);

                let active = read_active_primes(active_primes);
                let active_count = active.len();
                let display = active
                    .iter()
                    .take(4)
                    .map(|x| x.to_string())
                    .collect::<Vec<_>>()
                    .join(", ");
                let active_str = if active_count > 4 {
                    format!("{}... ({} total)", display, active_count)
                } else {
                    display
                };

                let _ = r.send(crate::events::SearchEvent::StatusUpdate {
                    c,
                    total_weight_scaled,
                    comp,
                    pr,
                    active_str,
                    prefixes: c,
                    ap,
                });
            }
        }

        if let Some(tx) = trace_tx {
            let mut f_vec = smallvec::SmallVec::new();
            f_vec.extend_from_slice(&curr.factors);
            let step_index = step_counter.fetch_add(1, Ordering::Relaxed);
            tx.emit_trace_event(crate::trace::TraceEvent {
                work_unit_id,
                step_index,
                partition: Some(partition),
                factors: f_vec,
                n_l: curr.n_l,
                s_l: curr.s_l,
                reason: crate::trace::PruneReason::Raycast,
                verification_status: "diagnostic: handed off to ray casting (non-pruning)",
            });
        }
        let outcome = phase4_exact_ray_casting(
            curr,
            target_min,
            target_bound,
            illegal_valuations,
            pruned_count,
            math_interruptions,
            sigma_cache,
            reporter,
            max_idx_3,
            max_idx_5,
            components.len(),
        );
        return match outcome {
            RaycastOutcome::Handled => false,
            RaycastOutcome::Inconclusive => true,
        };
    }

    // At shallow depths, spawn parallel child tasks for work-stealing.
    // At deeper depths, use sequential push/pop to avoid allocation.

    true
}

#[allow(clippy::too_many_arguments)]
pub fn explore_prefix(
    start_bound: Option<&[u64]>,
    end_bound: Option<&[u64]>,
    curr: &mut Prefix,
    components: &[PrimePower],
    stop_threshold: &Uint,
    target_min: &Uint,
    target_bound: &Uint,
    illegal_valuations: &[(Int, Int)],
    suffix_abundance: &[u128],
    count: &AtomicUsize,
    pruned_count: &AtomicUsize,
    abundance_pruned: &AtomicUsize,
    boundary_pruned: &AtomicUsize,
    completed_weight_scaled: &AtomicUsize,
    math_interruptions: &AtomicUsize,
    total_weight_scaled: usize,
    active_primes: &Arc<[AtomicU64]>,
    depth: usize,
    sigma_cache: &SigmaCache,
    reporter: Option<&crossbeam_channel::Sender<crate::events::SearchEvent>>,
    max_idx_3: usize,
    max_idx_5: usize,
    lazy_cache: &crate::backbone::LazyFactorCache,
    backbone: &crate::backbone::SearchBackbone,
    trace_tx: Option<&crossbeam_channel::Sender<crate::trace::TraceEvent>>,
    work_unit_id: usize,
    partition: crate::obstruction::Mod3Partition,
) {
    let trace_sink = trace_tx.cloned().map(crate::trace::TraceSink::from_sender);
    explore_prefix_with_shutdown(
        start_bound,
        end_bound,
        curr,
        components,
        stop_threshold,
        target_min,
        target_bound,
        illegal_valuations,
        suffix_abundance,
        count,
        pruned_count,
        abundance_pruned,
        boundary_pruned,
        completed_weight_scaled,
        math_interruptions,
        total_weight_scaled,
        active_primes,
        depth,
        sigma_cache,
        reporter,
        max_idx_3,
        max_idx_5,
        lazy_cache,
        backbone,
        trace_sink.as_ref(),
        work_unit_id,
        partition,
        None,
    );
}

#[allow(clippy::too_many_arguments)]
pub fn explore_prefix_with_shutdown(
    start_bound: Option<&[u64]>,
    end_bound: Option<&[u64]>,
    curr: &mut Prefix,
    components: &[PrimePower],
    stop_threshold: &Uint,
    target_min: &Uint,
    target_bound: &Uint,
    illegal_valuations: &[(Int, Int)],
    suffix_abundance: &[u128],
    count: &AtomicUsize,
    pruned_count: &AtomicUsize,
    abundance_pruned: &AtomicUsize,
    boundary_pruned: &AtomicUsize,
    completed_weight_scaled: &AtomicUsize,
    math_interruptions: &AtomicUsize,
    total_weight_scaled: usize,
    active_primes: &Arc<[AtomicU64]>,
    depth: usize,
    sigma_cache: &SigmaCache,
    reporter: Option<&crossbeam_channel::Sender<crate::events::SearchEvent>>,
    max_idx_3: usize,
    max_idx_5: usize,
    lazy_cache: &crate::backbone::LazyFactorCache,
    backbone: &crate::backbone::SearchBackbone,
    trace_sink: Option<&crate::trace::TraceSink>,
    work_unit_id: usize,
    partition: crate::obstruction::Mod3Partition,
    shutdown_flag: Option<&std::sync::atomic::AtomicBool>,
) {
    explore_prefix_sequential(
        curr,
        components,
        stop_threshold,
        target_min,
        target_bound,
        illegal_valuations,
        suffix_abundance,
        count,
        pruned_count,
        abundance_pruned,
        boundary_pruned,
        completed_weight_scaled,
        math_interruptions,
        total_weight_scaled,
        active_primes,
        depth,
        sigma_cache,
        reporter,
        max_idx_3,
        max_idx_5,
        lazy_cache,
        backbone,
        trace_sink,
        start_bound,
        end_bound,
        work_unit_id,
        partition,
        shutdown_flag,
    );
}

#[allow(clippy::too_many_arguments)]
fn explore_prefix_sequential(
    curr: &mut Prefix,
    components: &[PrimePower],
    stop_threshold: &Uint,
    target_min: &Uint,
    target_bound: &Uint,
    illegal_valuations: &[(Int, Int)],
    suffix_abundance: &[u128],
    count: &AtomicUsize,
    pruned_count: &AtomicUsize,
    abundance_pruned: &AtomicUsize,
    boundary_pruned: &AtomicUsize,
    completed_weight_scaled: &AtomicUsize,
    math_interruptions: &AtomicUsize,
    total_weight_scaled: usize,
    active_primes: &Arc<[AtomicU64]>,
    _depth: usize,
    sigma_cache: &SigmaCache,
    reporter: Option<&crossbeam_channel::Sender<crate::events::SearchEvent>>,
    max_idx_3: usize,
    max_idx_5: usize,
    lazy_cache: &crate::backbone::LazyFactorCache,
    backbone: &crate::backbone::SearchBackbone,
    trace_sink: Option<&crate::trace::TraceSink>,
    start_bound: Option<&[u64]>,
    end_bound: Option<&[u64]>,
    work_unit_id: usize,
    partition: crate::obstruction::Mod3Partition,
    shutdown_flag: Option<&std::sync::atomic::AtomicBool>,
) {
    let mut ctx = DfsContext {
        curr,
        components,
        stop_threshold,
        target_min,
        target_bound,
        illegal_valuations,
        suffix_abundance,
        count,
        pruned_count,
        abundance_pruned,
        boundary_pruned,
        completed_weight_scaled,
        math_interruptions,
        total_weight_scaled,
        active_primes,
        sigma_cache,
        reporter,
        max_idx_3,
        max_idx_5,
        lazy_cache,
        backbone,
        saved_states: Vec::with_capacity(64),
        dyn_min_factors: 0,
        should_explore_memo: false,
        trace_tx: None,
        trace_sink,
        start_bound,
        end_bound,
        work_unit_id,
        step_counter: AtomicU64::new(0),
        shutdown_flag,
        partition,
    };

    let ctx_ptr = &mut ctx as *mut DfsContext as u64;
    crate::lean_ffi::initialize_lean_runtime();
    unsafe {
        crate::lean_ffi::ualbf_dfs_loop(ctx_ptr, std::ptr::null_mut());
    }
}

/// Typed outcome for lazy factorization failures in [`resolve_lazy_factors`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LazyFactorError {
    /// A prime factor is proven to be congruent to 5 or 7 modulo 8 (valid mathematical prune).
    Mod8Obstruction,
    /// An unresolved composite cofactor could not be completely factored (coverage gap).
    FactorizationIncomplete,
}

/// Resolve and cache extra prime factors required by a PrimePower's rho remainders.
///
/// Computes and returns a sorted list of extra prime `Uint` factors for every remainder listed in
/// `comp.needs_rho`. Results are cached in `cache_slot` so subsequent calls return the same
/// computed value.
///
/// # Returns
///
/// - `Ok(Vec<Uint>)` with the sorted extra prime factors when factorization succeeds and all
///   factors satisfy the modulo-8 admissibility condition.
/// - `Err(LazyFactorError::Mod8Obstruction)` if any discovered prime factor is `5` or `7`
///   modulo `8`.
/// - `Err(LazyFactorError::FactorizationIncomplete)` if an unresolved cofactor from a partial or
///   failed factorization is not proven prime.
///
/// # Examples
///
/// ```no_run
/// // Example (illustrative): a PrimePower with no rho needs returns an empty vector.
/// let comp = PrimePower { needs_rho: Vec::new(), /* other fields omitted */ };
/// let slot: std::sync::OnceLock<Result<Vec<Uint>, LazyFactorError>> = std::sync::OnceLock::new();
/// let extra = resolve_lazy_factors(&comp, &slot).unwrap();
/// assert!(extra.is_empty());
/// ```
pub fn resolve_lazy_factors(
    comp: &PrimePower,
    cache_slot: &std::sync::OnceLock<Result<Vec<Uint>, LazyFactorError>>,
) -> Result<Vec<Uint>, LazyFactorError> {
    cache_slot
        .get_or_init(|| {
            if comp.needs_rho.is_empty() {
                return Ok(Vec::new());
            }
            let mut extra = Vec::new();
            for &rem in &comp.needs_rho {
                let fact_res = crate::math_utils::rho_factor_u256(rem);

                // Validate known prime factors
                let factors = fact_res.factors();
                for &q in factors {
                    use crate::residue::IsValidMod8;
                    if !q.is_valid_mod_8() {
                        return Err(LazyFactorError::Mod8Obstruction);
                    }
                }
                extra.extend_from_slice(factors);

                // Handle unresolved cofactors for incomplete factorizations
                match fact_res {
                    crate::math_utils::FactorizationResult::Complete(_) => {
                        // All factors were found and validated above.
                    }
                    crate::math_utils::FactorizationResult::Partial { remaining, .. } => {
                        // Verify cofactor primality
                        if !crate::math_utils::verified_is_prime(remaining) {
                            return Err(LazyFactorError::FactorizationIncomplete);
                        }
                        // Validate modulo-8 congruence
                        use crate::residue::IsValidMod8;
                        if !remaining.is_valid_mod_8() {
                            return Err(LazyFactorError::Mod8Obstruction);
                        }
                        // Integrate prime cofactor
                        extra.push(remaining);
                    }
                    crate::math_utils::FactorizationResult::Failure(u) => {
                        // Verify cofactor primality
                        if !crate::math_utils::verified_is_prime(u) {
                            return Err(LazyFactorError::FactorizationIncomplete);
                        }
                        // Validate modulo-8 congruence
                        use crate::residue::IsValidMod8;
                        if !u.is_valid_mod_8() {
                            return Err(LazyFactorError::Mod8Obstruction);
                        }
                        // Integrate prime cofactor
                        extra.push(u);
                    }
                }
            }
            extra.sort_unstable();
            Ok(extra)
        })
        .clone()
}

// ---- LEAN ORCHESTRATION ----

pub struct DfsContext<'a> {
    pub curr: &'a mut Prefix,
    pub components: &'a [PrimePower],
    pub stop_threshold: &'a Uint,
    pub target_min: &'a Uint,
    pub target_bound: &'a Uint,
    pub illegal_valuations: &'a [(Int, Int)],
    pub suffix_abundance: &'a [u128],
    pub count: &'a AtomicUsize,
    pub pruned_count: &'a AtomicUsize,
    pub abundance_pruned: &'a AtomicUsize,
    pub boundary_pruned: &'a AtomicUsize,
    pub completed_weight_scaled: &'a AtomicUsize,
    pub math_interruptions: &'a AtomicUsize,
    pub total_weight_scaled: usize,
    pub active_primes: &'a Arc<[AtomicU64]>,
    pub sigma_cache: &'a SigmaCache,
    pub reporter: Option<&'a crossbeam_channel::Sender<crate::events::SearchEvent>>,
    pub max_idx_3: usize,
    pub max_idx_5: usize,
    pub lazy_cache: &'a crate::backbone::LazyFactorCache,
    pub backbone: &'a crate::backbone::SearchBackbone,
    pub saved_states: Vec<crate::state::PrefixStateSnapshot>,
    #[allow(dead_code)] // Retained in DfsContext layout for FFI/memoization compatibility.
    pub dyn_min_factors: u32,
    #[allow(dead_code)] // Retained in DfsContext layout for FFI/memoization compatibility.
    pub should_explore_memo: bool,
    pub trace_tx: Option<crossbeam_channel::Sender<crate::trace::TraceEvent>>,
    pub trace_sink: Option<&'a crate::trace::TraceSink>,
    pub start_bound: Option<&'a [u64]>,
    pub end_bound: Option<&'a [u64]>,
    pub work_unit_id: usize,
    pub step_counter: std::sync::atomic::AtomicU64,
    pub shutdown_flag: Option<&'a std::sync::atomic::AtomicBool>,
    pub partition: crate::obstruction::Mod3Partition,
}

/// Typed reference wrapper around a validated `DfsContext`.
/// Encapsulates non-null and alignment checks via `NonNullContext`.
pub struct DfsContextRef<'a> {
    ctx: &'a mut DfsContext<'a>,
}

impl<'a> std::fmt::Debug for DfsContextRef<'a> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("DfsContextRef")
            .field("n_l", &self.n_l())
            .field("s_l", &self.s_l())
            .field("last_idx", &self.last_idx())
            .field("factors", &self.factors())
            .field("saved_states_len", &self.saved_states_len())
            .finish()
    }
}

impl<'a> DfsContextRef<'a> {
    /// Validates `handle` non-nullness and pointer alignment via `NonNullContext`,
    /// returning `Some(DfsContextRef)` if valid, or `None` otherwise.
    #[inline(always)]
    pub fn from_handle(handle: u64) -> Option<Self> {
        let nn = crate::ffi_boundary::NonNullContext::<DfsContext>::from_u64(handle)?;
        let ctx = unsafe { nn.as_mut()? };
        Some(Self { ctx })
    }

    /// Accesses `n_l` property from the encapsulated search context.
    #[inline(always)]
    pub fn n_l(&self) -> Uint {
        self.ctx.curr.n_l
    }

    /// Accesses `s_l` property from the encapsulated search context.
    #[inline(always)]
    pub fn s_l(&self) -> Uint {
        self.ctx.curr.s_l
    }

    /// Accesses `last_idx` property from the encapsulated search context.
    #[inline(always)]
    pub fn last_idx(&self) -> usize {
        self.ctx.curr.last_idx
    }

    /// Accesses `factors` property slice from the encapsulated search context.
    #[inline(always)]
    pub fn factors(&self) -> &[u64] {
        &self.ctx.curr.factors
    }

    /// Accesses number of saved state snapshots from the encapsulated search context.
    #[inline(always)]
    pub fn saved_states_len(&self) -> usize {
        self.ctx.saved_states.len()
    }

    /// Returns a shared reference to the active BitSet.
    #[cfg(test)]
    #[inline(always)]
    pub fn bit_set(&self) -> &crate::state::BitSet {
        &self.ctx.curr.active_mask
    }

    /// Returns a mutable reference to the active BitSet for in-place bit operations.
    #[cfg(test)]
    #[inline(always)]
    pub fn bit_set_mut(&mut self) -> &mut crate::state::BitSet {
        &mut self.ctx.curr.active_mask
    }

    /// Mutates the active BitSet in-place with a mask, recording cleared bits in `diff_out`.
    #[cfg(test)]
    #[inline(always)]
    pub fn intersect_bit_set(
        &mut self,
        mask: &[u64],
        diff_out: &mut smallvec::SmallVec<[u64; 16]>,
    ) {
        self.ctx
            .curr
            .active_mask
            .intersect_with_undo(mask, diff_out);
    }

    /// Reverts a bit set intersection in-place using the recorded cleared bits.
    #[cfg(test)]
    #[inline(always)]
    pub fn undo_intersect_bit_set(&mut self, diff: &[u64]) {
        self.ctx.curr.active_mask.undo_intersect(diff);
    }

    /// Returns a direct shared reference to the underlying `DfsContext`.
    #[inline(always)]
    pub fn get_ref(&self) -> &DfsContext<'a> {
        self.ctx
    }
}

pub fn __rust_dfs_get_components_len(ctx: u64) -> u32 {
    let Some(ctx_ref) = DfsContextRef::from_handle(ctx) else {
        return 0;
    };
    let dfs_ctx = ctx_ref.get_ref();
    if dfs_ctx
        .shutdown_flag
        .is_some_and(|flag| flag.load(Ordering::Relaxed))
    {
        return 0;
    }
    dfs_ctx.components.len() as u32
}

pub fn __rust_dfs_get_curr_last_idx(ctx: u64) -> u32 {
    let Some(ctx_ref) = DfsContextRef::from_handle(ctx) else {
        return 0;
    };
    ctx_ref.last_idx() as u32
}

pub fn __rust_dfs_try_push(ctx: u64, i: u32) -> bool {
    let Some(ctx_handle) = crate::ffi_boundary::NonNullContext::<DfsContext>::from_u64(ctx) else {
        return false;
    };
    let dfs_ctx = unsafe {
        match ctx_handle.as_mut() {
            Some(r) => r,
            None => return false,
        }
    };
    if dfs_ctx
        .shutdown_flag
        .is_some_and(|flag| flag.load(Ordering::Relaxed))
    {
        return false;
    }
    let i = i as usize;
    if i >= dfs_ctx.components.len() {
        return false;
    }
    let comp = &dfs_ctx.components[i];

    // Enforce disjoint Mod3Partition invariants at push time:
    // - DivisibleBy3 requires p = 3 at the root prefix.
    // - CoprimeTo3 forbids p = 3 at any depth.
    if dfs_ctx.partition == crate::obstruction::Mod3Partition::DivisibleBy3
        && dfs_ctx.curr.factors.is_empty()
        && comp.p != 3
    {
        return false;
    }
    if dfs_ctx.partition == crate::obstruction::Mod3Partition::CoprimeTo3 && comp.p == 3 {
        return false;
    }

    // RANGE PRUNING
    if dfs_ctx.start_bound.is_some() || dfs_ctx.end_bound.is_some() {
        let candidate_len = dfs_ctx.curr.factors.len() + 1;
        let mut is_valid = true;

        if let Some(s) = dfs_ctx.start_bound {
            let mut cmp = std::cmp::Ordering::Equal;
            for j in 0..candidate_len {
                let p_val = if j < dfs_ctx.curr.factors.len() {
                    dfs_ctx.curr.factors[j]
                } else {
                    comp.p
                };
                if j >= s.len() {
                    cmp = std::cmp::Ordering::Greater;
                    break;
                }
                let s_val = s[j];
                if p_val < s_val {
                    cmp = std::cmp::Ordering::Less;
                    break;
                }
                if p_val > s_val {
                    cmp = std::cmp::Ordering::Greater;
                    break;
                }
            }
            if cmp == std::cmp::Ordering::Less {
                is_valid = false;
            }
        }

        if is_valid {
            if let Some(e) = dfs_ctx.end_bound {
                let mut cmp = std::cmp::Ordering::Equal;
                for j in 0..candidate_len {
                    let p_val = if j < dfs_ctx.curr.factors.len() {
                        dfs_ctx.curr.factors[j]
                    } else {
                        comp.p
                    };
                    if j >= e.len() {
                        cmp = std::cmp::Ordering::Greater;
                        break;
                    }
                    let e_val = e[j];
                    if p_val < e_val {
                        cmp = std::cmp::Ordering::Less;
                        break;
                    }
                    if p_val > e_val {
                        cmp = std::cmp::Ordering::Greater;
                        break;
                    }
                }
                if cmp == std::cmp::Ordering::Greater
                    || (cmp == std::cmp::Ordering::Equal && candidate_len >= e.len())
                {
                    is_valid = false;
                }
            }
        }

        if !is_valid {
            dfs_ctx.boundary_pruned.fetch_add(1, Ordering::Relaxed);
            return false;
        }
    }

    if dfs_ctx.curr.factors.contains(&comp.p) {
        return false;
    }

    let extra_factors = match resolve_lazy_factors(comp, &dfs_ctx.lazy_cache[i]) {
        Ok(factors) => factors,
        Err(LazyFactorError::Mod8Obstruction) => return false,
        Err(LazyFactorError::FactorizationIncomplete) => {
            dfs_ctx.math_interruptions.fetch_add(1, Ordering::Relaxed);
            return false;
        }
    };

    let Some(next_n_l) = dfs_ctx.curr.n_l.checked_mul(comp.val) else {
        return false;
    };
    if next_n_l > *dfs_ctx.target_bound {
        return false;
    }
    if crate::lean_ffi::is_conjectural_active() {
        let conjectural_limit = get_conjectural_limit();
        if next_n_l > conjectural_limit {
            return false;
        }
    }

    let Some(next_s_l) = dfs_ctx.curr.s_l.checked_mul(comp.sigma) else {
        dfs_ctx.math_interruptions.fetch_add(1, Ordering::Relaxed);
        return false;
    };

    let row = &dfs_ctx.backbone.compatibility_matrix[i];
    dfs_ctx
        .saved_states
        .push(dfs_ctx.curr.capture_state_and_intersect(row));
    dfs_ctx.curr.n_l = next_n_l;
    dfs_ctx.curr.s_l = next_s_l;
    let comp_sigma_mod24 = (comp.sigma % Uint::from_u64(24)).as_u32();
    dfs_ctx.curr.sigma_mod24 = (dfs_ctx.curr.sigma_mod24 * comp_sigma_mod24) % 24;
    dfs_ctx.curr.last_idx = i + 1;
    dfs_ctx.curr.factors.push(comp.p);
    dfs_ctx
        .curr
        .sigma_factors
        .extend_from_slice(&comp.sigma_factors);
    dfs_ctx.curr.sigma_factors.extend_from_slice(&extra_factors);
    // Don't forget to push sigma_factors_u64 for the sequential engine
    for sf in &comp.sigma_factors {
        if *sf <= Uint::from_u128(u64::MAX as u128) {
            dfs_ctx.curr.sigma_factors_u64.push(sf.as_u64());
        }
    }
    for sf in &extra_factors {
        if *sf <= Uint::from_u128(u64::MAX as u128) {
            dfs_ctx.curr.sigma_factors_u64.push(sf.as_u64());
        }
    }
    true
}

pub fn __rust_dfs_pop(ctx: u64) {
    let Some(ctx_handle) = crate::ffi_boundary::NonNullContext::<DfsContext>::from_u64(ctx) else {
        return;
    };
    let dfs_ctx = unsafe {
        match ctx_handle.as_mut() {
            Some(r) => r,
            None => return,
        }
    };
    if let Some(parent) = dfs_ctx.saved_states.pop() {
        dfs_ctx.curr.restore_state(&parent);
    }
}

pub fn __rust_dfs_get_prasad_sunitha_info(ctx: u64) -> u32 {
    let Some(ctx_ref) = DfsContextRef::from_handle(ctx) else {
        return 0;
    };
    let dfs_ctx = ctx_ref.get_ref();
    let curr = &dfs_ctx.curr;
    let mut info = 0;
    if curr.factors.contains(&3) {
        info |= 1;
    }
    if curr.factors.contains(&5) {
        info |= 2;
    }
    if dfs_ctx.partition == crate::obstruction::Mod3Partition::CoprimeTo3
        || curr.last_idx > dfs_ctx.max_idx_3
    {
        info |= 4;
    }
    if curr.last_idx > dfs_ctx.max_idx_5 {
        info |= 8;
    }
    info
}

pub fn __rust_dfs_check_evaluate(ctx: u64, _baseline_min: u32) -> bool {
    let Some(ctx_handle) = crate::ffi_boundary::NonNullContext::<DfsContext>::from_u64(ctx) else {
        return false;
    };
    let dfs_ctx = unsafe {
        match ctx_handle.as_mut() {
            Some(r) => r,
            None => return false,
        }
    };
    if dfs_ctx
        .shutdown_flag
        .is_some_and(|flag| flag.load(Ordering::Relaxed))
    {
        return false;
    }

    check_and_evaluate_node(
        dfs_ctx.curr,
        dfs_ctx.components,
        dfs_ctx.stop_threshold,
        dfs_ctx.target_min,
        dfs_ctx.target_bound,
        dfs_ctx.illegal_valuations,
        dfs_ctx.suffix_abundance,
        dfs_ctx.count,
        dfs_ctx.pruned_count,
        dfs_ctx.abundance_pruned,
        dfs_ctx.completed_weight_scaled,
        dfs_ctx.math_interruptions,
        dfs_ctx.total_weight_scaled,
        dfs_ctx.active_primes,
        dfs_ctx.sigma_cache,
        dfs_ctx.reporter,
        dfs_ctx.max_idx_3,
        dfs_ctx.max_idx_5,
        dfs_ctx.backbone,
        dfs_ctx
            .trace_sink
            .map(|s| s as &dyn crate::trace::TraceEmitter)
            .or_else(|| {
                dfs_ctx
                    .trace_tx
                    .as_ref()
                    .map(|tx| tx as &dyn crate::trace::TraceEmitter)
            }),
        dfs_ctx.work_unit_id,
        &dfs_ctx.step_counter,
        dfs_ctx.partition,
    )
}
static LAST_TELEMETRY: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
static CONJECTURAL_LIMIT: std::sync::OnceLock<Uint> = std::sync::OnceLock::new();

pub fn get_conjectural_limit() -> Uint {
    *CONJECTURAL_LIMIT.get_or_init(|| {
        Uint::from_u64(10).pow(crate::lean_ffi::get_conjectural_max_log10_ceiling())
    })
}

fn cert_is_prime(n: u64) -> bool {
    if n < 2 {
        return false;
    }
    if n == 2 {
        return true;
    }
    if n.is_multiple_of(2) {
        return false;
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

fn cert_isqrt_u128(n: u128) -> u64 {
    if n == 0 {
        return 0;
    }
    let mut x = (n as f64).sqrt() as u128;
    while (x + 1).saturating_mul(x + 1) <= n {
        x += 1;
    }
    while x.saturating_mul(x) > n {
        x -= 1;
    }
    x as u64
}

/// Maximum supported in-memory bound for `--emit-proof-tree` (10^18).
pub const PROOF_TREE_MAX_BOUND: u128 = 1_000_000_000_000_000_000;

/// Structured errors returned during bounded proof-tree emission.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ProofTreeError {
    Interrupted {
        nodes_visited: u64,
        leaves_pruned: u64,
    },
    ArithmeticOverflow {
        context: &'static str,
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
                    "u128 arithmetic overflow during proof-tree emission ({})",
                    context
                )
            }
        }
    }
}

impl std::error::Error for ProofTreeError {}

fn cert_sigma_prime_pow(p: u64, k: u32) -> Option<u128> {
    let mut acc = 1u128;
    for _ in 0..k {
        acc = acc.checked_mul(u128::from(p))?.checked_add(1)?;
    }
    Some(acc)
}

fn cert_sigma_nat(n: u128) -> Option<u128> {
    if n == 0 {
        return Some(0);
    }
    let mut sum = 0u128;
    let mut d = 1u128;
    while d.checked_mul(d).is_some_and(|sq| sq <= n) {
        if n.is_multiple_of(d) {
            sum = sum.checked_add(d)?;
            let q = n / d;
            if q != d {
                sum = sum.checked_add(q)?;
            }
        }
        d = d.checked_add(1)?;
    }
    Some(sum)
}

fn cert_find_bad_mod8_prime_factor(mut s: u128) -> Option<u64> {
    let mut d = 2u128;
    while d.saturating_mul(d) <= s {
        if s.is_multiple_of(d) {
            let q = d as u64;
            if q != 2 && (q % 8 == 5 || q % 8 == 7) {
                return Some(q);
            }
            while s.is_multiple_of(d) {
                s /= d;
            }
        }
        d += if d == 2 { 1 } else { 2 };
    }
    if s > 1 && s <= u64::MAX as u128 {
        let q = s as u64;
        if q != 2 && (q % 8 == 5 || q % 8 == 7) {
            return Some(q);
        }
    }
    None
}

#[inline]
fn cert_next_odd(n: u64) -> u64 {
    if n % 2 == 1 {
        n
    } else {
        n.saturating_add(1)
    }
}

#[inline]
fn cert_iroot4_u128(n: u128) -> u64 {
    let s = cert_isqrt_u128(n);
    cert_isqrt_u128(u128::from(s))
}

fn cert_uint_isqrt(n: Uint) -> Uint {
    if n <= Uint::one() {
        return n;
    }
    let bit_len = (512usize).saturating_sub(n.leading_zeros() as usize);
    let mut x = Uint::one() << bit_len.div_ceil(2);
    loop {
        let next = (x + n / x) >> 1;
        if next >= x {
            return x;
        }
        x = next;
    }
}

#[derive(Clone, Debug)]
struct CertBranchState {
    exact_vals: Vec<(u64, u32)>,
    prefix_prod: u128,
    sigma_prefix: u128,
    excluded: Vec<u64>,
    higher_divs: Vec<(u64, u32)>,
    min_prime: u64,
}

impl CertBranchState {
    fn root() -> Self {
        Self {
            exact_vals: Vec::new(),
            prefix_prod: 1,
            sigma_prefix: 1,
            excluded: Vec::new(),
            higher_divs: Vec::new(),
            min_prime: 3,
        }
    }

    fn forced_div(&self) -> Option<u128> {
        let mut acc = self.prefix_prod;
        for &(p, k) in &self.higher_divs {
            let pk = u128::from(p).checked_pow(k)?;
            acc = acc.checked_mul(pk)?;
        }
        Some(acc)
    }

    fn has_exact_prime(&self, p: u64) -> bool {
        self.exact_vals.iter().any(|&(q, _)| q == p)
    }

    fn has_excluded(&self, p: u64) -> bool {
        self.excluded.contains(&p)
    }

    fn prime_divides(&self, p: u64) -> bool {
        self.has_exact_prime(p) || self.higher_divs.iter().any(|&(q, _)| q == p)
    }

    fn all_odd_primes_decided_below(&self, p: u64) -> bool {
        let mut q = cert_next_odd(self.min_prime);
        while q < p {
            if cert_is_prime(q) && !self.has_exact_prime(q) && !self.has_excluded(q) {
                return false;
            }
            match q.checked_add(2) {
                Some(nq) => q = nq,
                None => break,
            }
        }
        true
    }

    fn advance_min_prime(&self, p: u64) -> u64 {
        if p >= self.min_prime && self.all_odd_primes_decided_below(p) {
            p.saturating_add(2)
        } else {
            self.min_prime
        }
    }

    fn with_excluded(&self, p: u64) -> Self {
        let mut next = self.clone();
        next.min_prime = self.advance_min_prime(p);
        next.excluded.push(p);
        next
    }

    fn with_exact(&self, p: u64, e: u32) -> Result<Self, ProofTreeError> {
        let two_e = e.checked_mul(2).ok_or(ProofTreeError::ArithmeticOverflow {
            context: "with_exact exponent 2*e",
        })?;
        let p_pow = u128::from(p)
            .checked_pow(two_e)
            .ok_or(ProofTreeError::ArithmeticOverflow {
                context: "with_exact p^(2e)",
            })?;
        let prefix_prod =
            self.prefix_prod
                .checked_mul(p_pow)
                .ok_or(ProofTreeError::ArithmeticOverflow {
                    context: "with_exact prefix_prod * p^(2e)",
                })?;
        let sigma_pe =
            cert_sigma_prime_pow(p, two_e).ok_or(ProofTreeError::ArithmeticOverflow {
                context: "with_exact sigma(p^(2e))",
            })?;
        let sigma_prefix =
            self.sigma_prefix
                .checked_mul(sigma_pe)
                .ok_or(ProofTreeError::ArithmeticOverflow {
                    context: "with_exact sigma_prefix * sigma(p^(2e))",
                })?;

        let mut next = self.clone();
        next.min_prime = self.advance_min_prime(p);
        next.exact_vals.push((p, e));
        next.prefix_prod = prefix_prod;
        next.sigma_prefix = sigma_prefix;
        next.higher_divs.retain(|&(q, _)| q != p);
        Ok(next)
    }

    fn with_higher(&self, p: u64, e: u32) -> Result<Self, ProofTreeError> {
        let next_exp = e.checked_mul(2).and_then(|v| v.checked_add(2)).ok_or(
            ProofTreeError::ArithmeticOverflow {
                context: "with_higher exponent 2*e + 2",
            },
        )?;
        let mut next = self.clone();
        next.min_prime = self.advance_min_prime(p);
        next.higher_divs.retain(|&(q, _)| q != p);
        next.higher_divs.push((p, next_exp));
        Ok(next)
    }

    fn with_min_prime_choice(&self, p: u64) -> Self {
        let mut next = self.clone();
        next.higher_divs.retain(|&(q, _)| q != p);
        next.higher_divs.push((p, 2));
        next.min_prime = self.min_prime.max(p.saturating_add(2));
        next
    }

    fn with_min_prime(&self, new_min: u64) -> Self {
        let mut next = self.clone();
        next.min_prime = self.min_prime.max(new_min);
        next
    }
}

/// Checks whether `AbundancyTailBound { k_max }` holds for `state` at `bound`
/// using exact 512-bit integer arithmetic matching `UALBF.Certificate.checkLeaf`.
fn cert_find_abundancy_tail_kmax(state: &CertBranchState, bound: u128) -> Option<u32> {
    let m = cert_next_odd(state.min_prime);
    if m < 3 {
        return None;
    }
    let forced = state.forced_div()?;
    if forced > bound {
        return None;
    }

    let bound_u = Uint::from_u128(bound);
    let mut sq_prod = Uint::from_u128(forced);
    let mut k_max: u32 = 0;

    // Find smallest k_max such that forced * oddSqProd(m, k_max + 1) > bound.
    loop {
        let odd_val = m.checked_add(2u64.checked_mul(u64::from(k_max))?)?;
        let odd_sq = Uint::from_u64(odd_val) * Uint::from_u64(odd_val);
        let next_sq = sq_prod.checked_mul(odd_sq)?;
        if next_sq > bound_u {
            break;
        }
        sq_prod = next_sq;
        k_max = k_max.checked_add(1)?;
        if k_max > 64 {
            return None;
        }
    }

    let mut a_num = Uint::from_u128(state.sigma_prefix);
    let mut a_den = Uint::from_u128(state.prefix_prod);
    for &(p, _) in &state.higher_divs {
        a_num = a_num.checked_mul(Uint::from_u64(p))?;
        a_den = a_den.checked_mul(Uint::from_u64(p - 1))?;
    }
    for j in 0..k_max {
        let odd_val = m.checked_add(2u64.checked_mul(u64::from(j))?)?;
        a_num = a_num.checked_mul(Uint::from_u64(odd_val))?;
        a_den = a_den.checked_mul(Uint::from_u64(odd_val - 1))?;
    }

    let two_den = a_den.checked_mul(Uint::from_u64(2))?;
    if a_num <= two_den {
        Some(k_max)
    } else {
        None
    }
}

/// Exact single-prime quadratic refutation matching `noSinglePrimeSquareSolution` in Lean 4.
fn cert_no_single_prime_square_solution(
    state: &CertBranchState,
    bound: u128,
    m: u64,
) -> Option<bool> {
    let s = state.sigma_prefix;
    if s == 0 {
        return Some(false);
    }
    let two_nl = state.prefix_prod.checked_mul(2)?;
    if s >= two_nl {
        return Some(true);
    }
    let a = two_nl - s;
    let s_u = Uint::from_u128(s);
    let a_u = Uint::from_u128(a);
    let disc = s_u.checked_mul(s_u)?.checked_add(
        Uint::from_u64(4)
            .checked_mul(a_u)?
            .checked_mul(Uint::from_u128(s - 1))?,
    )?;
    let r = cert_uint_isqrt(disc);
    if r * r != disc {
        return Some(true);
    }
    let two_a = Uint::from_u64(2).checked_mul(a_u)?;
    let numer = s_u.checked_add(r)?;
    if numer % two_a != Uint::zero() {
        return Some(true);
    }
    let q_u = numer / two_a;
    let q = match q_u.try_as_u64() {
        Some(v) => v,
        None => return Some(true),
    };
    let q_sq_exceeds = u128::from(q)
        .checked_mul(u128::from(q))
        .and_then(|q2| state.prefix_prod.checked_mul(q2))
        .is_none_or(|n| n > bound);
    Some(
        q < m
            || q_sq_exceeds
            || !(cert_is_prime(q) && q % 2 == 1)
            || state.has_exact_prime(q)
            || state.has_excluded(q),
    )
}

/// Checks whether `SinglePrimeQuadratic` holds for `state` at `bound`.
fn cert_check_single_prime_quadratic(state: &CertBranchState, bound: u128) -> bool {
    if !state.higher_divs.is_empty() {
        return false;
    }
    let m = cert_next_odd(state.min_prime);
    if m < 3 {
        return false;
    }
    let m_u128 = u128::from(m);
    let m4_exceeds = m_u128
        .checked_pow(4)
        .and_then(|m4| state.prefix_prod.checked_mul(m4))
        .is_none_or(|n| n > bound);
    if !m4_exceeds {
        return false;
    }
    let not_self_qpn = state
        .prefix_prod
        .checked_mul(2)
        .and_then(|v| v.checked_add(1))
        .is_none_or(|rhs| state.sigma_prefix != rhs);
    not_self_qpn && cert_no_single_prime_square_solution(state, bound, m).unwrap_or(false)
}

/// Checks whether `TwoPrimeTerminal { p_max }` holds for `state` at `bound`
/// when `p_max - m <= max_span`.
fn cert_check_two_prime_terminal(
    state: &CertBranchState,
    bound: u128,
    max_span: u64,
) -> Option<u64> {
    if !state.higher_divs.is_empty() {
        return None;
    }
    let m = cert_next_odd(state.min_prime);
    if m < 3 {
        return None;
    }
    let m_u128 = u128::from(m);
    let m6_exceeds = m_u128
        .checked_pow(6)
        .and_then(|m6| state.prefix_prod.checked_mul(m6))
        .is_none_or(|n| n > bound);
    if !m6_exceeds {
        return None;
    }
    let p_max = cert_iroot4_u128(bound / state.prefix_prod);
    if p_max >= m && p_max - m > max_span {
        return None;
    }
    // Verify `(p_max + 1)^4 * prefix_prod > bound`.
    let p_next_u = u128::from(p_max.checked_add(1)?);
    let p_next4_exceeds = p_next_u
        .checked_pow(4)
        .and_then(|v| state.prefix_prod.checked_mul(v))
        .is_none_or(|n| n > bound);
    if !p_next4_exceeds {
        return None;
    }
    let not_self_qpn = state
        .prefix_prod
        .checked_mul(2)
        .and_then(|v| v.checked_add(1))
        .is_none_or(|rhs| state.sigma_prefix != rhs);
    if !not_self_qpn || !cert_no_single_prime_square_solution(state, bound, m).unwrap_or(false) {
        return None;
    }

    let mut p = m;
    while p <= p_max {
        if cert_is_prime(p) && !state.has_exact_prime(p) && !state.has_excluded(p) {
            let child_state = state.with_exact(p, 1).ok()?;
            if !cert_no_single_prime_square_solution(&child_state, bound, p + 2).unwrap_or(false) {
                return None;
            }
            let p4_u = u128::from(p).checked_pow(4);
            let p4_ok = match p4_u.and_then(|v| state.prefix_prod.checked_mul(v)) {
                None => true,
                Some(n_p4) if n_p4 > bound => true,
                Some(n_p4) => {
                    let s_p4 = cert_sigma_prime_pow(p, 4)?;
                    let lhs = state.sigma_prefix.checked_mul(s_p4);
                    let rhs = n_p4.checked_mul(2).and_then(|v| v.checked_add(1));
                    lhs != rhs
                }
            };
            if !p4_ok {
                return None;
            }
        }
        match p.checked_add(2) {
            Some(np) => p = np,
            None => break,
        }
    }
    Some(p_max)
}

/// Computes the dynamic next-prime upper bound `p_max` where setting `min_prime = p_max + 1`
/// immediately closes the remaining infinite tail via `AbundancyTailBound`.
/// Returns `Some(p_max)` when `p_max >= m` and `p_max - m <= max_span`.
fn cert_dynamic_next_prime_upper_bound(
    state: &CertBranchState,
    bound: u128,
    max_span: u64,
) -> Option<u64> {
    let m = cert_next_odd(state.min_prime);
    if m < 3 || !state.higher_divs.is_empty() {
        return None;
    }
    let z_max = cert_isqrt_u128(bound / state.prefix_prod);
    let hi_cap = z_max.min(m.saturating_add(max_span));
    if hi_cap < m {
        return None;
    }
    // Check if the tail at `hi_cap + 1` closes via `AbundancyTailBound`.
    cert_find_abundancy_tail_kmax(&state.with_min_prime(hi_cap.saturating_add(1)), bound)?;
    // Binary search for the smallest `p_max` in `[m, hi_cap]` whose tail closes.
    let mut lo = m;
    let mut hi = hi_cap;
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        if cert_find_abundancy_tail_kmax(&state.with_min_prime(mid.saturating_add(1)), bound)
            .is_some()
        {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    // Tighten `lo` down to the largest odd integer <= lo (if lo is even, lo - 1 has the same nextOdd).
    let p_max = if lo.is_multiple_of(2) && lo > m {
        lo - 1
    } else {
        lo
    };
    if cert_find_abundancy_tail_kmax(&state.with_min_prime(p_max.saturating_add(1)), bound)
        .is_some()
    {
        Some(p_max)
    } else {
        Some(lo)
    }
}

struct ProofTreeBuildCtx<'a> {
    shutdown_flag: Option<&'a std::sync::atomic::AtomicBool>,
    nodes_visited: u64,
    leaves_pruned: u64,
    start_time: std::time::Instant,
    last_progress_log: std::time::Instant,
    progress_interval: std::time::Duration,
    emit_progress: bool,
}

impl<'a> ProofTreeBuildCtx<'a> {
    fn new(shutdown_flag: Option<&'a std::sync::atomic::AtomicBool>, emit_progress: bool) -> Self {
        let now = std::time::Instant::now();
        Self {
            shutdown_flag,
            nodes_visited: 0,
            leaves_pruned: 0,
            start_time: now,
            last_progress_log: now,
            progress_interval: std::time::Duration::from_secs(2),
            emit_progress,
        }
    }

    #[inline]
    fn check_cancelled(&self) -> Result<(), ProofTreeError> {
        if let Some(flag) = self.shutdown_flag {
            if flag.load(std::sync::atomic::Ordering::Relaxed) {
                return Err(ProofTreeError::Interrupted {
                    nodes_visited: self.nodes_visited,
                    leaves_pruned: self.leaves_pruned,
                });
            }
        }
        Ok(())
    }

    #[inline]
    fn tick(&mut self) -> Result<(), ProofTreeError> {
        self.check_cancelled()?;
        if self.emit_progress {
            self.maybe_emit_progress();
        }
        Ok(())
    }

    #[inline]
    fn record_visit(&mut self) -> Result<(), ProofTreeError> {
        self.check_cancelled()?;
        self.nodes_visited = self.nodes_visited.saturating_add(1);
        if self.emit_progress && (self.nodes_visited & 0x3FF) == 0 {
            self.maybe_emit_progress();
        }
        Ok(())
    }

    #[inline]
    fn record_leaf(&mut self) {
        self.leaves_pruned = self.leaves_pruned.saturating_add(1);
    }

    fn maybe_emit_progress(&mut self) {
        let now = std::time::Instant::now();
        if now.duration_since(self.last_progress_log) >= self.progress_interval {
            eprintln!(
                "[proof-tree] progress: nodes_visited={} leaves_pruned={} elapsed={:.1}s",
                self.nodes_visited,
                self.leaves_pruned,
                now.duration_since(self.start_time).as_secs_f64()
            );
            self.last_progress_log = now;
        }
    }
}

fn cert_bipartition_leaf_reason(
    z: u64,
    prefix_prod: u128,
    sigma_prefix: u128,
) -> Result<crate::trace::CertLeafReason, ProofTreeError> {
    use crate::trace::CertLeafReason;

    if sigma_prefix == 0 {
        return Err(ProofTreeError::ArithmeticOverflow {
            context: "bipartition sigma_prefix is zero",
        });
    }
    let z_u128 = u128::from(z);
    let z_sq = z_u128
        .checked_mul(z_u128)
        .ok_or(ProofTreeError::ArithmeticOverflow {
            context: "bipartition z^2",
        })?;
    let two_n_plus_one = z_sq
        .checked_mul(2)
        .and_then(|v| v.checked_mul(prefix_prod))
        .and_then(|v| v.checked_add(1))
        .ok_or(ProofTreeError::ArithmeticOverflow {
            context: "bipartition 2 * z^2 * prefix_prod + 1",
        })?;
    if !two_n_plus_one.is_multiple_of(sigma_prefix) {
        Ok(CertLeafReason::SuffixCongruence)
    } else {
        let s_total = if z == 1 {
            sigma_prefix
        } else {
            let sigma_z_sq = cert_sigma_nat(z_sq).ok_or(ProofTreeError::ArithmeticOverflow {
                context: "bipartition sigma(z^2)",
            })?;
            sigma_prefix
                .checked_mul(sigma_z_sq)
                .ok_or(ProofTreeError::ArithmeticOverflow {
                    context: "bipartition sigma_prefix * sigma(z^2)",
                })?
        };
        if s_total % 24 != 3 && s_total % 24 != 19 {
            Ok(CertLeafReason::TouchardMod24)
        } else {
            Ok(CertLeafReason::DirectCheck)
        }
    }
}

fn build_proof_tree_node(
    state: &CertBranchState,
    bound: u128,
    ctx: &mut ProofTreeBuildCtx<'_>,
) -> Result<crate::trace::CertTreeNode, ProofTreeError> {
    use crate::trace::{CertBipartitionChild, CertLeafReason, CertMinPrimeChild, CertTreeNode};

    ctx.record_visit()?;

    // 1. Target-bound overflow (`UALBF.Engine.ruleA_safe`).
    // `None` means `forced_div()` exceeded `u128::MAX`, which strictly exceeds any `bound: u128`.
    if state.forced_div().is_none_or(|d| d > bound) {
        ctx.record_leaf();
        return Ok(CertTreeNode::Leaf {
            reason: CertLeafReason::TargetBound,
        });
    }

    // 2. Prefix abundancy overflow (`sigma(N_L) >= 2 * N_L + 2`).
    if state
        .prefix_prod
        .checked_mul(2)
        .and_then(|v| v.checked_add(2))
        .is_some_and(|rhs| state.sigma_prefix >= rhs)
    {
        ctx.record_leaf();
        return Ok(CertTreeNode::Leaf {
            reason: CertLeafReason::AbundancyOverflow,
        });
    }

    // 3. Modular sieve obstructions on assigned exact prime-power valuations.
    let div_by_3 = state.prime_divides(3);
    for &(p, e) in &state.exact_vals {
        let two_e = e.checked_mul(2).ok_or(ProofTreeError::ArithmeticOverflow {
            context: "sieve exponent 2*e",
        })?;
        let s_pe = cert_sigma_prime_pow(p, two_e).ok_or(ProofTreeError::ArithmeticOverflow {
            context: "sieve sigma(p^(2e))",
        })?;
        if s_pe.is_multiple_of(5) {
            ctx.record_leaf();
            return Ok(CertTreeNode::Leaf {
                reason: CertLeafReason::SieveMod5 { p, e },
            });
        }
        if div_by_3 && s_pe.is_multiple_of(3) {
            ctx.record_leaf();
            return Ok(CertTreeNode::Leaf {
                reason: CertLeafReason::SieveMod3 { p, e },
            });
        }
        if let Some(q) = cert_find_bad_mod8_prime_factor(s_pe) {
            ctx.record_leaf();
            return Ok(CertTreeNode::Leaf {
                reason: CertLeafReason::SieveMod8 { p, e, q },
            });
        }
    }

    // 4. Global Touchard mod-24 reachability (`reachability_soundness`).
    let sigma_mod_24 = state.sigma_prefix % 24;
    let touchard_dead = (0u128..24).all(|r| {
        let m = (sigma_mod_24 * r) % 24;
        m != 3 && m != 19
    });
    if touchard_dead {
        ctx.record_leaf();
        return Ok(CertTreeNode::Leaf {
            reason: CertLeafReason::TouchardMod24,
        });
    }

    // 5. Sound asymptotic abundancy tail bound (replaces conditional starvation prunes).
    if let Some(k_max) = cert_find_abundancy_tail_kmax(state, bound) {
        ctx.record_leaf();
        return Ok(CertTreeNode::Leaf {
            reason: CertLeafReason::AbundancyTailBound { k_max },
        });
    }

    // 6. Exact 1-prime and 2-prime terminal refutations (replaces phase4_exact_ray_casting).
    if cert_check_single_prime_quadratic(state, bound) {
        ctx.record_leaf();
        return Ok(CertTreeNode::Leaf {
            reason: CertLeafReason::SinglePrimeQuadratic,
        });
    }
    if let Some(p_max) = cert_check_two_prime_terminal(state, bound, 2000) {
        ctx.record_leaf();
        return Ok(CertTreeNode::Leaf {
            reason: CertLeafReason::TwoPrimeTerminal { p_max },
        });
    }

    // 7. Resolve pending higher prime-power divisibility constraints `p^(2e) | N`
    //    (handles unbounded even exponents 2e = 2, 4, 6, 8, 10, ... without any max_exponent cap).
    if let Some(&(p, k)) = state.higher_divs.first() {
        let e = k / 2;
        let exact_state = state.with_exact(p, e)?;
        let higher_state = state.with_higher(p, e)?;
        let exact = build_proof_tree_node(&exact_state, bound, ctx)?;
        let higher = build_proof_tree_node(&higher_state, bound, ctx)?;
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
        ctx.record_leaf();
        let no_more = CertTreeNode::Leaf {
            reason: no_more_reason,
        };

        let mut children = Vec::new();
        let mut p = m;
        while p <= p_max {
            ctx.tick()?;
            if cert_is_prime(p) && !state.has_exact_prime(p) && !state.has_excluded(p) {
                let child_state = state.with_min_prime_choice(p);
                let tree = build_proof_tree_node(&child_state, bound, ctx)?;
                children.push(CertMinPrimeChild { p, tree });
            }
            match p.checked_add(2) {
                Some(np) => p = np,
                None => break,
            }
        }

        let tail_state = state.with_min_prime(p_max.saturating_add(1));
        let tail = build_proof_tree_node(&tail_state, bound, ctx)?;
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
    let z_max = cert_isqrt_u128(bound / state.prefix_prod);
    let mut cand = cert_next_odd(state.min_prime);
    let mut split_prime = None;
    let mut iter = 0u64;
    while cand <= z_max {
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
        let not_div = build_proof_tree_node(&state.with_excluded(p), bound, ctx)?;
        let exact_state = state.with_exact(p, 1)?;
        let higher_state = state.with_higher(p, 1)?;
        let exact = build_proof_tree_node(&exact_state, bound, ctx)?;
        let higher = build_proof_tree_node(&higher_state, bound, ctx)?;
        return Ok(CertTreeNode::SplitPrimePower {
            p,
            e: 1,
            not_div: Box::new(not_div),
            exact: Box::new(exact),
            higher: Box::new(higher),
        });
    }

    // 10. Fallback exhaustive coprime prefix-suffix bipartition (only for tiny `z_max`).
    let mut children = Vec::new();
    let mut z = 1u64;
    while z <= z_max {
        ctx.check_cancelled()?;
        let admissible = state.exact_vals.iter().all(|&(p, _)| !z.is_multiple_of(p))
            && state.excluded.iter().all(|&p| !z.is_multiple_of(p));
        if admissible {
            let reason = cert_bipartition_leaf_reason(z, state.prefix_prod, state.sigma_prefix)?;
            ctx.record_leaf();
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

/// Deterministically emits a standalone proof-tree certificate certifying that
/// no quasiperfect number exists for `N <= bound`, using strictly sound split
/// and leaf rules accepted by Lean 4's `UALBF.Certificate.checkCert`, with
/// cooperative cancellation and optional throttled progress logging to `stderr`.
pub fn emit_bounded_proof_tree_checked(
    bound: u128,
    shutdown_flag: Option<&std::sync::atomic::AtomicBool>,
    emit_progress: bool,
) -> Result<crate::trace::ProofTreeCertificate, ProofTreeError> {
    let mut ctx = ProofTreeBuildCtx::new(shutdown_flag, emit_progress);
    let tree = build_proof_tree_node(&CertBranchState::root(), bound, &mut ctx)?;
    Ok(crate::trace::ProofTreeCertificate {
        bound: bound.to_string(),
        tree,
    })
}

/// Deterministically emits a standalone proof-tree certificate certifying that
/// no quasiperfect number exists for `N <= bound`, using strictly sound split
/// and leaf rules accepted by Lean 4's `UALBF.Certificate.checkCert`.
#[cfg_attr(not(test), allow(dead_code))]
pub fn emit_bounded_proof_tree(bound: u128) -> crate::trace::ProofTreeCertificate {
    emit_bounded_proof_tree_checked(bound, None, false)
        .expect("bounded proof-tree emission failed unexpectedly")
}

#[cfg(test)]
#[path = "dfs_tree_tests.rs"]
mod tests;
