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
    trace_tx: Option<&crossbeam_channel::Sender<crate::trace::TraceEvent>>,
    work_unit_id: usize,
    step_counter: &AtomicU64,
    partition: crate::obstruction::Mod3Partition,
) -> bool {
    if curr.n_l > *target_bound {
        if let Some(tx) = trace_tx {
            let mut f_vec = smallvec::SmallVec::new();
            f_vec.extend_from_slice(&curr.factors);
            let step_index = step_counter.fetch_add(1, Ordering::Relaxed);
            let _ = crate::trace::send_trace_event(
                tx,
                crate::trace::TraceEvent {
                    work_unit_id,
                    step_index,
                    partition: Some(partition),
                    factors: f_vec,
                    n_l: curr.n_l,
                    s_l: curr.s_l,
                    reason: crate::trace::PruneReason::TargetBound,
                    verification_status: "lean: UALBF.Engine.ruleA_safe",
                },
            );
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
            let _ = crate::trace::send_trace_event(
                tx,
                crate::trace::TraceEvent {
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
                },
            );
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
                let _ = crate::trace::send_trace_event(
                    tx,
                    crate::trace::TraceEvent {
                        work_unit_id,
                        step_index,
                        partition: Some(partition),
                        factors: f_vec,
                        n_l: curr.n_l,
                        s_l: curr.s_l,
                        reason: crate::trace::PruneReason::Mod3Reachability { s_l_mod3 },
                        verification_status:
                            "lean: UALBF.Engine.Mod3Bridge.coprime_3_reachability_soundness",
                    },
                );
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
                let _ = crate::trace::send_trace_event(
                    tx,
                    crate::trace::TraceEvent {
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
                    },
                );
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
            let _ = crate::trace::send_trace_event(
                tx,
                crate::trace::TraceEvent {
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
                    verification_status:
                        "lean: UALBF.QPN.AbundancyBound.abundancy_overflow_kill_sound",
                },
            );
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
            let _ = crate::trace::send_trace_event(
                tx,
                crate::trace::TraceEvent {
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
                },
            );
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
            let _ = crate::trace::send_trace_event(
                tx,
                crate::trace::TraceEvent {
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
                },
            );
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
            let _ = crate::trace::send_trace_event(
                tx,
                crate::trace::TraceEvent {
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
                },
            );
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
            let _ = crate::trace::send_trace_event(
                tx,
                crate::trace::TraceEvent {
                    work_unit_id,
                    step_index,
                    partition: Some(partition),
                    factors: f_vec,
                    n_l: curr.n_l,
                    s_l: curr.s_l,
                    reason: crate::trace::PruneReason::Raycast,
                    verification_status: "diagnostic: handed off to ray casting (non-pruning)",
                },
            );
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
        trace_tx,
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
    trace_tx: Option<&crossbeam_channel::Sender<crate::trace::TraceEvent>>,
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
        trace_tx,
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
    trace_tx: Option<&crossbeam_channel::Sender<crate::trace::TraceEvent>>,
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
        trace_tx: trace_tx.cloned(),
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
        dfs_ctx.trace_tx.as_ref(),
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

/// Maximum supported in-memory bound for `--emit-proof-tree` (10^12).
pub const PROOF_TREE_MAX_BOUND: u128 = 1_000_000_000_000;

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

#[derive(Clone, Debug)]
struct CertBranchState {
    exact_vals: Vec<(u64, u32)>,
    prefix_prod: u128,
    sigma_prefix: u128,
    excluded: Vec<u64>,
    higher_divs: Vec<(u64, u32)>,
}

impl CertBranchState {
    fn root() -> Self {
        Self {
            exact_vals: Vec::new(),
            prefix_prod: 1,
            sigma_prefix: 1,
            excluded: Vec::new(),
            higher_divs: Vec::new(),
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

    fn with_excluded(&self, p: u64) -> Self {
        let mut next = self.clone();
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
        next.higher_divs.retain(|&(q, _)| q != p);
        next.higher_divs.push((p, next_exp));
        Ok(next)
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
    use crate::trace::{CertBipartitionChild, CertLeafReason, CertTreeNode};

    ctx.record_visit()?;

    // 1. Target-bound overflow (`UALBF.Engine.ruleA_safe`).
    // `None` means `forced_div()` exceeded `u128::MAX`, which strictly exceeds any `bound: u128`.
    if state.forced_div().is_none_or(|d| d > bound) {
        ctx.record_leaf();
        return Ok(CertTreeNode::Leaf {
            reason: CertLeafReason::TargetBound,
        });
    }

    // 2. Modular sieve obstructions on assigned exact prime-power valuations.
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

    // 3. Global Touchard mod-24 reachability (`reachability_soundness`).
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

    let z_max = cert_isqrt_u128(bound / state.prefix_prod);

    // 4. Prasad-Sunitha omega bound (`prasad_sunitha_component_bound_qpn`) when gcd(N, 15) = 1.
    if state.has_excluded(3) && state.has_excluded(5) {
        let mut components: Vec<u64> = state.exact_vals.iter().map(|&(p, _)| p).collect();
        let mut q = 3u64;
        let mut iter = 0u64;
        while q <= z_max {
            iter += 1;
            if (iter & 0x3FF) == 0 {
                ctx.tick()?;
            }
            if cert_is_prime(q) && !state.has_excluded(q) && !components.contains(&q) {
                components.push(q);
            }
            match q.checked_add(2) {
                Some(next_q) => q = next_q,
                None => break,
            }
        }
        components.sort_unstable();
        if components.len() < crate::manifest_constants::PRASAD_SUNITHA_PROOF_BOUND as usize {
            ctx.record_leaf();
            return Ok(CertTreeNode::Leaf {
                reason: CertLeafReason::PrasadSunitha {
                    prime_limit: z_max,
                    components,
                },
            });
        }
    }

    // 5. Resolve pending higher prime-power divisibility constraints `p^(2e) | N`.
    if let Some(&(p, k)) = state.higher_divs.first() {
        let e = k / 2;
        let exact_state = state.with_exact(p, e)?;
        let higher_state = state.with_higher(p, e)?;
        let exact = build_proof_tree_node(&exact_state, bound, ctx)?;
        let higher = build_proof_tree_node(&higher_state, bound, ctx)?;
        ctx.record_leaf();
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

    // 6. Split on small odd primes 3, 5 first (unlocks mod-3 sieve and Prasad-Sunitha),
    //    and keep splitting while `z_max` is large.
    let split_prime: Option<u64> = if !state.has_exact_prime(3) && !state.has_excluded(3) {
        Some(3)
    } else if state.has_excluded(3) && !state.has_exact_prime(5) && !state.has_excluded(5) {
        Some(5)
    } else if z_max > 64 {
        let mut cand = 3u64;
        let mut chosen = None;
        let mut iter = 0u64;
        while cand <= z_max {
            iter += 1;
            if (iter & 0x3FF) == 0 {
                ctx.tick()?;
            }
            if cert_is_prime(cand) && !state.has_exact_prime(cand) && !state.has_excluded(cand) {
                chosen = Some(cand);
                break;
            }
            match cand.checked_add(2) {
                Some(next_cand) => cand = next_cand,
                None => break,
            }
        }
        chosen
    } else {
        None
    };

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

    // 7. Exhaustive coprime prefix-suffix bipartition (`UALBF.Bipartition` / `no_solution_no_qpn`).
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
mod tests {
    use super::*;
    use crate::types::{PrimePower, Uint, UintExt};
    use std::collections::HashMap;
    use std::sync::atomic::{AtomicU64, AtomicUsize};
    use std::sync::Arc;

    // -----------------------------------------------------------------------
    // Test helpers
    // -----------------------------------------------------------------------

    fn make_prime_power(p: u64, val: u64, sigma: u64) -> PrimePower {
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

    fn make_prefix(n_l: u64, s_l: u64, last_idx: usize) -> Prefix {
        Prefix {
            n_l: Uint::from_u64(n_l),
            s_l: Uint::from_u64(s_l),
            last_idx,
            factors: vec![],
            sigma_factors: vec![],
            sigma_factors_u64: vec![],
            active_mask: crate::state::BitSet::new(),
            sigma_mod24: (s_l % 24) as u32,
        }
    }

    fn make_active_primes() -> Arc<[AtomicU64]> {
        std::iter::repeat_with(|| AtomicU64::new(0))
            .take(crate::profile::get_profile().active_prime_slots)
            .collect::<Arc<[AtomicU64]>>()
    }

    fn make_lazy_cache(len: usize) -> crate::backbone::LazyFactorCache {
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
                dyn_min_factors: 7,
                should_explore_memo: false,
                trace_tx: None,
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
    fn ctx_n_l(ptr: u64) -> Uint {
        DfsContextRef::from_handle(ptr)
            .expect("valid DfsContext handle")
            .n_l()
    }
    fn ctx_s_l(ptr: u64) -> Uint {
        DfsContextRef::from_handle(ptr)
            .expect("valid DfsContext handle")
            .s_l()
    }
    fn ctx_last_idx(ptr: u64) -> usize {
        DfsContextRef::from_handle(ptr)
            .expect("valid DfsContext handle")
            .last_idx()
    }
    fn ctx_factors(ptr: u64) -> Vec<u64> {
        DfsContextRef::from_handle(ptr)
            .expect("valid DfsContext handle")
            .factors()
            .to_vec()
    }
    fn ctx_saved_states_len(ptr: u64) -> usize {
        DfsContextRef::from_handle(ptr)
            .expect("valid DfsContext handle")
            .saved_states_len()
    }

    #[test]
    fn test_dfs_context_ref_validation() {
        // Null handle returns None
        assert!(DfsContextRef::from_handle(0).is_none());

        // Misaligned handle returns None
        assert!(DfsContextRef::from_handle(1).is_none());

        // Valid handle produces DfsContextRef with functional accessors
        let mut curr = make_prefix(10, 20, 2);
        curr.factors = vec![2, 5];
        let comps = vec![];
        let tb = Uint::from_u64(100);
        with_dfs_ctx!(
            curr = curr,
            components = &comps,
            target_bound = tb,
            max_idx_3 = 0,
            max_idx_5 = 0,
            saved_states = vec![],
            |ptr| {
                let ctx_ref = DfsContextRef::from_handle(ptr).expect("valid context ref");
                assert_eq!(ctx_ref.n_l(), Uint::from_u64(10));
                assert_eq!(ctx_ref.s_l(), Uint::from_u64(20));
                assert_eq!(ctx_ref.last_idx(), 2);
                assert_eq!(ctx_ref.factors(), &[2, 5]);
                assert_eq!(ctx_ref.saved_states_len(), 0);
            }
        );
    }

    // -----------------------------------------------------------------------
    // Tests for rust_dfs_get_components_len
    // -----------------------------------------------------------------------

    #[test]
    fn test_get_components_len_empty() {
        let mut curr = make_prefix(1, 1, 0);
        let comps: Vec<PrimePower> = vec![];
        let tb = Uint::from_u128(u128::MAX);
        with_dfs_ctx!(
            curr = curr,
            components = &comps,
            target_bound = tb,
            max_idx_3 = 0,
            max_idx_5 = 0,
            saved_states = vec![],
            |ptr| {
                assert_eq!(__rust_dfs_get_components_len(ptr), 0);
            }
        );
    }

    #[test]
    fn test_get_components_len_three_components() {
        let mut curr = make_prefix(1, 1, 0);
        let comps = vec![
            make_prime_power(3, 9, 13),
            make_prime_power(5, 25, 31),
            make_prime_power(7, 49, 57),
        ];
        let tb = Uint::from_u128(u128::MAX);
        with_dfs_ctx!(
            curr = curr,
            components = &comps,
            target_bound = tb,
            max_idx_3 = 0,
            max_idx_5 = 1,
            saved_states = vec![],
            |ptr| {
                assert_eq!(__rust_dfs_get_components_len(ptr), 3);
            }
        );
    }

    // -----------------------------------------------------------------------
    // Tests for rust_dfs_get_curr_last_idx
    // -----------------------------------------------------------------------

    #[test]
    fn test_get_curr_last_idx_zero() {
        let mut curr = make_prefix(1, 1, 0);
        let comps: Vec<PrimePower> = vec![];
        let tb = Uint::from_u128(u128::MAX);
        with_dfs_ctx!(
            curr = curr,
            components = &comps,
            target_bound = tb,
            max_idx_3 = 0,
            max_idx_5 = 0,
            saved_states = vec![],
            |ptr| {
                assert_eq!(__rust_dfs_get_curr_last_idx(ptr), 0);
            }
        );
    }

    #[test]
    fn test_get_curr_last_idx_nonzero() {
        let mut curr = make_prefix(1, 1, 5);
        let comps: Vec<PrimePower> = vec![make_prime_power(3, 9, 13); 10];
        let tb = Uint::from_u128(u128::MAX);
        with_dfs_ctx!(
            curr = curr,
            components = &comps,
            target_bound = tb,
            max_idx_3 = 0,
            max_idx_5 = 0,
            saved_states = vec![],
            |ptr| {
                assert_eq!(__rust_dfs_get_curr_last_idx(ptr), 5);
            }
        );
    }

    // -----------------------------------------------------------------------
    // Tests for rust_dfs_get_prasad_sunitha_info
    // -----------------------------------------------------------------------

    #[test]
    fn test_prasad_sunitha_info_no_factors_no_skip() {
        // factors = [], last_idx=0, max_idx_3=5, max_idx_5=5 => none skipped
        let mut curr = make_prefix(1, 1, 0);
        let comps: Vec<PrimePower> = vec![make_prime_power(3, 9, 13); 10];
        let tb = Uint::from_u128(u128::MAX);
        with_dfs_ctx!(
            curr = curr,
            components = &comps,
            target_bound = tb,
            max_idx_3 = 5,
            max_idx_5 = 5,
            saved_states = vec![],
            |ptr| {
                let info = __rust_dfs_get_prasad_sunitha_info(ptr);
                assert_eq!(info & 1, 0, "should not contain 3");
                assert_eq!(info & 2, 0, "should not contain 5");
                assert_eq!(info & 4, 0, "should not have skipped 3");
                assert_eq!(info & 8, 0, "should not have skipped 5");
                assert_eq!(info, 0);
            }
        );
    }

    #[test]
    fn test_prasad_sunitha_info_contains_3() {
        let mut curr = make_prefix(3, 4, 1);
        curr.factors = vec![3u64];
        let comps: Vec<PrimePower> = vec![make_prime_power(3, 9, 13); 10];
        let tb = Uint::from_u128(u128::MAX);
        with_dfs_ctx!(
            curr = curr,
            components = &comps,
            target_bound = tb,
            max_idx_3 = 5,
            max_idx_5 = 5,
            saved_states = vec![],
            |ptr| {
                let info = __rust_dfs_get_prasad_sunitha_info(ptr);
                assert_ne!(info & 1, 0, "bit 0 should be set: contains 3");
                assert_eq!(info & 2, 0, "bit 1 should not be set: no 5");
            }
        );
    }

    #[test]
    fn test_prasad_sunitha_info_contains_5() {
        let mut curr = make_prefix(5, 6, 1);
        curr.factors = vec![5u64];
        let comps: Vec<PrimePower> = vec![make_prime_power(5, 25, 31); 10];
        let tb = Uint::from_u128(u128::MAX);
        with_dfs_ctx!(
            curr = curr,
            components = &comps,
            target_bound = tb,
            max_idx_3 = 5,
            max_idx_5 = 5,
            saved_states = vec![],
            |ptr| {
                let info = __rust_dfs_get_prasad_sunitha_info(ptr);
                assert_eq!(info & 1, 0, "bit 0 should not be set: no 3");
                assert_ne!(info & 2, 0, "bit 1 should be set: contains 5");
            }
        );
    }

    #[test]
    fn test_prasad_sunitha_info_skipped_3() {
        // last_idx=6 > max_idx_3=5 => bit 2 set; last_idx=6 <= max_idx_5=9 => bit 3 not set
        let mut curr = make_prefix(1, 1, 6);
        let comps: Vec<PrimePower> = vec![make_prime_power(7, 49, 57); 10];
        let tb = Uint::from_u128(u128::MAX);
        with_dfs_ctx!(
            curr = curr,
            components = &comps,
            target_bound = tb,
            max_idx_3 = 5,
            max_idx_5 = 9,
            saved_states = vec![],
            |ptr| {
                let info = __rust_dfs_get_prasad_sunitha_info(ptr);
                assert_ne!(info & 4, 0, "bit 2 should be set: skipped 3");
                assert_eq!(info & 8, 0, "bit 3 should not be set: not skipped 5");
            }
        );
    }

    #[test]
    fn test_prasad_sunitha_info_skipped_5() {
        // last_idx=10 > max_idx_3=3 and last_idx=10 > max_idx_5=9
        let mut curr = make_prefix(1, 1, 10);
        let comps: Vec<PrimePower> = vec![make_prime_power(7, 49, 57); 15];
        let tb = Uint::from_u128(u128::MAX);
        with_dfs_ctx!(
            curr = curr,
            components = &comps,
            target_bound = tb,
            max_idx_3 = 3,
            max_idx_5 = 9,
            saved_states = vec![],
            |ptr| {
                let info = __rust_dfs_get_prasad_sunitha_info(ptr);
                assert_ne!(
                    info & 4,
                    0,
                    "bit 2 should be set: skipped 3 (last_idx=10 > 3)"
                );
                assert_ne!(
                    info & 8,
                    0,
                    "bit 3 should be set: skipped 5 (last_idx=10 > 9)"
                );
            }
        );
    }

    #[test]
    fn test_prasad_sunitha_info_all_bits() {
        // factors=[3,5], last_idx=10 > max_idx_3=5, last_idx=10 > max_idx_5=9
        let mut curr = make_prefix(15, 24, 10);
        curr.factors = vec![3u64, 5u64];
        let comps: Vec<PrimePower> = vec![make_prime_power(7, 49, 57); 15];
        let tb = Uint::from_u128(u128::MAX);
        with_dfs_ctx!(
            curr = curr,
            components = &comps,
            target_bound = tb,
            max_idx_3 = 5,
            max_idx_5 = 9,
            saved_states = vec![],
            |ptr| {
                let info = __rust_dfs_get_prasad_sunitha_info(ptr);
                assert_ne!(info & 1, 0, "bit 0: contains 3");
                assert_ne!(info & 2, 0, "bit 1: contains 5");
                assert_ne!(info & 4, 0, "bit 2: skipped 3");
                assert_ne!(info & 8, 0, "bit 3: skipped 5");
                assert_eq!(info, 15);
            }
        );
    }

    // -----------------------------------------------------------------------
    // Tests for rust_dfs_try_push
    // -----------------------------------------------------------------------

    #[test]
    fn test_try_push_success_updates_state() {
        let mut curr = make_prefix(1, 1, 0);
        let p7 = make_prime_power(7, 49, 57); // val=49, sigma=57
        let comps = vec![p7];
        let tb = Uint::from_u128(u128::MAX);
        with_dfs_ctx!(
            curr = curr,
            components = &comps,
            target_bound = tb,
            max_idx_3 = 0,
            max_idx_5 = 0,
            saved_states = vec![],
            partition = crate::obstruction::Mod3Partition::CoprimeTo3,
            |ptr| {
                let pushed = __rust_dfs_try_push(ptr, 0);
                assert!(pushed, "should push successfully");
                // n_l updated to 1 * 49 = 49
                assert_eq!(ctx_n_l(ptr), Uint::from_u64(49));
                // s_l updated to 1 * 57 = 57
                assert_eq!(ctx_s_l(ptr), Uint::from_u64(57));
                // last_idx updated to 1
                assert_eq!(ctx_last_idx(ptr), 1);
                // factor 7 added
                assert!(ctx_factors(ptr).contains(&7));
                // saved state preserved
                assert_eq!(ctx_saved_states_len(ptr), 1);
            }
        );
    }

    #[test]
    fn test_try_push_handles_sigma_overflow_conservatively() {
        let mut curr = make_prefix(1, 1, 0);
        curr.s_l = Uint::MAX;
        let p7 = make_prime_power(7, 49, 57); // val=49, sigma=57
        let comps = vec![p7];
        let tb = Uint::from_u128(u128::MAX);
        with_dfs_ctx!(
            curr = curr,
            components = &comps,
            target_bound = tb,
            max_idx_3 = 0,
            max_idx_5 = 0,
            saved_states = vec![],
            partition = crate::obstruction::Mod3Partition::CoprimeTo3,
            |ptr| {
                let ctx_ref = DfsContextRef::from_handle(ptr).expect("valid handle");
                let initial_interruptions =
                    ctx_ref.get_ref().math_interruptions.load(Ordering::Relaxed);
                let pushed = __rust_dfs_try_push(ptr, 0);
                assert!(
                    !pushed,
                    "__rust_dfs_try_push must return false when s_l overflows"
                );
                assert_eq!(
                    ctx_n_l(ptr),
                    Uint::from_u64(1),
                    "n_l must remain unchanged on s_l overflow"
                );
                assert_eq!(
                    ctx_s_l(ptr),
                    Uint::MAX,
                    "s_l must remain unchanged on s_l overflow"
                );
                assert!(
                    ctx_ref.get_ref().curr.factors.is_empty(),
                    "factors must remain unchanged on s_l overflow"
                );
                assert_eq!(
                    ctx_saved_states_len(ptr),
                    0,
                    "saved_states must remain unchanged on s_l overflow"
                );
                let final_interruptions =
                    ctx_ref.get_ref().math_interruptions.load(Ordering::Relaxed);
                assert_eq!(
                    final_interruptions,
                    initial_interruptions + 1,
                    "math_interruptions must be incremented on s_l overflow"
                );
            }
        );
    }

    #[test]
    fn test_try_push_fails_duplicate_factor() {
        let mut curr = make_prefix(7, 8, 1);
        curr.factors = vec![7u64]; // 7 already in factors
        let p7 = make_prime_power(7, 49, 57);
        let comps = vec![p7];
        let tb = Uint::from_u128(u128::MAX);
        with_dfs_ctx!(
            curr = curr,
            components = &comps,
            target_bound = tb,
            max_idx_3 = 0,
            max_idx_5 = 0,
            saved_states = vec![],
            |ptr| {
                let pushed = __rust_dfs_try_push(ptr, 0);
                assert!(!pushed, "should fail: 7 already in factors");
                // State should be unchanged
                assert_eq!(ctx_n_l(ptr), Uint::from_u64(7));
                assert_eq!(ctx_saved_states_len(ptr), 0);
            }
        );
    }

    #[test]
    fn test_try_push_fails_exceeds_target_bound() {
        // target_bound=10, val=49 => 1*49 > 10 => fails
        let mut curr = make_prefix(1, 1, 0);
        let p7 = make_prime_power(7, 49, 57);
        let comps = vec![p7];
        let tb = Uint::from_u64(10); // tight bound
        with_dfs_ctx!(
            curr = curr,
            components = &comps,
            target_bound = tb,
            max_idx_3 = 0,
            max_idx_5 = 0,
            saved_states = vec![],
            |ptr| {
                let pushed = __rust_dfs_try_push(ptr, 0);
                assert!(!pushed, "should fail: would exceed target_bound");
                assert_eq!(ctx_n_l(ptr), Uint::from_u64(1), "n_l should be unchanged");
                assert_eq!(ctx_saved_states_len(ptr), 0);
            }
        );
    }

    #[test]
    fn test_try_push_succeeds_at_exact_bound() {
        // n_l=1, val=49, bound=49 => 1*49 <= 49 => success
        let mut curr = make_prefix(1, 1, 0);
        let p7 = make_prime_power(7, 49, 57);
        let comps = vec![p7];
        let tb = Uint::from_u64(49);
        with_dfs_ctx!(
            curr = curr,
            components = &comps,
            target_bound = tb,
            max_idx_3 = 0,
            max_idx_5 = 0,
            saved_states = vec![],
            partition = crate::obstruction::Mod3Partition::CoprimeTo3,
            |ptr| {
                let pushed = __rust_dfs_try_push(ptr, 0);
                assert!(pushed, "n_l * val == bound should succeed (<=)");
                assert_eq!(ctx_n_l(ptr), Uint::from_u64(49));
            }
        );
    }

    #[test]
    fn test_try_push_range_pruned_boundary_counter() {
        let mut curr = make_prefix(1, 1, 0);
        let p7 = make_prime_power(7, 49, 57);
        let comps = vec![p7];
        let tb = Uint::from_u64(100);
        with_dfs_ctx!(
            curr = curr,
            components = &comps,
            target_bound = tb,
            max_idx_3 = 0,
            max_idx_5 = 0,
            saved_states = vec![],
            partition = crate::obstruction::Mod3Partition::CoprimeTo3,
            |ptr| unsafe {
                // Set start_bound to something larger, e.g., [11]
                let start_bound_data = vec![11];
                (*(ptr as *mut DfsContext)).start_bound = Some(&start_bound_data);

                // Assert that try_push returns false due to boundary pruning
                let pushed = __rust_dfs_try_push(ptr, 0);
                assert!(!pushed);

                // Assert that the boundary_pruned counter was incremented to 1
                assert_eq!(
                    DfsContextRef::from_handle(ptr)
                        .unwrap()
                        .get_ref()
                        .boundary_pruned
                        .load(Ordering::Relaxed),
                    1
                );
            }
        );
    }

    // -----------------------------------------------------------------------
    // Tests for rust_dfs_pop
    // -----------------------------------------------------------------------

    #[test]
    fn test_pop_restores_saved_state() {
        let mut curr = make_prefix(1, 1, 0);
        let p7 = make_prime_power(7, 49, 57);
        let comps = vec![p7];
        let tb = Uint::from_u128(u128::MAX);
        with_dfs_ctx!(
            curr = curr,
            components = &comps,
            target_bound = tb,
            max_idx_3 = 0,
            max_idx_5 = 0,
            saved_states = vec![],
            partition = crate::obstruction::Mod3Partition::CoprimeTo3,
            |ptr| {
                // Push to mutate state
                let pushed = __rust_dfs_try_push(ptr, 0);
                assert!(pushed);
                assert_eq!(ctx_n_l(ptr), Uint::from_u64(49));
                assert_eq!(ctx_last_idx(ptr), 1);

                // Pop should restore
                __rust_dfs_pop(ptr);
                assert_eq!(ctx_n_l(ptr), Uint::from_u64(1), "n_l should be restored");
                assert_eq!(ctx_s_l(ptr), Uint::from_u64(1), "s_l should be restored");
                assert_eq!(ctx_last_idx(ptr), 0, "last_idx should be restored");
                assert!(!ctx_factors(ptr).contains(&7), "factor 7 should be removed");
                assert_eq!(
                    ctx_saved_states_len(ptr),
                    0,
                    "saved_states should be empty after pop"
                );
            }
        );
    }

    #[test]
    fn test_pop_on_empty_stack_is_noop() {
        let mut curr = make_prefix(42, 50, 3);
        curr.factors = vec![3u64, 5u64];
        let comps = vec![make_prime_power(7, 49, 57)];
        let tb = Uint::from_u128(u128::MAX);
        with_dfs_ctx!(
            curr = curr,
            components = &comps,
            target_bound = tb,
            max_idx_3 = 0,
            max_idx_5 = 0,
            saved_states = vec![],
            |ptr| {
                // Pop on empty saved_states should do nothing
                __rust_dfs_pop(ptr);
                // State unchanged
                assert_eq!(ctx_n_l(ptr), Uint::from_u64(42));
                assert_eq!(ctx_last_idx(ptr), 3);
                assert_eq!(ctx_factors(ptr), vec![3u64, 5u64]);
            }
        );
    }

    #[test]
    fn test_push_pop_roundtrip_multiple_times() {
        let mut curr = make_prefix(1, 1, 0);
        let p3 = make_prime_power(3, 9, 13);
        let p5 = make_prime_power(5, 25, 31);
        let comps = vec![p3, p5];
        let tb = Uint::from_u128(u128::MAX);
        with_dfs_ctx!(
            curr = curr,
            components = &comps,
            target_bound = tb,
            max_idx_3 = 0,
            max_idx_5 = 1,
            saved_states = vec![],
            |ptr| {
                // Push p3 (index 0)
                assert!(__rust_dfs_try_push(ptr, 0));
                assert_eq!(ctx_n_l(ptr), Uint::from_u64(9));
                assert_eq!(ctx_factors(ptr), vec![3u64]);

                // Push p5 (index 1)
                assert!(__rust_dfs_try_push(ptr, 1));
                assert_eq!(ctx_n_l(ptr), Uint::from_u64(9 * 25));
                assert_eq!(ctx_factors(ptr), vec![3u64, 5u64]);
                assert_eq!(ctx_saved_states_len(ptr), 2);

                // Pop p5
                __rust_dfs_pop(ptr);
                assert_eq!(ctx_n_l(ptr), Uint::from_u64(9));
                assert_eq!(ctx_factors(ptr), vec![3u64]);

                // Pop p3
                __rust_dfs_pop(ptr);
                assert_eq!(ctx_n_l(ptr), Uint::from_u64(1));
                assert_eq!(ctx_factors(ptr), vec![] as Vec<u64>);
                assert_eq!(ctx_saved_states_len(ptr), 0);
            }
        );
    }

    // -----------------------------------------------------------------------
    // FFI bound tests (merged from PR branch)
    // -----------------------------------------------------------------------

    /// get_min_prime_factors must return a positive (non-zero) value.
    /// The OnceLock is lazily populated from the FFI on first call and
    /// the same value is returned on every subsequent call.
    #[test]
    fn test_get_min_prime_factors_nonzero() {
        crate::lean_ffi::initialize_lean_runtime();
        let value = get_min_prime_factors();
        assert!(
            value > 0,
            "get_min_prime_factors must be positive, got {}",
            value
        );
    }

    /// get_prasad_sunitha_bound must return a positive (non-zero) value.
    #[test]
    fn test_get_prasad_sunitha_bound_nonzero() {
        crate::lean_ffi::initialize_lean_runtime();
        let value = get_prasad_sunitha_bound();
        assert!(
            value > 0,
            "get_prasad_sunitha_bound must be positive, got {}",
            value
        );
    }

    /// The Prasad-Sunitha bound must be strictly greater than the baseline minimum
    /// prime factor count.  This invariant is required by the mathematical proof:
    /// excluding 3 and 5 forces a higher minimum dimension.
    #[test]
    fn test_prasad_sunitha_bound_greater_than_min_prime_factors() {
        crate::lean_ffi::initialize_lean_runtime();
        let min_pf = get_min_prime_factors();
        let ps = get_prasad_sunitha_bound();
        assert!(
            ps > min_pf,
            "prasad_sunitha_bound ({}) must exceed get_min_prime_factors ({})",
            ps,
            min_pf
        );
    }

    /// Repeated calls to get_min_prime_factors must return the same value because the
    /// underlying OnceLock is initialised at most once and the FFI export is constant.
    #[test]
    fn test_get_min_prime_factors_consistent_across_calls() {
        crate::lean_ffi::initialize_lean_runtime();
        let a = get_min_prime_factors();
        let b = get_min_prime_factors();
        assert_eq!(a, b, "get_min_prime_factors must be idempotent");
    }

    /// Repeated calls to get_prasad_sunitha_bound must return the same value.
    #[test]
    fn test_get_prasad_sunitha_bound_consistent_across_calls() {
        crate::lean_ffi::initialize_lean_runtime();
        let a = get_prasad_sunitha_bound();
        let b = get_prasad_sunitha_bound();
        assert_eq!(a, b, "get_prasad_sunitha_bound must be idempotent");
    }

    /// Repeated calls to get_div_5_coprime_3_bound must return the same value.
    #[test]
    fn test_get_div_5_coprime_3_bound_consistent_across_calls() {
        crate::lean_ffi::initialize_lean_runtime();
        let a = get_div_5_coprime_3_bound();
        let b = get_div_5_coprime_3_bound();
        assert_eq!(a, b, "get_div_5_coprime_3_bound must be idempotent");
    }

    /// The Lean FFI exports the baseline minimum prime factors. This test verifies
    /// the value propagates correctly through the OnceLock layer.
    #[test]
    fn test_get_min_prime_factors_matches_ffi_value() {
        crate::lean_ffi::initialize_lean_runtime();
        let value = get_min_prime_factors();
        let ffi_value = crate::lean_ffi::get_baseline_min_prime_factors();
        assert_eq!(
            value, ffi_value,
            "dfs_tree::get_min_prime_factors ({}) must equal lean_ffi::get_baseline_min_prime_factors ({})",
            value, ffi_value
        );
    }

    /// The Lean FFI exports the Prasad-Sunitha bound.
    /// This test verifies the value propagates correctly through the OnceLock layer.
    #[test]
    fn test_get_prasad_sunitha_bound_matches_ffi_value() {
        crate::lean_ffi::initialize_lean_runtime();
        let value = get_prasad_sunitha_bound();
        let ffi_value = crate::lean_ffi::get_prasad_sunitha_bound();
        assert_eq!(
            value, ffi_value,
            "dfs_tree::get_prasad_sunitha_bound ({}) must equal lean_ffi::get_prasad_sunitha_bound ({})",
            value, ffi_value
        );
    }

    /// The Lean FFI exports the div-5-coprime-3 bound.
    /// This test verifies the value propagates correctly through the OnceLock layer.
    #[test]
    fn test_get_div_5_coprime_3_bound_matches_ffi_value() {
        crate::lean_ffi::initialize_lean_runtime();
        let value = get_div_5_coprime_3_bound();
        let ffi_value = crate::lean_ffi::get_div_5_coprime_3_bound();
        assert_eq!(
            value, ffi_value,
            "dfs_tree::get_div_5_coprime_3_bound ({}) must equal lean_ffi::get_div_5_coprime_3_bound ({})",
            value, ffi_value
        );
    }

    /// Boundary / regression check: the baseline must be at least 1 and must not
    /// exceed the Prasad-Sunitha bound.
    #[test]
    fn test_bounds_sanity_range() {
        crate::lean_ffi::initialize_lean_runtime();
        let min_pf = get_min_prime_factors();
        let ps = get_prasad_sunitha_bound();
        assert!(min_pf >= 1, "baseline min prime factors must be >= 1");
        assert!(ps >= 2, "Prasad-Sunitha bound must be >= 2");
        assert!(
            ps > min_pf,
            "Prasad-Sunitha bound must strictly exceed baseline"
        );
    }

    #[test]
    fn test_resolve_lazy_factors_gatekeeper() {
        crate::lean_ffi::initialize_lean_runtime();

        // 1. Fully factored valid remainder: 9 and 17
        let comp1 = PrimePower {
            p: 7,
            two_e: 2,
            val: Uint::from_u64(49),
            sigma: Uint::from_u64(57),
            sigma_factors: vec![],
            needs_rho: vec![Uint::from_u64(9), Uint::from_u64(17)],
            abundance_fp: 0,
        };
        let slot1 = std::sync::OnceLock::new();
        let res1 = resolve_lazy_factors(&comp1, &slot1);
        assert!(res1.is_ok());
        let factors1 = res1.unwrap();
        assert_eq!(
            factors1,
            vec![Uint::from_u64(3), Uint::from_u64(3), Uint::from_u64(17)]
        );

        // 2. Contains invalid prime remainder congruent to 5 mod 8
        let comp2 = PrimePower {
            p: 7,
            two_e: 2,
            val: Uint::from_u64(49),
            sigma: Uint::from_u64(57),
            sigma_factors: vec![],
            needs_rho: vec![Uint::from_u64(5)],
            abundance_fp: 0,
        };
        let slot2 = std::sync::OnceLock::new();
        let res2 = resolve_lazy_factors(&comp2, &slot2);
        assert_eq!(res2, Err(LazyFactorError::Mod8Obstruction));

        // 3. Composite with small mod-8-obstructed factor (10000001200000027 = 149 * 643 * 155521 * 671141, 149 ≡ 5 mod 8)
        let comp3 = PrimePower {
            p: 7,
            two_e: 2,
            val: Uint::from_u64(49),
            sigma: Uint::from_u64(57),
            sigma_factors: vec![],
            needs_rho: vec![Uint::from_u128(10000001200000027)],
            abundance_fp: 0,
        };
        let slot3 = std::sync::OnceLock::new();
        let res3 = resolve_lazy_factors(&comp3, &slot3);
        assert_eq!(res3, Err(LazyFactorError::Mod8Obstruction));

        // 4. Unresolved >256-bit composite cofactor that rho_factor_u256 cannot factor
        // Since it is composite, verified_is_prime rejects it as FactorizationIncomplete.
        let half = (Uint::one() << 128) + Uint::from_u64(1);
        let unresolved_composite = half * half;
        let comp4 = PrimePower {
            p: 7,
            two_e: 2,
            val: Uint::from_u64(49),
            sigma: Uint::from_u64(57),
            sigma_factors: vec![],
            needs_rho: vec![unresolved_composite],
            abundance_fp: 0,
        };
        let slot4 = std::sync::OnceLock::new();
        let res4 = resolve_lazy_factors(&comp4, &slot4);
        assert_eq!(res4, Err(LazyFactorError::FactorizationIncomplete));
    }

    fn run_try_push_with_fresh_lazy_cache(comp: PrimePower) -> (bool, usize, Uint, Uint, usize) {
        crate::lean_ffi::initialize_lean_runtime();
        let mut curr = make_prefix(1, 1, 0);
        let comps = vec![comp];
        let tb = Uint::from_u128(u128::MAX);
        let lazy_cache: crate::backbone::LazyFactorCache =
            Arc::new(vec![std::sync::OnceLock::new()]);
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
            dyn_min_factors: 7,
            should_explore_memo: false,
            trace_tx: None,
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

    #[test]
    fn test_try_push_prunes_mod8_obstruction_without_interruption() {
        let obstructed_comp = PrimePower {
            p: 7,
            two_e: 2,
            val: Uint::from_u64(49),
            sigma: Uint::from_u64(57),
            sigma_factors: vec![],
            needs_rho: vec![Uint::from_u64(5)],
            abundance_fp: 0,
        };
        let (pushed, interruptions, n_l, s_l, saved_len) =
            run_try_push_with_fresh_lazy_cache(obstructed_comp);
        assert!(
            !pushed,
            "__rust_dfs_try_push must return false on Mod8Obstruction"
        );
        assert_eq!(
            interruptions, 0,
            "Mod8Obstruction is a proven prune and must not increment math_interruptions"
        );
        assert_eq!(n_l, Uint::from_u64(1));
        assert_eq!(s_l, Uint::from_u64(1));
        assert_eq!(saved_len, 0);
    }

    #[test]
    fn test_try_push_records_interruption_on_incomplete_factorization() {
        let half = (Uint::one() << 128) + Uint::from_u64(1);
        let unresolved_composite = half * half;
        let incomplete_comp = PrimePower {
            p: 7,
            two_e: 2,
            val: Uint::from_u64(49),
            sigma: Uint::from_u64(57),
            sigma_factors: vec![],
            needs_rho: vec![unresolved_composite],
            abundance_fp: 0,
        };
        let (pushed, interruptions, n_l, s_l, saved_len) =
            run_try_push_with_fresh_lazy_cache(incomplete_comp);
        assert!(
            !pushed,
            "__rust_dfs_try_push must return false on FactorizationIncomplete"
        );
        assert_eq!(
            interruptions, 1,
            "FactorizationIncomplete must increment math_interruptions"
        );
        assert_eq!(n_l, Uint::from_u64(1));
        assert_eq!(s_l, Uint::from_u64(1));
        assert_eq!(saved_len, 0);
    }

    #[test]
    fn test_try_push_fails_exceeds_conjectural_limit() {
        if crate::lean_ffi::is_conjectural_active() {
            let mut curr = make_prefix(1, 1, 0);
            let p_large = PrimePower {
                p: 11,
                two_e: 2,
                val: Uint::from_u64(10).pow(31),
                sigma: Uint::from_u64(1),
                sigma_factors: vec![],
                needs_rho: vec![],
                abundance_fp: 0,
            };
            let comps2 = vec![p_large];
            let tb = Uint::from_u64(10).pow(43); // standard target bound
            with_dfs_ctx!(
                curr = curr,
                components = &comps2,
                target_bound = tb,
                max_idx_3 = 0,
                max_idx_5 = 0,
                saved_states = vec![],
                |ptr| {
                    let pushed = __rust_dfs_try_push(ptr, 0);
                    assert!(
                        !pushed,
                        "should fail: 10^31 exceeds conjectural limit 10^30"
                    );
                    assert_eq!(ctx_n_l(ptr), Uint::from_u64(1), "n_l should be unchanged");
                }
            );
        }
    }

    fn make_test_prime_power(p: u64, two_e: u32) -> PrimePower {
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

    proptest::proptest! {
        #![proptest_config(proptest::prelude::ProptestConfig::with_cases(1000))]
        #[test]
        fn test_collector_permutations_proptest(
            ref prime_bases in proptest::collection::vec(2u64..100u64, 2..10),
            ref indices in proptest::collection::vec(0usize..100usize, 5..30)
        ) {
            let mut bases = prime_bases.clone();
            bases.sort_unstable();
            bases.dedup();
            if bases.is_empty() {
                return Ok(());
            }

            let mut pool = Vec::new();
            for &p in &bases {
                for exponent in [2u32, 4u32, 6u32] {
                    pool.push(make_test_prime_power(p, exponent));
                }
            }

            let mut components = Vec::new();
            for &idx in indices {
                let pool_idx = idx % pool.len();
                components.push(pool[pool_idx].clone());
            }

            let mut expected_max_powers = std::collections::HashMap::new();
            for comp in &components {
                let entry = expected_max_powers.entry(comp.p).or_insert(comp.clone());
                if comp.two_e > entry.two_e {
                    *entry = comp.clone();
                }
            }

            let mut collector = SuffixPrimeCollector::new();
            let mut mask = vec![0u64; components.len().div_ceil(64)];
            for i in 0..components.len() {
                mask[i / 64] |= 1 << (i % 64);
            }

            collector.collect_from_mask(&mask, 0, &components);

            assert_eq!(collector.unique_primes.len(), expected_max_powers.len());
            for entry in &collector.unique_primes {
                let expected = expected_max_powers.get(&entry.p).expect("Prime base should be in expected");
                assert_eq!(entry.two_e, expected.two_e);
                assert_eq!(entry.abundance_fp, expected.abundance_fp);
            }

            let mut distinct_components = Vec::new();
            for &p in &bases {
                distinct_components.push(make_test_prime_power(p, 2));
            }
            distinct_components.sort_by_key(|a| std::cmp::Reverse(a.abundance_fp));

            let mut dist_mask = vec![0u64; distinct_components.len().div_ceil(64)];
            for i in 0..distinct_components.len() {
                dist_mask[i / 64] |= 1 << (i % 64);
            }

            let mut col_new = SuffixPrimeCollector::new();
            col_new.collect_from_mask(&dist_mask, 0, &distinct_components);
            let abundances_new = col_new.get_abundances_sorted_descending();

            let mut abundances_legacy = smallvec::SmallVec::<[u128; 32]>::new();
            let mut current_p = 0;
            let mut current_best = 1u128 << 64;
            for comp in &distinct_components {
                if comp.p != current_p {
                    if current_p != 0 && current_best > (1u128 << 64) {
                        abundances_legacy.push(current_best);
                    }
                    current_p = comp.p;
                    current_best = 1u128 << 64;
                }
                if comp.abundance_fp > current_best {
                    current_best = comp.abundance_fp;
                }
            }
            if current_p != 0 && current_best > (1u128 << 64) {
                abundances_legacy.push(current_best);
            }

            assert_eq!(abundances_new, abundances_legacy);
        }
    }

    #[test]
    fn test_touchard_dynamic_reachability_combining_9_and_19() {
        crate::lean_ffi::initialize_lean_runtime();
        let comp1 = make_prime_power(7, 49, 57);
        let comp2 = make_prime_power(19, 1000, 1123);
        let mut comps = vec![comp1, comp2];
        for i in 0..8 {
            comps.push(make_prime_power(101 + i, 100, 115));
        }

        let mut curr = make_prefix(1, 1, 0);
        curr.active_mask = vec![0x3FFu64].into(); // bits 0 to 9 set

        let tb = Uint::from_u128(u128::MAX);

        with_dfs_ctx!(
            curr = curr,
            components = &comps,
            target_bound = tb,
            max_idx_3 = 100,
            max_idx_5 = 100,
            saved_states = vec![],
            partition = crate::obstruction::Mod3Partition::CoprimeTo3,
            |ptr| {
                let pushed1 = __rust_dfs_try_push(ptr, 0);
                assert!(pushed1, "Pushing residue 9 component should succeed");
                assert_eq!(ctx_n_l(ptr), Uint::from_u64(49));
                assert_eq!(ctx_s_l(ptr), Uint::from_u64(57));

                let should_explore1 = __rust_dfs_check_evaluate(ptr, 7);
                assert!(
                    should_explore1,
                    "Combined state with residue 9 should be dynamically reachable and not pruned"
                );

                let pushed2 = __rust_dfs_try_push(ptr, 1);
                assert!(pushed2, "Pushing residue 19 component should succeed");
                assert_eq!(ctx_n_l(ptr), Uint::from_u64(49 * 1000));
                assert_eq!(ctx_s_l(ptr), Uint::from_u64(57 * 1123));

                let should_explore2 = __rust_dfs_check_evaluate(ptr, 7);
                assert!(should_explore2, "Combined state with residue 9 and 19 should be dynamically reachable and not pruned");
            }
        );
    }

    #[test]
    fn test_touchard_dynamic_reachability_prunes_invalid_even_residues() {
        crate::lean_ffi::initialize_lean_runtime();
        let comp_even = make_prime_power(2, 4, 2);
        let mut comps = vec![comp_even];
        for i in 0..9 {
            comps.push(make_prime_power(101 + i, 100, 115));
        }

        let mut curr = make_prefix(1, 1, 0);
        curr.active_mask = vec![0x3FFu64].into(); // bits 0 to 9 set

        let tb = Uint::from_u128(u128::MAX);

        with_dfs_ctx!(
            curr = curr,
            components = &comps,
            target_bound = tb,
            max_idx_3 = 100,
            max_idx_5 = 100,
            saved_states = vec![],
            partition = crate::obstruction::Mod3Partition::CoprimeTo3,
            |ptr| {
                let pushed = __rust_dfs_try_push(ptr, 0);
                assert!(pushed, "Pushing comp_even should succeed");
                assert_eq!(ctx_n_l(ptr), Uint::from_u64(4));
                assert_eq!(ctx_s_l(ptr), Uint::from_u64(2));

                let should_explore = __rust_dfs_check_evaluate(ptr, 7);
                assert!(
                    !should_explore,
                    "Combined state with even modular residue should be dynamically pruned"
                );

                assert_eq!(
                    DfsContextRef::from_handle(ptr)
                        .unwrap()
                        .get_ref()
                        .abundance_pruned
                        .load(Ordering::Relaxed),
                    1
                );
            }
        );
    }

    #[test]
    fn test_touchard_reachability_pure_mode_fallback() {
        crate::lean_ffi::initialize_lean_runtime();
        let comp_even = make_prime_power(2, 4, 2);
        let mut comps = vec![comp_even];
        for i in 0..9 {
            comps.push(make_prime_power(101 + i, 100, 115));
        }

        let active_mask = vec![0x3FFu64];
        let result_unverified =
            crate::pruning_dispatch::dispatch_touchard_reachability_check_internal(
                2,
                &active_mask,
                0,
                &comps,
                false,
            );

        if crate::policy::get_proof_mode() == "pure" {
            assert!(
                !result_unverified,
                "In pure proof mode, unverified Touchard reachability must fall back to non-pruning exploration"
            );
        } else {
            assert!(
                result_unverified,
                "In axiomatic mode, Touchard reachability prunes invalid even residues"
            );
        }
    }

    #[test]
    fn test_refactored_boolean_bounds_selection() {
        let _guard = crate::lean_ffi::ENV_LOCK.lock().unwrap();
        std::env::remove_var("UALBF_PROOF_MODE");
        crate::lean_ffi::initialize_lean_runtime();
        // Setup a set of components that are not even
        let mut comps = vec![];
        for i in 0..10 {
            comps.push(make_prime_power(101 + i, 100, 110));
        }

        // Choose target_bound so analytic max_allowed_universe = 6 (< baseline 9, 11, 15)
        // for n_l = 25 and 6 remaining components of n = 100 (25 * 100^6 = 2.5e13).
        let tb = Uint::from_u128(25_000_000_000_001);

        // Case 1: factor 3 is starved, factor 5 is absent but NOT starved.
        // max_idx_3 = 2, max_idx_5 = 10.
        // If last_idx = 4, then last_idx (4) > max_idx_3 (2) => starved.
        // And last_idx (4) <= max_idx_5 (10) => NOT starved.
        // Since factors are empty, 5 is absent.
        // Thus, the Hagis-Cohen bound of 11 should be used.
        let mut curr = make_prefix(25, 27, 4);
        curr.active_mask = vec![0x3FF; 1].into(); // All active up to index 9
        with_dfs_ctx!(
            curr = curr,
            components = &comps,
            target_bound = tb,
            max_idx_3 = 2,
            max_idx_5 = 10,
            saved_states = vec![],
            |ptr| {
                let (tx, rx) = crossbeam_channel::unbounded();
                unsafe {
                    let ctx = &mut *(ptr as *mut DfsContext);
                    ctx.trace_tx = Some(tx);
                    let should_explore = __rust_dfs_check_evaluate(ptr, 0);
                    // Since remaining factors count (length) is short (factors is empty, so len=0),
                    // it should be pruned because 0 < DIV_5_COPRIME_3_BOUND.
                    assert!(!should_explore);
                    if let Ok(event) = rx.try_recv() {
                        match event.reason {
                            crate::trace::PruneReason::MinFactors {
                                dynamic_min_factors,
                                ..
                            } => {
                                assert_eq!(
                                    dynamic_min_factors,
                                    crate::manifest_constants::DIV_5_COPRIME_3_BOUND as usize,
                                    "Expected the div-5/coprime-3 manifest bound when factor 3 is starved"
                                );
                                assert_eq!(
                                    event.verification_status,
                                    "lean: UALBF.Engine.prasad_sunitha_component_bound_div_5_coprime_3"
                                );
                            }
                            crate::trace::PruneReason::TargetBound => {
                                panic!("Case 1: Pruned by TargetBound")
                            }
                            crate::trace::PruneReason::CdgForcedCascade { .. } => {
                                panic!("Case 1: Pruned by CdgForcedCascade")
                            }
                            crate::trace::PruneReason::UnconditionalStarvation { .. } => {
                                panic!("Case 1: Pruned by UnconditionalStarvation")
                            }
                            crate::trace::PruneReason::OverflowKill { .. } => {
                                panic!("Case 1: Pruned by OverflowKill")
                            }
                            crate::trace::PruneReason::EulerCeiling { .. } => {
                                panic!("Case 1: Pruned by EulerCeiling")
                            }
                            crate::trace::PruneReason::DynamicStarvation { .. } => {
                                panic!("Case 1: Pruned by DynamicStarvation")
                            }
                            crate::trace::PruneReason::Raycast => {
                                panic!("Case 1: Pruned by Raycast")
                            }
                            crate::trace::PruneReason::Touchard { .. } => {
                                panic!("Case 1: Pruned by Touchard")
                            }
                            crate::trace::PruneReason::Lll { .. } => {
                                panic!("Case 1: Pruned by Lll")
                            }
                            crate::trace::PruneReason::StaticComponentObstruction { .. } => {
                                panic!("Case 1: Pruned by StaticComponentObstruction")
                            }
                            crate::trace::PruneReason::Mod3Reachability { .. } => {
                                panic!("Case 1: Pruned by Mod3Reachability")
                            }
                        }
                    } else {
                        panic!("Expected a trace event to be emitted in Case 1");
                    }
                }
            }
        );

        // Case 2: both factor 3 and factor 5 are starved.
        // max_idx_3 = 2, max_idx_5 = 3.
        // If last_idx = 4, then last_idx (4) > max_idx_3 (2) => starved.
        // And last_idx (4) > max_idx_5 (3) => starved.
        // Thus, Prasad-Sunitha bound of 15 should be used.
        let mut curr = make_prefix(25, 27, 4);
        curr.active_mask = vec![0x3FF; 1].into();
        with_dfs_ctx!(
            curr = curr,
            components = &comps,
            target_bound = tb,
            max_idx_3 = 2,
            max_idx_5 = 3,
            saved_states = vec![],
            |ptr| {
                let (tx, rx) = crossbeam_channel::unbounded();
                unsafe {
                    let ctx = &mut *(ptr as *mut DfsContext);
                    ctx.trace_tx = Some(tx);
                    let should_explore = __rust_dfs_check_evaluate(ptr, 0);
                    assert!(!should_explore);
                    if let Ok(event) = rx.try_recv() {
                        match event.reason {
                            crate::trace::PruneReason::MinFactors {
                                dynamic_min_factors,
                                ..
                            } => {
                                assert_eq!(dynamic_min_factors, 15, "Expected Prasad-Sunitha bound of 15 when both factor 3 and 5 are starved");
                                assert_eq!(
                                    event.verification_status,
                                    "lean: UALBF.Engine.prasad_sunitha_component_bound_qpn"
                                );
                            }
                            crate::trace::PruneReason::TargetBound => {
                                panic!("Case 2: Pruned by TargetBound")
                            }
                            crate::trace::PruneReason::CdgForcedCascade { .. } => {
                                panic!("Case 2: Pruned by CdgForcedCascade")
                            }
                            crate::trace::PruneReason::UnconditionalStarvation { .. } => {
                                panic!("Case 2: Pruned by UnconditionalStarvation")
                            }
                            crate::trace::PruneReason::OverflowKill { .. } => {
                                panic!("Case 2: Pruned by OverflowKill")
                            }
                            crate::trace::PruneReason::EulerCeiling { .. } => {
                                panic!("Case 2: Pruned by EulerCeiling")
                            }
                            crate::trace::PruneReason::DynamicStarvation { .. } => {
                                panic!("Case 2: Pruned by DynamicStarvation")
                            }
                            crate::trace::PruneReason::Raycast => {
                                panic!("Case 2: Pruned by Raycast")
                            }
                            crate::trace::PruneReason::Touchard { .. } => {
                                panic!("Case 2: Pruned by Touchard")
                            }
                            crate::trace::PruneReason::Lll { .. } => {
                                panic!("Case 2: Pruned by Lll")
                            }
                            crate::trace::PruneReason::StaticComponentObstruction { .. } => {
                                panic!("Case 2: Pruned by StaticComponentObstruction")
                            }
                            crate::trace::PruneReason::Mod3Reachability { .. } => {
                                panic!("Case 2: Pruned by Mod3Reachability")
                            }
                        }
                    } else {
                        panic!("Expected a trace event to be emitted in Case 2");
                    }
                }
            }
        );

        // Case 3: neither is starved.
        // max_idx_3 = 10, max_idx_5 = 10.
        // If last_idx = 4, then last_idx (4) <= max_idx_3 (10) => NOT starved.
        // And last_idx (4) <= max_idx_5 (10) => NOT starved.
        // Thus, baseline min factor (9) should be used.
        let mut curr = make_prefix(25, 27, 4);
        curr.active_mask = vec![0x3FF; 1].into();
        with_dfs_ctx!(
            curr = curr,
            components = &comps,
            target_bound = tb,
            max_idx_3 = 10,
            max_idx_5 = 10,
            saved_states = vec![],
            |ptr| {
                let (tx, rx) = crossbeam_channel::unbounded();
                unsafe {
                    let ctx = &mut *(ptr as *mut DfsContext);
                    ctx.trace_tx = Some(tx);
                    let should_explore = __rust_dfs_check_evaluate(ptr, 0);
                    assert!(!should_explore);
                    if let Ok(event) = rx.try_recv() {
                        match event.reason {
                            crate::trace::PruneReason::MinFactors {
                                dynamic_min_factors,
                                ..
                            } => {
                                let expected_baseline = get_min_prime_factors();
                                assert_eq!(dynamic_min_factors, expected_baseline, "Expected baseline bound of {} when neither factor 3 nor 5 is starved", expected_baseline);
                                assert_eq!(
                                    event.verification_status,
                                    "lean: UALBF.Engine.baseline_component_bound_qpn"
                                );
                            }
                            crate::trace::PruneReason::TargetBound => {
                                panic!("Case 3: Pruned by TargetBound")
                            }
                            crate::trace::PruneReason::CdgForcedCascade { .. } => {
                                panic!("Case 3: Pruned by CdgForcedCascade")
                            }
                            crate::trace::PruneReason::UnconditionalStarvation { .. } => {
                                panic!("Case 3: Pruned by UnconditionalStarvation")
                            }
                            crate::trace::PruneReason::OverflowKill { .. } => {
                                panic!("Case 3: Pruned by OverflowKill")
                            }
                            crate::trace::PruneReason::EulerCeiling { .. } => {
                                panic!("Case 3: Pruned by EulerCeiling")
                            }
                            crate::trace::PruneReason::DynamicStarvation { .. } => {
                                panic!("Case 3: Pruned by DynamicStarvation")
                            }
                            crate::trace::PruneReason::Raycast => {
                                panic!("Case 3: Pruned by Raycast")
                            }
                            crate::trace::PruneReason::Touchard { .. } => {
                                panic!("Case 3: Pruned by Touchard")
                            }
                            crate::trace::PruneReason::Lll { .. } => {
                                panic!("Case 3: Pruned by Lll")
                            }
                            crate::trace::PruneReason::StaticComponentObstruction { .. } => {
                                panic!("Case 3: Pruned by StaticComponentObstruction")
                            }
                            crate::trace::PruneReason::Mod3Reachability { .. } => {
                                panic!("Case 3: Pruned by Mod3Reachability")
                            }
                        }
                    } else {
                        panic!("Expected a trace event to be emitted in Case 3");
                    }
                }
            }
        );
    }

    #[test]
    fn test_dfs_context_ref_methods() {
        let comps = vec![];
        let mut curr = make_prefix(25, 27, 4);
        curr.active_mask = vec![0b1111].into();
        with_dfs_ctx!(
            curr = curr,
            components = &comps,
            target_bound = Uint::from_u64(1000),
            max_idx_3 = usize::MAX,
            max_idx_5 = usize::MAX,
            saved_states = vec![],
            |ptr| {
                let mut ctx_ref = DfsContextRef::from_handle(ptr).expect("Valid handle");
                assert_eq!(ctx_ref.last_idx(), 4);
                assert_eq!(ctx_ref.n_l(), Uint::from_u64(25));
                assert_eq!(ctx_ref.s_l(), Uint::from_u64(27));
                assert_eq!(ctx_ref.factors(), &[] as &[u64]);
                assert_eq!(ctx_ref.saved_states_len(), 0);
                assert_eq!(ctx_ref.bit_set().blocks, vec![0b1111]);

                let mut diff = smallvec::SmallVec::new();
                ctx_ref.intersect_bit_set(&[0b0011], &mut diff);
                assert_eq!(ctx_ref.bit_set().blocks, vec![0b0011]);

                ctx_ref.undo_intersect_bit_set(&diff);
                assert_eq!(ctx_ref.bit_set().blocks, vec![0b1111]);

                let _mut_ref = ctx_ref.bit_set_mut();
                let _ref_back = ctx_ref.get_ref();
            }
        );

        let limit = get_conjectural_limit();
        assert!(limit > Uint::from_u64(0));
    }

    #[test]
    fn test_dfs_candidate_inclusion_boundary_conditions() {
        crate::lean_ffi::initialize_lean_runtime();

        // Construct candidate components (odd primes)
        let mut comps = Vec::new();
        for i in 0..20 {
            let p = 101 + i * 2;
            comps.push(make_prime_power(p, p * p, p * p + p + 1));
        }

        let tb = Uint::from_u128(u128::MAX);

        // 1. Abundancy Ratio Boundary Condition
        // Prefix with s_l / n_l = 1990 / 1000 (= 1.99 < 2.0) with tb = u128::MAX passes check_and_evaluate_node
        {
            let mut curr_valid = make_prefix(1000, 1990, 0);
            curr_valid.sigma_mod24 = 3; // Touchard residue 3
            curr_valid.active_mask = vec![0xFFFFF; 1].into();
            curr_valid.factors = vec![7, 11, 13, 17, 19, 23, 29];

            with_dfs_ctx!(
                curr = curr_valid,
                components = &comps,
                target_bound = tb,
                max_idx_3 = 100,
                max_idx_5 = 100,
                saved_states = vec![],
                |ptr| {
                    let valid = __rust_dfs_check_evaluate(ptr, 0);
                    assert!(
                        valid,
                        "Valid candidate prefix with s_l/n_l = 1.99 < 2.0 must return true"
                    );
                }
            );

            // Exact abundancy ratio boundary: s_l / n_l = 2000 / 1000 (= 2.0) passes
            let mut curr_exact_abundancy = make_prefix(1000, 2000, 0);
            curr_exact_abundancy.sigma_mod24 = 3;
            curr_exact_abundancy.active_mask = vec![0xFFFFF; 1].into();
            curr_exact_abundancy.factors = vec![7, 11, 13, 17, 19, 23, 29];

            with_dfs_ctx!(
                curr = curr_exact_abundancy,
                components = &comps,
                target_bound = tb,
                max_idx_3 = 100,
                max_idx_5 = 100,
                saved_states = vec![],
                |ptr| {
                    let valid = __rust_dfs_check_evaluate(ptr, 0);
                    assert!(
                        valid,
                        "Exact target abundancy boundary s_l/n_l = 2.0 must return true"
                    );
                }
            );

            // Overflowing prefix with s_l / n_l = 2050 / 1000 (= 2.05 > 2.0) must fail
            let mut curr_overflow = make_prefix(1000, 2050, 0);
            curr_overflow.sigma_mod24 = 3;
            curr_overflow.active_mask = vec![0xFFFFF; 1].into();
            curr_overflow.factors = vec![7, 11, 13, 17, 19, 23, 29];

            with_dfs_ctx!(
                curr = curr_overflow,
                components = &comps,
                target_bound = tb,
                max_idx_3 = 100,
                max_idx_5 = 100,
                saved_states = vec![],
                |ptr| {
                    let valid = __rust_dfs_check_evaluate(ptr, 0);
                    assert!(
                        !valid,
                        "Candidate prefix overflowing abundancy > 2.0 must return false"
                    );
                }
            );
        }

        // 2. Exact Target Bound Boundary Condition
        // Prefix with n_l == target_bound should pass (<= target_bound is allowed)
        {
            let exact_bound = Uint::from_u64(500);
            let mut curr_exact = make_prefix(500, 1000, 0); // 1000/500 = 2.0
            curr_exact.sigma_mod24 = 19; // Touchard residue 19
            curr_exact.active_mask = vec![0xFFFFF; 1].into();
            curr_exact.factors = vec![7, 11, 13, 17, 19, 23, 29];

            with_dfs_ctx!(
                curr = curr_exact,
                components = &comps,
                target_bound = exact_bound,
                max_idx_3 = 100,
                max_idx_5 = 100,
                saved_states = vec![],
                |ptr| {
                    let valid = __rust_dfs_check_evaluate(ptr, 0);
                    assert!(valid, "Candidate prefix at exact target_bound (n_l == target_bound) must return true");
                }
            );

            // Prefix exceeding target bound (n_l = target_bound + 1) must fail
            let mut curr_exceeded = make_prefix(501, 1002, 0);
            curr_exceeded.sigma_mod24 = 19;
            curr_exceeded.active_mask = vec![0xFFFFF; 1].into();
            curr_exceeded.factors = vec![7, 11, 13, 17, 19, 23, 29];

            with_dfs_ctx!(
                curr = curr_exceeded,
                components = &comps,
                target_bound = exact_bound,
                max_idx_3 = 100,
                max_idx_5 = 100,
                saved_states = vec![],
                |ptr| {
                    let valid = __rust_dfs_check_evaluate(ptr, 0);
                    assert!(!valid, "Candidate prefix exceeding target bound (n_l > target_bound) must return false");
                }
            );
        }

        // 3. Touchard Mod-24 Reachability Boundary Condition
        // Prefixes with sigma_mod24 == 3 or 19 must pass
        {
            for &res in &[3u32, 19u32] {
                let mut curr_touchard = make_prefix(100, 195, 0);
                curr_touchard.sigma_mod24 = res;
                curr_touchard.active_mask = vec![0xFFFFF; 1].into();
                curr_touchard.factors = vec![7, 11, 13, 17, 19, 23, 29];

                with_dfs_ctx!(
                    curr = curr_touchard,
                    components = &comps,
                    target_bound = tb,
                    max_idx_3 = 100,
                    max_idx_5 = 100,
                    saved_states = vec![],
                    |ptr| {
                        let valid = __rust_dfs_check_evaluate(ptr, 0);
                        assert!(
                            valid,
                            "Candidate prefix with Touchard residue {} must return true",
                            res
                        );
                    }
                );
            }
        }

        // 4. Tail-padded Dynamic Starvation Unit Tests
        {
            // Test trace event serialization for dynamic starvation tail padding
            let event_padded = crate::trace::TraceEvent {
                work_unit_id: 1,
                step_index: 100,
                partition: None,
                factors: smallvec::smallvec![7, 11],
                n_l: Uint::from_u64(77),
                s_l: Uint::from_u64(96),
                reason: crate::trace::PruneReason::DynamicStarvation {
                    dynamic_best_achievable_fp: (1u128 << 64) + 1000,
                    lhs: Uint::from_u64(100),
                    rhs: Uint::from_u64(200),
                    tail_padded: true,
                },
                verification_status: "conditional: UALBF.QPN.AbundancyBound.abundancy_starvation (dynamic suffix bound assumed)",
            };
            let (tx, rx) = crossbeam_channel::bounded(10);
            let _ = crate::trace::send_trace_event(&tx, event_padded);
            let received = rx.recv().expect("Failed to receive trace event");
            let _json = format!("{:?}", received.reason);
            // Verify PruneReason pattern matching and trace event tail_padded tracking
            if let crate::trace::PruneReason::DynamicStarvation { tail_padded, .. } =
                received.reason
            {
                assert!(
                    tail_padded,
                    "TraceEvent must record tail_padded=true when tail padding is applied"
                );
            } else {
                panic!("Expected DynamicStarvation prune reason");
            }

            let event_unpadded = crate::trace::TraceEvent {
                work_unit_id: 1,
                step_index: 101,
                partition: None,
                factors: smallvec::smallvec![7, 11],
                n_l: Uint::from_u64(77),
                s_l: Uint::from_u64(96),
                reason: crate::trace::PruneReason::DynamicStarvation {
                    dynamic_best_achievable_fp: (1u128 << 64) + 500,
                    lhs: Uint::from_u64(100),
                    rhs: Uint::from_u64(200),
                    tail_padded: false,
                },
                verification_status: "conditional: UALBF.QPN.AbundancyBound.abundancy_starvation (dynamic suffix bound assumed)",
            };
            let _ = crate::trace::send_trace_event(&tx, event_unpadded);
            let received_unpadded = rx.recv().expect("Failed to receive trace event");
            if let crate::trace::PruneReason::DynamicStarvation { tail_padded, .. } =
                received_unpadded.reason
            {
                assert!(
                    !tail_padded,
                    "TraceEvent must record tail_padded=false when no tail padding is needed"
                );
            } else {
                panic!("Expected DynamicStarvation prune reason");
            }
        }
    }

    #[test]
    fn test_raycast_inconclusive_fallback_to_dfs_search() {
        crate::lean_ffi::initialize_lean_runtime();
        let stop_threshold = Uint::from_u32(50);
        let target_min = Uint::from_u64(1);
        let comp = make_prime_power(3, 9, 13);
        let comps = vec![comp];
        let tb = Uint::from_u64(1_000_000);
        let illegal_valuations: Vec<(Int, Int)> = vec![];
        let pruned_count = AtomicUsize::new(0);
        let math_interruptions = AtomicUsize::new(0);
        let active_primes = make_active_primes();
        let sigma_cache: crate::math_utils::SigmaCache = std::collections::HashMap::new();
        let lazy_cache = Arc::new(vec![std::sync::OnceLock::new()]);
        let backbone = crate::backbone::SearchBackbone::new(&comps, &lazy_cache);

        let suffix_abundance: Vec<u128> = vec![3u128 << 64; 129];

        // Case 1: s_l = 0 triggers Inconclusive -> check_and_evaluate_node returns true for DFS fallback
        let stop_threshold_zero = Uint::zero();
        let mut curr_inconclusive = make_prefix(0, 0, 0);
        curr_inconclusive.active_mask = vec![1; 1].into();
        curr_inconclusive.factors = vec![3, 5, 7, 11, 13, 17, 19];
        curr_inconclusive.sigma_mod24 = 3;

        let res_inconclusive = check_and_evaluate_node(
            &mut curr_inconclusive,
            &comps,
            &stop_threshold_zero,
            &target_min,
            &tb,
            &illegal_valuations,
            &suffix_abundance,
            &AtomicUsize::new(0),
            &pruned_count,
            &AtomicUsize::new(0),
            &AtomicUsize::new(0),
            &math_interruptions,
            1,
            &active_primes,
            &sigma_cache,
            None,
            100,
            100,
            &backbone,
            None,
            0,
            &AtomicU64::new(0),
            crate::obstruction::Mod3Partition::DivisibleBy3,
        );
        assert!(
            res_inconclusive,
            "Inconclusive raycasting must return true for DFS fallback"
        );

        // Case 2: Handled raycasting -> check_and_evaluate_node returns false
        let mut curr_handled = make_prefix(100, 195, 0);
        curr_handled.active_mask = vec![0; 1].into();
        curr_handled.factors = vec![3, 5, 7, 11, 13, 17, 19];
        curr_handled.sigma_mod24 = 3;

        let res_handled = check_and_evaluate_node(
            &mut curr_handled,
            &comps,
            &stop_threshold,
            &target_min,
            &tb,
            &illegal_valuations,
            &suffix_abundance,
            &AtomicUsize::new(0),
            &pruned_count,
            &AtomicUsize::new(0),
            &AtomicUsize::new(0),
            &math_interruptions,
            1,
            &active_primes,
            &sigma_cache,
            None,
            100,
            100,
            &backbone,
            None,
            0,
            &AtomicU64::new(0),
            crate::obstruction::Mod3Partition::DivisibleBy3,
        );
        assert!(
            !res_handled,
            "Handled raycasting must return false to conclude branch search"
        );
    }

    #[test]
    fn test_min_factors_pure_and_axiomatic_trace_statuses() {
        let _guard = crate::lean_ffi::ENV_LOCK.lock().unwrap();
        crate::lean_ffi::initialize_lean_runtime();

        struct ProofModeReset;
        impl Drop for ProofModeReset {
            fn drop(&mut self) {
                std::env::remove_var("UALBF_PROOF_MODE");
            }
        }
        let _reset = ProofModeReset;

        let mut comps = vec![];
        for i in 0..10 {
            comps.push(make_prime_power(101 + i, 100, 110));
        }
        // Helper to evaluate a node and capture the first TraceEvent (if any)
        let eval_with_trace = |mut curr_in: Prefix,
                               max_idx_3: usize,
                               max_idx_5: usize,
                               tb: Uint|
         -> (bool, Option<crate::trace::TraceEvent>) {
            let mut result_explore = false;
            let mut captured = None;
            with_dfs_ctx!(
                curr = curr_in,
                components = &comps,
                target_bound = tb,
                max_idx_3 = max_idx_3,
                max_idx_5 = max_idx_5,
                saved_states = vec![],
                |ptr| {
                    let (tx, rx) = crossbeam_channel::unbounded();
                    unsafe {
                        let ctx = &mut *(ptr as *mut DfsContext);
                        ctx.trace_tx = Some(tx);
                        result_explore = __rust_dfs_check_evaluate(ptr, 0);
                        captured = rx.try_recv().ok();
                    }
                }
            );
            (result_explore, captured)
        };

        let tb_1_rem = Uint::from_u64(1_000_000); // 100 * 100 <= 1e6 < 100 * 100 * 113^2
        let tb_4_rem = Uint::from_u64(1_000_000_000_000); // 100 * 100^4 = 1e10 <= 1e12 < 1e10 * 113^2
        let tb_6_rem = Uint::from_u128(10_000_000_000_000_000); // 100 * 100^6 = 1e14 <= 1e16 < 1e14 * 113^2

        // --- PURE MODE ---
        std::env::set_var("UALBF_PROOF_MODE", "pure");

        // 1. Pure mode, 3-divisible with 2 possible factors (curr=[3], max_allowed_universe=1) -> pruned with lean 7-factor theorem
        let mut curr_3_two = make_prefix(100, 195, 9);
        curr_3_two.factors = vec![3];
        curr_3_two.active_mask = vec![0x3FF; 1].into();
        let (explore, ev) = eval_with_trace(curr_3_two, 0, 0, tb_1_rem);
        assert!(
            !explore,
            "Pure mode must prune 3-divisible branch with < 7 possible factors"
        );
        let ev = ev.expect("Expected MinFactors trace event");
        assert_eq!(
            ev.verification_status,
            "lean: UALBF.Engine.baseline_component_bound_qpn"
        );
        match ev.reason {
            crate::trace::PruneReason::MinFactors {
                dynamic_min_factors,
                ..
            } => assert_eq!(dynamic_min_factors, 7),
            other => panic!("Expected MinFactors, got {:?}", other),
        }

        // 2. Pure mode, 3-divisible with 5 possible factors (curr=[3], max_allowed_universe=4) -> pruned with lean 7-factor theorem
        let mut curr_3_five = make_prefix(100, 195, 6);
        curr_3_five.factors = vec![3];
        curr_3_five.active_mask = vec![0x3FF; 1].into();
        let (explore, ev) = eval_with_trace(curr_3_five, 0, 0, tb_4_rem);
        assert!(
            !explore,
            "Pure mode must prune 3-divisible branch with 5 < 7 possible factors"
        );
        let ev = ev.expect("Expected MinFactors trace event for 5 factors in pure mode");
        assert_eq!(
            ev.verification_status,
            "lean: UALBF.Engine.baseline_component_bound_qpn"
        );
        assert!(
            !ev.is_critical(),
            "Proven 7-factor MinFactors trace event must not be marked critical"
        );
        match ev.reason {
            crate::trace::PruneReason::MinFactors {
                dynamic_min_factors,
                ..
            } => assert_eq!(dynamic_min_factors, 7),
            other => panic!("Expected MinFactors, got {:?}", other),
        }

        // 3. Pure mode, coprime to 3 with 6 possible factors -> pruned with lean 7-factor theorem
        let mut curr_c3 = make_prefix(100, 195, 4);
        curr_c3.active_mask = vec![0x3FF; 1].into();
        let (explore, ev) = eval_with_trace(curr_c3, 2, 10, tb_6_rem);
        assert!(!explore);
        let ev = ev.expect("Expected MinFactors trace event for coprime-to-3");
        assert_eq!(
            ev.verification_status,
            "lean: UALBF.Engine.coprime_3_component_bound_qpn"
        );
        match ev.reason {
            crate::trace::PruneReason::MinFactors {
                dynamic_min_factors,
                ..
            } => assert_eq!(dynamic_min_factors, 7),
            other => panic!("Expected MinFactors, got {:?}", other),
        }

        // 4. Pure mode, coprime to 15 with 6 possible factors -> pruned with lean 15-factor theorem
        let mut curr_c15 = make_prefix(100, 195, 4);
        curr_c15.active_mask = vec![0x3FF; 1].into();
        let (explore, ev) = eval_with_trace(curr_c15, 2, 3, tb_6_rem);
        assert!(!explore);
        let ev = ev.expect("Expected MinFactors trace event for coprime-to-15");
        assert_eq!(
            ev.verification_status,
            "lean: UALBF.Engine.prasad_sunitha_component_bound_qpn"
        );
        match ev.reason {
            crate::trace::PruneReason::MinFactors {
                dynamic_min_factors,
                ..
            } => assert_eq!(dynamic_min_factors, 15),
            other => panic!("Expected MinFactors, got {:?}", other),
        }

        // --- AXIOMATIC MODE ---
        std::env::set_var("UALBF_PROOF_MODE", "axiomatic");

        // 5. Axiomatic mode, 3-divisible with 5 possible factors -> pruned with lean 7-factor theorem (no gap)
        let mut curr_ax_gap = make_prefix(100, 195, 6);
        curr_ax_gap.factors = vec![3];
        curr_ax_gap.active_mask = vec![0x3FF; 1].into();
        let (explore, ev) = eval_with_trace(curr_ax_gap, 0, 0, tb_4_rem);
        assert!(!explore);
        let ev = ev.expect("Expected MinFactors trace event in axiomatic mode");
        assert_eq!(
            ev.verification_status,
            "lean: UALBF.Engine.baseline_component_bound_qpn"
        );
        assert!(
            !ev.is_critical(),
            "Proven 7-factor MinFactors trace event must not be marked critical"
        );
        match ev.reason {
            crate::trace::PruneReason::MinFactors {
                dynamic_min_factors,
                ..
            } => assert_eq!(dynamic_min_factors, 7),
            other => panic!("Expected MinFactors, got {:?}", other),
        }

        // 6. Axiomatic mode, 3-divisible with 2 possible factors (< 3) -> still stamped with lean 3-factor theorem
        let mut curr_ax_proved = make_prefix(100, 195, 9);
        curr_ax_proved.factors = vec![3];
        curr_ax_proved.active_mask = vec![0x3FF; 1].into();
        let (explore, ev) = eval_with_trace(curr_ax_proved, 0, 0, tb_1_rem);
        assert!(!explore);
        let ev = ev.expect("Expected MinFactors trace event for < 3 factors in axiomatic mode");
        assert_eq!(
            ev.verification_status,
            "lean: UALBF.Engine.baseline_component_bound_qpn"
        );
    }

    #[test]
    fn test_emit_bounded_proof_tree_deterministic_and_sound_schema() {
        let cert1 = emit_bounded_proof_tree(10_000);
        let cert2 = emit_bounded_proof_tree(10_000);
        assert_eq!(cert1, cert2, "Proof-tree emission must be deterministic");
        assert_eq!(cert1.bound, "10000");

        let json = serde_json::to_string(&cert1).unwrap();
        assert!(
            !json.contains("cdg_forced_cascade"),
            "Emitted proof tree must never contain unsound cdg_forced_cascade"
        );
        assert!(
            !json.contains("ruleB_pruning"),
            "Emitted proof tree must never contain unverified ruleB_pruning"
        );
        assert!(
            json.contains("split_prime_power") && json.contains("split_bipartition"),
            "Emitted proof tree should exercise both prime-power and bipartition splits"
        );
    }

    #[test]
    fn test_forced_div_overflow_returns_none_and_terminates_at_u128_max() {
        use crate::trace::{CertLeafReason, CertTreeNode};

        // 3^82 > u128::MAX, so checked_pow overflows and forced_div returns None.
        let mut overflow_pow_state = CertBranchState::root();
        overflow_pow_state.higher_divs.push((3, 82));
        assert_eq!(overflow_pow_state.forced_div(), None);

        // Even when bound == u128::MAX, build_proof_tree_node terminates immediately with TargetBound.
        let mut ctx = ProofTreeBuildCtx::new(None, false);
        let node = build_proof_tree_node(&overflow_pow_state, u128::MAX, &mut ctx).unwrap();
        assert_eq!(
            node,
            CertTreeNode::Leaf {
                reason: CertLeafReason::TargetBound,
            }
        );

        // Multiplication overflow in forced_div also returns None and terminates with TargetBound.
        let mut overflow_mul_state = CertBranchState::root();
        overflow_mul_state.prefix_prod = u128::MAX / 2;
        overflow_mul_state.higher_divs.push((3, 2));
        assert_eq!(overflow_mul_state.forced_div(), None);
        let node_mul = build_proof_tree_node(&overflow_mul_state, u128::MAX, &mut ctx).unwrap();
        assert_eq!(
            node_mul,
            CertTreeNode::Leaf {
                reason: CertLeafReason::TargetBound,
            }
        );
    }

    #[test]
    fn test_with_exact_and_bipartition_checked_arithmetic_no_panic_or_wrap() {
        // with_exact returns structured ArithmeticOverflow when prefix_prod * p^(2e) overflows.
        let mut large_state = CertBranchState::root();
        large_state.prefix_prod = u128::MAX / 2;
        let err = large_state.with_exact(3, 1).unwrap_err();
        assert!(matches!(err, ProofTreeError::ArithmeticOverflow { .. }));
        assert!(err.to_string().contains("overflow"));

        // Bipartition: 2 * z^2 * prefix_prod + 1 overflow returns ArithmeticOverflow.
        let err_two_n = cert_bipartition_leaf_reason(3, u128::MAX / 4, 13).unwrap_err();
        assert!(matches!(
            err_two_n,
            ProofTreeError::ArithmeticOverflow { .. }
        ));

        // Bipartition: sigma_prefix * sigma(z^2) overflow returns ArithmeticOverflow.
        // Choose prefix_prod = 1, z = 3 (z_sq = 9, 2*9*1 + 1 = 19), sigma_prefix = u128::MAX / 2
        // Wait: to enter the `else` branch, 2*z^2*prefix_prod + 1 must be a multiple of sigma_prefix.
        // Use z = 3 (z_sq = 9, sigma(9) = 13), prefix_prod = 1, and a sigma_prefix that divides 2*z^2*prefix_prod + 1
        // while sigma_prefix * 13 overflows u128:
        // Pick prefix_prod = (u128::MAX / 18) - 1, then two_n_plus_one = 18 * prefix_prod + 1 <= u128::MAX.
        // Set sigma_prefix = two_n_plus_one, so two_n_plus_one.is_multiple_of(sigma_prefix) is true,
        // and sigma_prefix * sigma(9) = two_n_plus_one * 13 > u128::MAX!
        let prefix_prod = (u128::MAX / 18) - 1;
        let sigma_prefix = 18u128 * prefix_prod + 1;
        let err_sigma = cert_bipartition_leaf_reason(3, prefix_prod, sigma_prefix).unwrap_err();
        assert!(matches!(
            err_sigma,
            ProofTreeError::ArithmeticOverflow {
                context: "bipartition sigma_prefix * sigma(z^2)"
            }
        ));
    }

    #[test]
    fn test_emit_bounded_proof_tree_checked_respects_cancellation_flag() {
        let shutdown = std::sync::atomic::AtomicBool::new(true);
        let err = emit_bounded_proof_tree_checked(10_000, Some(&shutdown), false).unwrap_err();
        assert!(matches!(err, ProofTreeError::Interrupted { .. }));
        assert!(err.to_string().contains("interrupted"));
    }

    #[test]
    fn test_prefix_5_squared_not_starved_under_10_43() {
        crate::lean_ffi::initialize_lean_runtime();

        let odd_primes: Vec<u64> = vec![
            3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
        ];
        let mut comps: Vec<PrimePower> = Vec::new();
        for &p in &odd_primes {
            let p_u = Uint::from_u64(p);
            for e in 1..=4u32 {
                let two_e = 2 * e;
                let mut val = Uint::one();
                let mut sigma = Uint::one();
                for _ in 0..two_e {
                    val *= p_u;
                    sigma += val;
                }
                let shifted = sigma << 64;
                let div_res: Uint = shifted / val;
                let mut ab = div_res.as_u128();
                if shifted % val != Uint::zero() {
                    ab += 1;
                }
                comps.push(PrimePower {
                    p,
                    two_e,
                    val,
                    sigma,
                    sigma_factors: vec![],
                    needs_rho: vec![],
                    abundance_fp: ab,
                });
            }
        }

        // Phase 1 sorts by descending abundance_fp (p^8 before p^2 for each prime).
        comps.sort_by_key(|c| std::cmp::Reverse(c.abundance_fp));

        let max_idx_3 = comps.iter().rposition(|c| c.p == 3).unwrap_or(0);
        let max_idx_5 = comps.iter().rposition(|c| c.p == 5).unwrap_or(0);
        let idx_5_sq = comps
            .iter()
            .position(|c| c.p == 5 && c.two_e == 2)
            .expect("5^2 component must exist");
        let idx_after_5 = max_idx_5 + 1;

        let lazy_cache = make_lazy_cache(comps.len());
        let backbone = crate::backbone::SearchBackbone::new(&comps, &lazy_cache);

        let target_min = Uint::from_u32(10).pow(35);
        let target_bound = Uint::from_u32(10).pow(43);
        let stop_threshold = Uint::from_u64(100_000_000_000);

        assert_eq!(
            backbone.max_allowed_factors(idx_after_5, Uint::from_u64(25), target_bound),
            14
        );

        let suffix_abundance: Vec<u128> = (0..=20)
            .map(|k| crate::lean_ffi::get_static_suffix_bound(k as u32))
            .collect();

        let mut curr = Prefix {
            n_l: Uint::from_u64(25),
            s_l: Uint::from_u64(31),
            last_idx: idx_after_5,
            factors: vec![5],
            sigma_factors: vec![Uint::from_u64(31)],
            sigma_factors_u64: vec![31],
            active_mask: backbone.compatibility_matrix[idx_5_sq].clone().into(),
            sigma_mod24: 31 % 24,
        };

        let illegal_valuations: Vec<(Int, Int)> = vec![];
        let count = AtomicUsize::new(0);
        let pruned_count = AtomicUsize::new(0);
        let abundance_pruned = AtomicUsize::new(0);
        let completed_weight_scaled = AtomicUsize::new(0);
        let math_interruptions = AtomicUsize::new(0);
        let active_primes = make_active_primes();
        let sigma_cache: crate::math_utils::SigmaCache = HashMap::new();
        let (tx, rx) = crossbeam_channel::bounded(16);

        let should_explore = check_and_evaluate_node(
            &mut curr,
            &comps,
            &stop_threshold,
            &target_min,
            &target_bound,
            &illegal_valuations,
            &suffix_abundance,
            &count,
            &pruned_count,
            &abundance_pruned,
            &completed_weight_scaled,
            &math_interruptions,
            1000,
            &active_primes,
            &sigma_cache,
            None,
            max_idx_3,
            max_idx_5,
            &backbone,
            Some(&tx),
            0,
            &AtomicU64::new(0),
            crate::obstruction::Mod3Partition::DivisibleBy3,
        );

        assert!(
            should_explore,
            "Prefix N_L = 5^2 must not be pruned by unconditional or dynamic starvation under 10^43"
        );
        assert_eq!(
            abundance_pruned.load(Ordering::Relaxed),
            0,
            "No abundance/starvation prune should fire for N_L = 5^2 under 10^43"
        );
        assert!(
            rx.try_recv().is_err(),
            "No starvation trace event should be emitted for N_L = 5^2 under 10^43"
        );
    }

    #[test]
    fn test_coprime_to_3_reachability_prune_and_bounds() {
        crate::lean_ffi::initialize_lean_runtime();
        let stop_threshold = Uint::from_u128(100_000_000_000);
        let target_min = Uint::from_u64(1);
        // Set target_bound = 9000 so 5^2 * 17^2 = 7225 fits, while the next omitted prime
        // q = 19 satisfies 5^2 * 19^2 = 9025 > 9000 (so no omitted prime above the table can fit).
        let tight_target_bound = Uint::from_u64(9000);
        // Set mid_target_bound = 10^11 so max_allowed_universe allows 4..6 total factors
        // (above baseline_proof_bound=3, below div_5_coprime_3_bound=7), proving factor_3_starved is active.
        let mid_target_bound = Uint::from_u64(100_000_000_000);
        let illegal_valuations: Vec<(Int, Int)> = vec![];
        let suffix_abundance: Vec<u128> = vec![3u128 << 64; 129];
        let active_primes = make_active_primes();
        let sigma_cache: crate::math_utils::SigmaCache = HashMap::new();

        // Component 0: p = 5, val = 25, sigma = 31 (31 % 3 == 1)
        // Component 1: p = 17, val = 289, sigma = 307 (307 % 3 == 1)
        // Neither has 3 | sigma, and no omitted prime >= 19 fits in tight_target_bound = 9000,
        // so in CoprimeTo3 mode with s_l = 31 (mod 3 != 0), Mod3Reachability MUST prune.
        let comps_no_div3 = vec![make_prime_power(5, 25, 31), make_prime_power(17, 289, 307)];
        let lazy_cache = Arc::new(
            std::iter::repeat_with(std::sync::OnceLock::new)
                .take(comps_no_div3.len())
                .collect::<Vec<_>>(),
        );
        let backbone = crate::backbone::SearchBackbone::new(&comps_no_div3, &lazy_cache);

        let mut curr = make_prefix(25, 31, 1);
        curr.factors = vec![5];
        curr.active_mask = vec![0b10u64].into();
        curr.sigma_mod24 = 3; // Touchard reachable so only Mod3Reachability fires

        let (tx, rx) = crossbeam_channel::bounded(16);
        let should_explore = check_and_evaluate_node(
            &mut curr,
            &comps_no_div3,
            &stop_threshold,
            &target_min,
            &tight_target_bound,
            &illegal_valuations,
            &suffix_abundance,
            &AtomicUsize::new(0),
            &AtomicUsize::new(0),
            &AtomicUsize::new(0),
            &AtomicUsize::new(0),
            &AtomicUsize::new(0),
            100,
            &active_primes,
            &sigma_cache,
            None,
            0,
            0,
            &backbone,
            Some(&tx),
            0,
            &AtomicU64::new(0),
            crate::obstruction::Mod3Partition::CoprimeTo3,
        );
        assert!(
            !should_explore,
            "CoprimeTo3 must prune when 3 ∤ s_l, no omitted prime fits, and no remaining active component has 3 | sigma"
        );
        let ev = rx.recv().expect("Expected Mod3Reachability trace event");
        assert_eq!(
            ev.partition,
            Some(crate::obstruction::Mod3Partition::CoprimeTo3)
        );
        assert_eq!(
            ev.verification_status,
            "lean: UALBF.Engine.Mod3Bridge.coprime_3_reachability_soundness"
        );
        assert!(matches!(
            ev.reason,
            crate::trace::PruneReason::Mod3Reachability { s_l_mod3: 1 }
        ));

        // Now include component p = 7, val = 49, sigma = 57 (3 | 57):
        // Mod3Reachability must NOT fire; instead div_5_coprime_3_bound (since 5 is in factors
        // and CoprimeTo3 sets factor_3_starved = true even when max_idx_3 == 0) fires!
        let comps_with_div3 = vec![make_prime_power(5, 25, 31), make_prime_power(7, 49, 57)];
        let lazy_cache2 = Arc::new(
            std::iter::repeat_with(std::sync::OnceLock::new)
                .take(comps_with_div3.len())
                .collect::<Vec<_>>(),
        );
        let backbone2 = crate::backbone::SearchBackbone::new(&comps_with_div3, &lazy_cache2);
        let mut curr2 = make_prefix(25, 49, 0);
        curr2.factors = vec![5];
        curr2.active_mask = vec![0b11u64].into();
        curr2.sigma_mod24 = 3;

        let (tx2, rx2) = crossbeam_channel::bounded(16);
        let should_explore2 = check_and_evaluate_node(
            &mut curr2,
            &comps_with_div3,
            &stop_threshold,
            &target_min,
            &mid_target_bound,
            &illegal_valuations,
            &suffix_abundance,
            &AtomicUsize::new(0),
            &AtomicUsize::new(0),
            &AtomicUsize::new(0),
            &AtomicUsize::new(0),
            &AtomicUsize::new(0),
            100,
            &active_primes,
            &sigma_cache,
            None,
            0,
            0,
            &backbone2,
            Some(&tx2),
            0,
            &AtomicU64::new(0),
            crate::obstruction::Mod3Partition::CoprimeTo3,
        );
        assert!(!should_explore2);
        let ev2 = rx2.recv().expect("Expected MinFactors trace event");
        assert_eq!(
            ev2.verification_status, "lean: UALBF.Engine.coprime_3_component_bound_qpn",
            "CoprimeTo3 must keep div_5_coprime_3 bound active even when last_idx == 0"
        );
    }

    #[test]
    fn test_check_and_evaluate_node_emits_direct_qpn_leaf_candidate() {
        crate::lean_ffi::initialize_lean_runtime();
        let comps: Vec<PrimePower> = vec![];
        let lazy_cache = make_lazy_cache(0);
        let backbone = crate::backbone::SearchBackbone::new(&comps, &lazy_cache);

        let target_min = Uint::from_u64(100);
        let target_bound = Uint::from_u64(1_000);
        let stop_threshold = Uint::from_u64(1_000);
        let suffix_abundance: Vec<u128> = vec![1u128 << 64; 8];

        // Synthetic leaf node satisfying sigma(N) == 2N + 1 within [target_min, target_bound]
        let n_l = Uint::from_u64(225);
        let s_l = Uint::from_u64(451); // 2 * 225 + 1
        let mut curr = Prefix {
            n_l,
            s_l,
            last_idx: 0,
            factors: vec![3, 5],
            sigma_factors: vec![Uint::from_u64(451)],
            sigma_factors_u64: vec![451],
            active_mask: vec![].into(),
            sigma_mod24: 451 % 24,
        };

        let illegal_valuations: Vec<(Int, Int)> = vec![];
        let count = AtomicUsize::new(0);
        let pruned_count = AtomicUsize::new(0);
        let abundance_pruned = AtomicUsize::new(0);
        let completed_weight_scaled = AtomicUsize::new(0);
        let math_interruptions = AtomicUsize::new(0);
        let active_primes = make_active_primes();
        let sigma_cache: crate::math_utils::SigmaCache = HashMap::new();
        let (event_tx, event_rx) = crossbeam_channel::bounded(16);

        let should_explore = check_and_evaluate_node(
            &mut curr,
            &comps,
            &stop_threshold,
            &target_min,
            &target_bound,
            &illegal_valuations,
            &suffix_abundance,
            &count,
            &pruned_count,
            &abundance_pruned,
            &completed_weight_scaled,
            &math_interruptions,
            1000,
            &active_primes,
            &sigma_cache,
            Some(&event_tx),
            0,
            0,
            &backbone,
            None,
            0,
            &AtomicU64::new(0),
            crate::obstruction::Mod3Partition::DivisibleBy3,
        );
        assert!(!should_explore);

        let received = event_rx
            .try_recv()
            .expect("Direct QPN leaf must emit SearchEvent::Candidate");
        match received {
            crate::events::SearchEvent::Candidate {
                len,
                factors_str,
                rem_str,
            } => {
                assert_eq!(len, 2);
                assert_eq!(factors_str, "225");
                assert_eq!(rem_str, "");
            }
            other => panic!("Expected SearchEvent::Candidate, got {:?}", other),
        }
    }

    #[test]
    fn test_end_to_end_complete_interval_bipartition_with_live_raycast() {
        let _guard = crate::lean_ffi::ENV_LOCK.lock().unwrap();
        std::env::remove_var("UALBF_PROOF_MODE");
        crate::lean_ffi::initialize_lean_runtime();

        // Target interval [1, 2e19] allows >= 9 prime factors so prefixes survive MinFactors
        // and reach live exact ray-casting at stop_threshold = 200 (or prefix table exhaustion).
        let target_min = Uint::from_u64(1);
        let target_bound = Uint::from_u128(20_000_000_000_000_000_000u128);
        let stop_threshold = Uint::from_u64(200);

        let effective_limit =
            crate::sieve::compute_effective_sieve_limit(0, stop_threshold, target_bound);
        assert!(
            effective_limit >= 13,
            "Expected effective_limit >= 13 for stop_threshold=200, got {}",
            effective_limit
        );

        let partition = crate::obstruction::Mod3Partition::DivisibleBy3;
        let sieve_res = crate::sieve::phase1_global_annihilation_sieve(
            effective_limit,
            0,
            target_bound,
            partition,
        );
        let comps = sieve_res.components;
        let sigma_cache = sieve_res.sigma_cache;
        assert!(
            !comps.is_empty(),
            "Dynamic sieve must produce valid prime powers"
        );
        assert!(
            comps.iter().any(|c| c.two_e > 8),
            "Dynamic sieve must enumerate high exponents (2e > 8) without fixed truncation"
        );

        let lazy_cache = make_lazy_cache(comps.len());
        let backbone = crate::backbone::SearchBackbone::new(&comps, &lazy_cache);
        let max_idx_3 = comps
            .iter()
            .enumerate()
            .filter(|(_, c)| c.p == 3)
            .map(|(i, _)| i)
            .max()
            .unwrap_or(0);
        let max_idx_5 = comps
            .iter()
            .enumerate()
            .filter(|(_, c)| c.p == 5)
            .map(|(i, _)| i)
            .max()
            .unwrap_or(0);

        // Universe-sound suffix_abundance table (independent of components.len())
        let suffix_abundance: Vec<u128> = (0..=64)
            .map(|k| crate::lean_ffi::get_static_suffix_bound(k as u32))
            .collect();

        let illegal_valuations: Vec<(Int, Int)> = vec![];
        let count = AtomicUsize::new(0);
        let pruned_count = AtomicUsize::new(0);
        let abundance_pruned = AtomicUsize::new(0);
        let completed_weight_scaled = AtomicUsize::new(0);
        let math_interruptions = AtomicUsize::new(0);
        let active_primes = make_active_primes();
        let step_counter = AtomicU64::new(0);
        let mask_words = comps.len().div_ceil(64).max(1);

        // Run a real Rust DFS over the prefix table invoking check_and_evaluate_node
        // (which triggers live phase4_exact_ray_casting at stop_threshold or table exhaustion).
        let mut stack: Vec<(Prefix, usize)> = Vec::new();
        for (i, comp) in comps.iter().enumerate() {
            let mut active_mask = vec![0u64; mask_words];
            for (w_idx, w) in backbone.compatibility_matrix[i].iter().enumerate() {
                if w_idx < active_mask.len() {
                    active_mask[w_idx] = *w;
                }
            }
            let sigma_u64: Vec<u64> = comp
                .sigma_factors
                .iter()
                .filter_map(|f| u64::try_from(*f).ok())
                .collect();
            let prefix = Prefix {
                n_l: comp.val,
                s_l: comp.sigma,
                last_idx: i + 1,
                factors: vec![comp.p],
                sigma_factors: comp.sigma_factors.clone(),
                sigma_factors_u64: sigma_u64,
                active_mask: active_mask.into(),
                sigma_mod24: u32::try_from(comp.sigma % Uint::from_u64(24)).unwrap_or(0),
            };
            stack.push((prefix, i + 1));
        }

        while let Some((mut curr, next_start)) = stack.pop() {
            let should_explore = check_and_evaluate_node(
                &mut curr,
                &comps,
                &stop_threshold,
                &target_min,
                &target_bound,
                &illegal_valuations,
                &suffix_abundance,
                &count,
                &pruned_count,
                &abundance_pruned,
                &completed_weight_scaled,
                &math_interruptions,
                1000,
                &active_primes,
                &sigma_cache,
                None,
                max_idx_3,
                max_idx_5,
                &backbone,
                None,
                0,
                &step_counter,
                partition,
            );
            if !should_explore {
                continue;
            }
            for j in next_start..comps.len() {
                let word = j / 64;
                let bit = j % 64;
                if word >= curr.active_mask.len() || (curr.active_mask[word] & (1u64 << bit)) == 0 {
                    continue;
                }
                let c = &comps[j];
                let (Some(new_n), Some(new_s)) =
                    (curr.n_l.checked_mul(c.val), curr.s_l.checked_mul(c.sigma))
                else {
                    continue;
                };
                if new_n > target_bound {
                    continue;
                }
                let mut new_mask = curr.active_mask.to_vec();
                for (w_idx, w) in backbone.compatibility_matrix[j].iter().enumerate() {
                    if w_idx < new_mask.len() {
                        new_mask[w_idx] &= *w;
                    }
                }
                let mut new_factors = curr.factors.clone();
                new_factors.push(c.p);
                let mut new_sf = curr.sigma_factors.clone();
                new_sf.extend_from_slice(&c.sigma_factors);
                let mut new_sf64 = curr.sigma_factors_u64.clone();
                for f in &c.sigma_factors {
                    if let Ok(v) = u64::try_from(*f) {
                        new_sf64.push(v);
                    }
                }
                let next_prefix = Prefix {
                    n_l: new_n,
                    s_l: new_s,
                    last_idx: j + 1,
                    factors: new_factors,
                    sigma_factors: new_sf,
                    sigma_factors_u64: new_sf64,
                    active_mask: new_mask.into(),
                    sigma_mod24: u32::try_from(new_s % Uint::from_u64(24)).unwrap_or(0),
                };
                stack.push((next_prefix, j + 1));
            }
        }

        let raycast_invocations = count.load(Ordering::Relaxed);
        let interruptions = math_interruptions.load(Ordering::Relaxed);
        assert!(
            raycast_invocations > 0,
            "Exact ray-casting must execute on live prefixes during complete interval search"
        );
        assert_eq!(
            interruptions, 0,
            "Complete interval bipartition search must finish with zero math_interruptions"
        );
    }

    #[test]
    fn test_check_and_evaluate_node_exact_qpn_prefix_emits_candidate_not_overflow_kill() {
        crate::lean_ffi::initialize_lean_runtime();

        let primes = [3u64, 5, 7, 11];
        let mut comps = Vec::new();
        for &p in &primes {
            let p_u = Uint::from_u64(p);
            let val = p_u * p_u;
            let sigma = val + p_u + Uint::one();
            let shifted = sigma << 64;
            let div_res: Uint = shifted / val;
            let mut ab = div_res.as_u128();
            if shifted % val != Uint::zero() {
                ab += 1;
            }
            comps.push(PrimePower {
                p,
                two_e: 2,
                val,
                sigma,
                sigma_factors: vec![],
                needs_rho: vec![],
                abundance_fp: ab,
            });
        }
        comps.sort_by_key(|c| std::cmp::Reverse(c.abundance_fp));

        let max_idx_3 = comps.iter().rposition(|c| c.p == 3).unwrap_or(0);
        let max_idx_5 = comps.iter().rposition(|c| c.p == 5).unwrap_or(0);
        let lazy_cache = make_lazy_cache(comps.len());
        let backbone = crate::backbone::SearchBackbone::new(&comps, &lazy_cache);

        let target_min = Uint::from_u32(10).pow(35);
        let target_bound = Uint::from_u32(10).pow(43);
        let stop_threshold = Uint::from_u64(100_000_000_000);
        let suffix_abundance: Vec<u128> = (0..=20)
            .map(|k| crate::lean_ffi::get_static_suffix_bound(k as u32))
            .collect();

        // Synthetic exact QPN prefix: s_l == 2 * n_l + 1 with n_l < target_min.
        // Choose n_l = 9 so s_l = 19 ≡ 19 (mod 24), passing the Touchard mod-24 filter.
        let n_l = Uint::from_u64(9);
        let s_l = Uint::from_u64(19);
        let mut curr = Prefix {
            n_l,
            s_l,
            last_idx: 0,
            factors: vec![3, 5],
            sigma_factors: vec![s_l],
            sigma_factors_u64: vec![19],
            active_mask: crate::state::BitSet::new(),
            sigma_mod24: 19,
        };

        let illegal_valuations: Vec<(Int, Int)> = vec![];
        let count = AtomicUsize::new(0);
        let pruned_count = AtomicUsize::new(0);
        let abundance_pruned = AtomicUsize::new(0);
        let completed_weight_scaled = AtomicUsize::new(0);
        let math_interruptions = AtomicUsize::new(0);
        let active_primes = make_active_primes();
        let sigma_cache: crate::math_utils::SigmaCache = HashMap::new();
        let (event_tx, event_rx) = crossbeam_channel::bounded(16);
        let (trace_tx, trace_rx) = crossbeam_channel::bounded(16);

        let should_explore = check_and_evaluate_node(
            &mut curr,
            &comps,
            &stop_threshold,
            &target_min,
            &target_bound,
            &illegal_valuations,
            &suffix_abundance,
            &count,
            &pruned_count,
            &abundance_pruned,
            &completed_weight_scaled,
            &math_interruptions,
            1000,
            &active_primes,
            &sigma_cache,
            Some(&event_tx),
            max_idx_3,
            max_idx_5,
            &backbone,
            Some(&trace_tx),
            0,
            &AtomicU64::new(0),
            crate::obstruction::Mod3Partition::DivisibleBy3,
        );

        assert!(
            !should_explore,
            "Exact QPN prefix must return false to skip proper extensions (N_R > 1)"
        );
        assert_eq!(
            abundance_pruned.load(Ordering::Relaxed),
            0,
            "Exact QPN prefix must not increment abundance_pruned"
        );
        assert!(
            trace_rx.try_recv().is_err(),
            "Exact QPN prefix must not emit PruneReason::OverflowKill"
        );

        match event_rx.try_recv() {
            Ok(crate::events::SearchEvent::Candidate {
                len,
                factors_str,
                rem_str,
            }) => {
                assert_eq!(len, 2);
                assert_eq!(factors_str, "9");
                assert_eq!(rem_str, "");
            }
            other => panic!("Expected SearchEvent::Candidate, got {:?}", other),
        }

        // Strict overflow (s_l == 2 * n_l + 2) must trigger PruneReason::OverflowKill.
        let mut overflow_curr = Prefix {
            n_l: Uint::from_u64(9),
            s_l: Uint::from_u64(20),
            last_idx: 0,
            factors: vec![3, 5],
            sigma_factors: vec![Uint::from_u64(20)],
            sigma_factors_u64: vec![20],
            active_mask: crate::state::BitSet::new(),
            sigma_mod24: 19,
        };
        let overflow_explore = check_and_evaluate_node(
            &mut overflow_curr,
            &comps,
            &stop_threshold,
            &target_min,
            &target_bound,
            &illegal_valuations,
            &suffix_abundance,
            &count,
            &pruned_count,
            &abundance_pruned,
            &completed_weight_scaled,
            &math_interruptions,
            1000,
            &active_primes,
            &sigma_cache,
            Some(&event_tx),
            max_idx_3,
            max_idx_5,
            &backbone,
            Some(&trace_tx),
            0,
            &AtomicU64::new(0),
            crate::obstruction::Mod3Partition::DivisibleBy3,
        );

        assert!(!overflow_explore);
        assert_eq!(abundance_pruned.load(Ordering::Relaxed), 1);
        assert!(
            event_rx.try_recv().is_err(),
            "Overflow prefix must not emit SearchEvent::Candidate"
        );
        match trace_rx.try_recv() {
            Ok(ev) => {
                assert!(matches!(
                    ev.reason,
                    crate::trace::PruneReason::OverflowKill { .. }
                ));
                assert_eq!(
                    ev.verification_status,
                    "lean: UALBF.QPN.AbundancyBound.abundancy_overflow_kill_sound"
                );
            }
            Err(e) => panic!("Expected OverflowKill trace event, got {:?}", e),
        }

        // 512-bit overflow edge case: when 2 * curr.n_l + 1 overflows Uint,
        // check_and_evaluate_node must skip OverflowKill conservatively without panicking.
        let mut u512_overflow_curr = Prefix {
            n_l: Uint::one() << 511,
            s_l: Uint::MAX,
            last_idx: 0,
            factors: vec![3, 5],
            sigma_factors: vec![Uint::from_u64(19)],
            sigma_factors_u64: vec![19],
            active_mask: crate::state::BitSet::new(),
            sigma_mod24: 19,
        };
        let prev_abundance_pruned = abundance_pruned.load(Ordering::Relaxed);
        let _ = check_and_evaluate_node(
            &mut u512_overflow_curr,
            &comps,
            &stop_threshold,
            &target_min,
            &target_bound,
            &illegal_valuations,
            &suffix_abundance,
            &count,
            &pruned_count,
            &abundance_pruned,
            &completed_weight_scaled,
            &math_interruptions,
            1000,
            &active_primes,
            &sigma_cache,
            Some(&event_tx),
            max_idx_3,
            max_idx_5,
            &backbone,
            Some(&trace_tx),
            0,
            &AtomicU64::new(0),
            crate::obstruction::Mod3Partition::DivisibleBy3,
        );
        assert!(
            event_rx.try_recv().is_err(),
            "512-bit overflow prefix must not emit a false SearchEvent::Candidate"
        );
        while let Ok(ev) = trace_rx.try_recv() {
            assert!(
                !matches!(ev.reason, crate::trace::PruneReason::OverflowKill { .. }),
                "512-bit overflow of 2 * n_l + 1 must skip OverflowKill conservatively"
            );
        }
        assert_eq!(
            abundance_pruned.load(Ordering::Relaxed),
            prev_abundance_pruned,
            "512-bit overflow prefix must not increment abundance_pruned via OverflowKill"
        );
    }

    fn build_small_standalone_components() -> Vec<PrimePower> {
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

    #[test]
    fn test_should_enable_trace_gating() {
        #[cfg(feature = "signing")]
        {
            assert!(should_enable_trace(false));
            assert!(should_enable_trace(true));
        }
        #[cfg(not(feature = "signing"))]
        {
            assert!(!should_enable_trace(false));
            assert!(should_enable_trace(true));
        }
    }

    struct TempTestDir(std::path::PathBuf);
    impl TempTestDir {
        fn new(prefix: &str) -> Self {
            static COUNTER: AtomicU64 = AtomicU64::new(0);
            let id = COUNTER.fetch_add(1, Ordering::Relaxed);
            let path = std::env::temp_dir().join(format!(
                "ualbf_{}_{}_{}",
                prefix,
                std::process::id(),
                id
            ));
            let _ = std::fs::remove_dir_all(&path);
            std::fs::create_dir_all(&path).expect("create temp test dir");
            Self(path)
        }
        fn path(&self) -> &std::path::Path {
            &self.0
        }
    }
    impl Drop for TempTestDir {
        fn drop(&mut self) {
            let _ = std::fs::remove_dir_all(&self.0);
        }
    }

    #[test]
    fn test_phase2_and_4_fused_trace_gating_regression() {
        crate::lean_ffi::initialize_lean_runtime();

        let comps = build_small_standalone_components();
        let stop_threshold = Uint::from_u64(1_000_000);
        let target_min = Uint::from_u32(10).pow(35);
        let target_bound = Uint::from_u32(10).pow(43);
        let illegal_valuations: Vec<(Int, Int)> = vec![];
        let suffix_abundance: Vec<u128> = (0..=20)
            .map(|k| crate::lean_ffi::get_static_suffix_bound(k as u32))
            .collect();
        let sigma_cache: crate::math_utils::SigmaCache = HashMap::new();

        let tmp_dir = TempTestDir::new("trace_gating");
        let disabled_trace_path = tmp_dir.path().join("disabled_trace.jsonl");
        let enabled_trace_path = tmp_dir.path().join("enabled_trace.jsonl");

        let tel_disabled = phase2_and_4_fused_with_trace(
            &comps,
            &stop_threshold,
            &target_min,
            &target_bound,
            &illegal_valuations,
            &suffix_abundance,
            &sigma_cache,
            None,
            crate::obstruction::Mod3Partition::DivisibleBy3,
            false,
            disabled_trace_path.to_str().unwrap(),
        );
        assert!(
            !disabled_trace_path.exists(),
            "Trace-disabled DFS run must not create trace.jsonl"
        );

        let tel_enabled = phase2_and_4_fused_with_trace(
            &comps,
            &stop_threshold,
            &target_min,
            &target_bound,
            &illegal_valuations,
            &suffix_abundance,
            &sigma_cache,
            None,
            crate::obstruction::Mod3Partition::DivisibleBy3,
            true,
            enabled_trace_path.to_str().unwrap(),
        );
        assert!(
            enabled_trace_path.exists(),
            "Trace-enabled DFS run must create trace.jsonl"
        );
        let trace_content =
            std::fs::read_to_string(&enabled_trace_path).expect("read enabled trace.jsonl");
        let non_empty_lines: Vec<&str> = trace_content
            .lines()
            .filter(|l| !l.trim().is_empty())
            .collect();
        #[cfg(not(unverified_build))]
        assert!(
            !non_empty_lines.is_empty(),
            "Trace-enabled DFS run must emit pruning trace events"
        );
        for line in &non_empty_lines {
            let parsed: serde_json::Value =
                serde_json::from_str(line).expect("each trace line must be valid JSON");
            assert!(parsed.get("reason").is_some());
        }

        // Exact functional equivalence between trace-disabled and trace-enabled runs
        assert_eq!(tel_disabled.total_branches, tel_enabled.total_branches);
        assert_eq!(tel_disabled.abundance_pruned, tel_enabled.abundance_pruned);
        assert_eq!(tel_disabled.raycast_pruned, tel_enabled.raycast_pruned);
        assert_eq!(tel_disabled.boundary_pruned, tel_enabled.boundary_pruned);
        assert_eq!(
            tel_disabled.math_interruptions,
            tel_enabled.math_interruptions
        );

        // Also directly exercise check_and_evaluate_node with None vs Some(&trace_tx)
        // so pruning event emission and equivalence are verified even under stub fallback.
        let max_idx_3 = comps.iter().rposition(|c| c.p == 3).unwrap_or(0);
        let max_idx_5 = comps.iter().rposition(|c| c.p == 5).unwrap_or(0);
        let lazy_cache = make_lazy_cache(comps.len());
        let backbone = crate::backbone::SearchBackbone::new(&comps, &lazy_cache);
        let active_primes = make_active_primes();

        let make_overflow_prefix = || Prefix {
            n_l: Uint::from_u64(9),
            s_l: Uint::from_u64(43),
            last_idx: 1,
            factors: vec![3],
            sigma_factors: vec![Uint::from_u64(43)],
            sigma_factors_u64: vec![43],
            active_mask: backbone.compatibility_matrix[0].clone().into(),
            sigma_mod24: 19,
        };

        let none_ab = AtomicUsize::new(0);
        let mut curr_none = make_overflow_prefix();
        let explore_none = check_and_evaluate_node(
            &mut curr_none,
            &comps,
            &stop_threshold,
            &target_min,
            &target_bound,
            &illegal_valuations,
            &suffix_abundance,
            &AtomicUsize::new(0),
            &AtomicUsize::new(0),
            &none_ab,
            &AtomicUsize::new(0),
            &AtomicUsize::new(0),
            1000,
            &active_primes,
            &sigma_cache,
            None,
            max_idx_3,
            max_idx_5,
            &backbone,
            None,
            0,
            &AtomicU64::new(0),
            crate::obstruction::Mod3Partition::DivisibleBy3,
        );

        let direct_trace_path = tmp_dir.path().join("direct_trace.jsonl");
        let tw = crate::trace::TraceWriter::new(direct_trace_path.to_str().unwrap());
        let tx = tw.sender.clone();
        let some_ab = AtomicUsize::new(0);
        let mut curr_some = make_overflow_prefix();
        let explore_some = check_and_evaluate_node(
            &mut curr_some,
            &comps,
            &stop_threshold,
            &target_min,
            &target_bound,
            &illegal_valuations,
            &suffix_abundance,
            &AtomicUsize::new(0),
            &AtomicUsize::new(0),
            &some_ab,
            &AtomicUsize::new(0),
            &AtomicUsize::new(0),
            1000,
            &active_primes,
            &sigma_cache,
            None,
            max_idx_3,
            max_idx_5,
            &backbone,
            Some(&tx),
            0,
            &AtomicU64::new(0),
            crate::obstruction::Mod3Partition::DivisibleBy3,
        );
        drop(tx);
        let _ = tw.finish();

        assert_eq!(explore_none, explore_some);
        assert_eq!(none_ab.load(Ordering::Relaxed), 1);
        assert_eq!(some_ab.load(Ordering::Relaxed), 1);
        let direct_content =
            std::fs::read_to_string(&direct_trace_path).expect("read direct_trace.jsonl");
        let direct_lines: Vec<&str> = direct_content
            .lines()
            .filter(|l| !l.trim().is_empty())
            .collect();
        assert_eq!(direct_lines.len(), 1);
        let parsed: serde_json::Value =
            serde_json::from_str(direct_lines[0]).expect("valid JSON trace line");
        assert_eq!(
            parsed.get("reason").and_then(|v| v.as_str()),
            Some("overflow_kill")
        );
    }

    #[test]
    fn test_phase2_and_4_fused_default_unsigned_skips_trace_file() {
        crate::lean_ffi::initialize_lean_runtime();

        let tmp_dir = TempTestDir::new("default_unsigned_trace");
        let trace_file = tmp_dir.path().join("trace.jsonl");
        let expected_trace = should_enable_trace(crate::policy::get_safe_config().enable_trace);

        let comps = build_small_standalone_components();
        let stop_threshold = Uint::from_u64(1_000_000);
        let target_min = Uint::from_u32(10).pow(35);
        let target_bound = Uint::from_u32(10).pow(43);
        let illegal_valuations: Vec<(Int, Int)> = vec![];
        let suffix_abundance: Vec<u128> = (0..=20)
            .map(|k| crate::lean_ffi::get_static_suffix_bound(k as u32))
            .collect();
        let sigma_cache: crate::math_utils::SigmaCache = HashMap::new();

        let _tel = phase2_and_4_fused_with_trace(
            &comps,
            &stop_threshold,
            &target_min,
            &target_bound,
            &illegal_valuations,
            &suffix_abundance,
            &sigma_cache,
            None,
            crate::obstruction::Mod3Partition::DivisibleBy3,
            expected_trace,
            trace_file.to_str().expect("valid utf-8 trace path"),
        );
        assert_eq!(
            trace_file.exists(),
            expected_trace,
            "trace.jsonl existence must match trace activation state"
        );
    }

    #[test]
    fn test_dfs_shutdown_flag_stops_recursion_boundaries() {
        let comps = build_small_standalone_components();
        let mut curr = Prefix {
            n_l: Uint::from_u64(1),
            s_l: Uint::from_u64(1),
            last_idx: 0,
            factors: vec![],
            sigma_factors_u64: vec![],
            sigma_factors: vec![],
            active_mask: vec![u64::MAX; 4].into(),
            sigma_mod24: 1,
        };
        let count = AtomicUsize::new(0);
        let pruned_count = AtomicUsize::new(0);
        let abundance_pruned = AtomicUsize::new(0);
        let boundary_pruned = AtomicUsize::new(0);
        let completed_weight_scaled = AtomicUsize::new(0);
        let math_interruptions = AtomicUsize::new(0);
        let active_primes = make_active_primes();
        let sigma_cache: crate::math_utils::SigmaCache = HashMap::new();
        let stop_threshold = Uint::from_u64(1_000_000);
        let target_min = Uint::from_u64(1);
        let target_bound = Uint::from_u32(10).pow(43);
        let lazy_cache = make_lazy_cache(comps.len());
        let backbone = crate::backbone::SearchBackbone::new(&comps, &lazy_cache);
        let suffix_abundance: Vec<u128> = vec![3u128 << 64; 129];
        let illegal_valuations: Vec<(Int, Int)> = vec![];
        let shutdown_flag = std::sync::atomic::AtomicBool::new(false);

        let mut ctx = DfsContext {
            start_bound: None,
            end_bound: None,
            curr: &mut curr,
            components: &comps,
            stop_threshold: &stop_threshold,
            target_min: &target_min,
            target_bound: &target_bound,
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
            saved_states: vec![],
            dyn_min_factors: 7,
            should_explore_memo: false,
            trace_tx: None,
            work_unit_id: 0,
            step_counter: std::sync::atomic::AtomicU64::new(0),
            shutdown_flag: Some(&shutdown_flag),
            partition: crate::obstruction::Mod3Partition::DivisibleBy3,
        };

        let ptr = &mut ctx as *mut DfsContext as u64;
        assert_eq!(__rust_dfs_get_components_len(ptr), comps.len() as u32);

        shutdown_flag.store(true, Ordering::SeqCst);
        assert_eq!(__rust_dfs_get_components_len(ptr), 0);
        assert!(!__rust_dfs_try_push(ptr, 0));
        assert!(!__rust_dfs_check_evaluate(ptr, 7));
    }

    #[test]
    fn bench_check_and_evaluate_node_throughput() {
        crate::lean_ffi::initialize_lean_runtime();

        // Build a fixed 240-component table with 80 unique odd primes (> 64 unique primes),
        // 3 exponents (2, 4, 6) per prime. Because two_e=2 precedes two_e=4 for each prime,
        // abundance_fp is not globally descending, avoiding cfg(test) differential-check overhead
        // so the release measurement reflects production hot-path throughput.
        let mut primes = Vec::with_capacity(80);
        let mut cand = 3u64;
        while primes.len() < 80 {
            if primal::is_prime(cand) {
                primes.push(cand);
            }
            cand += 2;
        }
        let mut comps = Vec::with_capacity(primes.len() * 3);
        for &p in &primes {
            for two_e in [2u32, 4u32, 6u32] {
                comps.push(make_test_prime_power(p, two_e));
            }
        }
        assert_eq!(comps.len(), 240);

        let lazy_cache = make_lazy_cache(comps.len());
        let backbone = crate::backbone::SearchBackbone::new(&comps, &lazy_cache);
        let stop_threshold = Uint::from_u128(u128::MAX);
        let target_min = Uint::from_u32(10).pow(35);
        let target_bound = Uint::from_u32(10).pow(43);
        let illegal_valuations: Vec<(Int, Int)> = vec![];
        let suffix_abundance: Vec<u128> = vec![3u128 << 64; 129];
        let sigma_cache: crate::math_utils::SigmaCache = HashMap::new();
        let active_primes = make_active_primes();
        let max_idx_3 = comps.iter().rposition(|c| c.p == 3).unwrap_or(0);
        let max_idx_5 = comps.iter().rposition(|c| c.p == 5).unwrap_or(0);

        let full_mask = {
            let mut m = vec![0u64; comps.len().div_ceil(64)];
            for i in 0..comps.len() {
                m[i / 64] |= 1u64 << (i % 64);
            }
            m
        };

        // Prefix with 3^2 * 5^2 = 225, sigma = 13 * 31 = 403 (survives overflow kill and hits
        // dynamic suffix collection + Euler ceiling + MinFactors check on every call).
        let base_prefix = Prefix {
            n_l: Uint::from_u64(225),
            s_l: Uint::from_u64(403),
            last_idx: 6,
            factors: vec![3, 5],
            sigma_factors: vec![Uint::from_u64(13), Uint::from_u64(31)],
            sigma_factors_u64: vec![13, 31],
            active_mask: full_mask.into(),
            sigma_mod24: 403 % 24,
        };

        let iterations: usize = if cfg!(debug_assertions) { 200 } else { 20_000 };
        let count = AtomicUsize::new(0);
        let pruned_count = AtomicUsize::new(0);
        let abundance_pruned = AtomicUsize::new(0);
        let completed_weight_scaled = AtomicUsize::new(0);
        let math_interruptions = AtomicUsize::new(0);
        let step_counter = AtomicU64::new(0);

        let mut curr = base_prefix.clone();
        // Warm up once
        let _ = check_and_evaluate_node(
            &mut curr,
            &comps,
            &stop_threshold,
            &target_min,
            &target_bound,
            &illegal_valuations,
            &suffix_abundance,
            &count,
            &pruned_count,
            &abundance_pruned,
            &completed_weight_scaled,
            &math_interruptions,
            1000,
            &active_primes,
            &sigma_cache,
            None,
            max_idx_3,
            max_idx_5,
            &backbone,
            None,
            0,
            &step_counter,
            crate::obstruction::Mod3Partition::DivisibleBy3,
        );

        let start = std::time::Instant::now();
        let mut explored = 0usize;
        for _ in 0..iterations {
            if check_and_evaluate_node(
                &mut curr,
                &comps,
                &stop_threshold,
                &target_min,
                &target_bound,
                &illegal_valuations,
                &suffix_abundance,
                &count,
                &pruned_count,
                &abundance_pruned,
                &completed_weight_scaled,
                &math_interruptions,
                1000,
                &active_primes,
                &sigma_cache,
                None,
                max_idx_3,
                max_idx_5,
                &backbone,
                None,
                0,
                &step_counter,
                crate::obstruction::Mod3Partition::DivisibleBy3,
            ) {
                explored += 1;
            }
        }
        let elapsed = start.elapsed();
        let nodes_per_sec = (iterations as f64) / elapsed.as_secs_f64().max(1e-9);
        println!(
            "BENCH|check_and_evaluate_node|components={}|unique_primes={}|iterations={}|explored={}|elapsed_ms={:.3}|nodes_per_sec={:.1}",
            comps.len(),
            primes.len(),
            iterations,
            explored,
            elapsed.as_secs_f64() * 1000.0,
            nodes_per_sec,
        );
        assert_eq!(explored, iterations);
    }

    #[test]
    fn test_suffix_scratch_matches_collector_across_edge_cases() {
        // Build 80 unique odd primes (> 32 SmallVec spill threshold) with multiple exponents,
        // intentionally interleaved/unsorted by abundance_fp.
        let mut primes = Vec::with_capacity(80);
        let mut cand = 3u64;
        while primes.len() < 80 {
            if primal::is_prime(cand) {
                primes.push(cand);
            }
            cand += 2;
        }
        let mut comps = Vec::with_capacity(primes.len() * 3);
        for &p in primes.iter().rev() {
            comps.push(make_test_prime_power(p, 2));
        }
        for &p in &primes {
            comps.push(make_test_prime_power(p, 6));
        }
        for &p in primes.iter().step_by(2) {
            comps.push(make_test_prime_power(p, 4));
        }

        let lazy_cache = make_lazy_cache(comps.len());
        let backbone = crate::backbone::SearchBackbone::new(&comps, &lazy_cache);
        assert_eq!(backbone.num_unique_primes, 80);

        // Padded mask with trailing 1-bits beyond comps.len() to verify bounds guard.
        let mask = vec![u64::MAX; comps.len().div_ceil(64) + 1];

        let reference_eval = |start_idx: usize, max_allowed: usize| -> (u128, bool) {
            if max_allowed == 0 {
                return (1u128 << 64, false);
            }
            let mut collector = SuffixPrimeCollector::new();
            collector.collect_from_mask(&mask, start_idx, &comps);
            let best_abundances = collector.get_abundances_sorted_descending();
            let num_available = best_abundances.len();
            let top_k = max_allowed.min(num_available);
            compute_best_15_from_top_abundances(
                &best_abundances[..top_k],
                num_available,
                max_allowed,
                backbone.tail_multiplier_fp,
            )
        };

        // 1. max_allowed == 0 short-circuit
        let res_zero = compute_dynamic_best_achievable_fp(&mask, 0, &comps, &backbone, 0);
        assert_eq!(res_zero, (1u128 << 64, false));
        assert_eq!(res_zero, reference_eval(0, 0));

        // 2. > 32 unique primes with max_allowed < num_available (triggers select_nth_unstable_by)
        for &(start_idx, max_allowed) in &[(0, 15), (0, 32), (0, 64), (40, 10), (120, 25)] {
            let got = compute_dynamic_best_achievable_fp(
                &mask,
                start_idx,
                &comps,
                &backbone,
                max_allowed,
            );
            let expected = reference_eval(start_idx, max_allowed);
            assert_eq!(
                got, expected,
                "mismatch for start_idx={}, max_allowed={}",
                start_idx, max_allowed
            );
            assert!(
                !got.1,
                "expected tail_padded == false for start_idx={}, max_allowed={}",
                start_idx, max_allowed
            );
        }

        // 3. tail_padded == true (max_allowed > available unique primes)
        let res_padded = compute_dynamic_best_achievable_fp(&mask, 0, &comps, &backbone, 95);
        assert_eq!(res_padded, reference_eval(0, 95));
        assert!(
            res_padded.1,
            "expected tail_padded == true when max_allowed > 80"
        );

        // 4. Generation wraparound from u32::MAX -> 0 -> 1 must not collide with stale entries
        let mut scratch = SuffixScratch::new();
        scratch.generation = u32::MAX - 1;
        let before_wrap = scratch.compute_best_achievable_fp(&mask, 0, &comps, &backbone, 12);
        assert_eq!(scratch.generation, u32::MAX);
        // Next call wraps u32::MAX -> 0 -> resets seen_gen and sets generation = 1
        let after_wrap = scratch.compute_best_achievable_fp(&mask, 100, &comps, &backbone, 12);
        assert_eq!(scratch.generation, 1);
        assert_eq!(before_wrap, reference_eval(0, 12));
        assert_eq!(after_wrap, reference_eval(100, 12));

        // 5. Fallback path when backbone.component_prime_id.len() != components.len()
        let small_comps = &comps[..50];
        let fallback_res = compute_dynamic_best_achievable_fp(&mask, 0, small_comps, &backbone, 10);
        let mut fallback_col = SuffixPrimeCollector::new();
        fallback_col.collect_from_mask(&mask, 0, small_comps);
        let fb_ab = fallback_col.get_abundances_sorted_descending();
        let fb_expected = compute_best_15_from_top_abundances(
            &fb_ab[..10.min(fb_ab.len())],
            fb_ab.len(),
            10,
            backbone.tail_multiplier_fp,
        );
        assert_eq!(fallback_res, fb_expected);
    }

    #[test]
    fn test_check_and_evaluate_node_trace_equivalence_euler_and_dynamic_starvation() {
        crate::lean_ffi::initialize_lean_runtime();

        // Build a sorted descending table of odd prime squares for primes 3..=47.
        let mut comps = Vec::new();
        let mut cand = 3u64;
        while cand <= 47 {
            if primal::is_prime(cand) {
                comps.push(make_test_prime_power(cand, 2));
            }
            cand += 2;
        }
        comps.sort_by_key(|c| std::cmp::Reverse(c.abundance_fp));

        let lazy_cache = make_lazy_cache(comps.len());
        let backbone = crate::backbone::SearchBackbone::new(&comps, &lazy_cache);
        let stop_threshold = Uint::from_u128(u128::MAX);
        let target_min = Uint::from_u32(10).pow(35);
        // Tight target_bound so max_allowed_universe is small (1 or 2) for n_l = 1000,
        // ensuring DynamicStarvation triggers when active_mask is empty (tail_padded = true).
        let target_bound = Uint::from_u64(10_000_000);
        let illegal_valuations: Vec<(Int, Int)> = vec![];
        // Huge static suffix bound so UnconditionalStarvation does not fire before EulerCeiling / DynamicStarvation.
        let suffix_abundance: Vec<u128> = vec![4u128 << 64; 129];
        let sigma_cache: crate::math_utils::SigmaCache = HashMap::new();
        let active_primes = make_active_primes();
        let max_idx_3 = comps.iter().rposition(|c| c.p == 3).unwrap_or(0);
        let max_idx_5 = comps.iter().rposition(|c| c.p == 5).unwrap_or(0);

        // Prefix with factors [3, 5, 7, 11]:
        // - Euler product = (3/2)*(5/4)*(7/6)*(11/10) = 2.40625 >= euler_ceiling,
        //   so EulerCeiling diagnostic fires when trace_tx is Some.
        // - s_l / n_l = 1500 / 1000 = 1.5 < 2.0, so OverflowKill does NOT fire.
        // - active_mask is empty, so DynamicStarvation fires with tail_padded = true.
        let make_prefix_case = || Prefix {
            n_l: Uint::from_u64(1000),
            s_l: Uint::from_u64(1500),
            last_idx: 4,
            factors: vec![3, 5, 7, 11],
            sigma_factors: vec![],
            sigma_factors_u64: vec![],
            active_mask: vec![0u64; comps.len().div_ceil(64)].into(),
            sigma_mod24: 19,
        };

        let none_count = AtomicUsize::new(0);
        let none_pruned = AtomicUsize::new(0);
        let none_ab = AtomicUsize::new(0);
        let none_steps = AtomicU64::new(0);
        let mut curr_none = make_prefix_case();
        let explore_none = check_and_evaluate_node(
            &mut curr_none,
            &comps,
            &stop_threshold,
            &target_min,
            &target_bound,
            &illegal_valuations,
            &suffix_abundance,
            &none_count,
            &none_pruned,
            &none_ab,
            &AtomicUsize::new(0),
            &AtomicUsize::new(0),
            1000,
            &active_primes,
            &sigma_cache,
            None,
            max_idx_3,
            max_idx_5,
            &backbone,
            None,
            0,
            &none_steps,
            crate::obstruction::Mod3Partition::DivisibleBy3,
        );

        let tmp_dir = TempTestDir::new("trace_equiv_euler_dyn");
        let trace_path = tmp_dir.path().join("trace.jsonl");
        let tw = crate::trace::TraceWriter::new(trace_path.to_str().unwrap());
        let tx = tw.sender.clone();

        let some_count = AtomicUsize::new(0);
        let some_pruned = AtomicUsize::new(0);
        let some_ab = AtomicUsize::new(0);
        let some_steps = AtomicU64::new(0);
        let mut curr_some = make_prefix_case();
        let explore_some = check_and_evaluate_node(
            &mut curr_some,
            &comps,
            &stop_threshold,
            &target_min,
            &target_bound,
            &illegal_valuations,
            &suffix_abundance,
            &some_count,
            &some_pruned,
            &some_ab,
            &AtomicUsize::new(0),
            &AtomicUsize::new(0),
            1000,
            &active_primes,
            &sigma_cache,
            None,
            max_idx_3,
            max_idx_5,
            &backbone,
            Some(&tx),
            0,
            &some_steps,
            crate::obstruction::Mod3Partition::DivisibleBy3,
        );
        drop(tx);
        let _ = tw.finish();

        // Identical pruning decision and telemetry counters
        assert!(!explore_none);
        assert_eq!(explore_none, explore_some);
        assert_eq!(
            none_count.load(Ordering::Relaxed),
            some_count.load(Ordering::Relaxed)
        );
        assert_eq!(
            none_pruned.load(Ordering::Relaxed),
            some_pruned.load(Ordering::Relaxed)
        );
        assert_eq!(none_ab.load(Ordering::Relaxed), 1);
        assert_eq!(some_ab.load(Ordering::Relaxed), 1);
        assert_eq!(none_steps.load(Ordering::Relaxed), 0);
        assert_eq!(some_steps.load(Ordering::Relaxed), 2);

        // Verify JSONL trace contains EulerCeiling followed by DynamicStarvation with tail_padded=true
        let content = std::fs::read_to_string(&trace_path).expect("read trace.jsonl");
        let lines: Vec<serde_json::Value> = content
            .lines()
            .filter(|l| !l.trim().is_empty())
            .map(|l| serde_json::from_str(l).expect("valid JSON trace line"))
            .collect();
        assert_eq!(lines.len(), 2);
        assert_eq!(
            lines[0].get("reason").and_then(|v| v.as_str()),
            Some("euler_ceiling")
        );
        assert_eq!(
            lines[1].get("reason").and_then(|v| v.as_str()),
            Some("dynamic_starvation")
        );
        assert_eq!(
            lines[1].get("tail_padded").and_then(|v| v.as_bool()),
            Some(true)
        );
    }
}
