use crate::types::{PrimePower, Uint, UintExt};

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
pub(super) struct SuffixScratch {
    pub(super) generation: u32,
    seen_gen: Vec<u32>,
    best_two_e: Vec<u32>,
    best_abundance_fp: Vec<u128>,
    touched_ids: Vec<u32>,
    abundances: Vec<u128>,
}

impl SuffixScratch {
    pub(super) fn new() -> Self {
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

    pub(super) fn compute_best_achievable_fp(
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
pub(super) fn verify_differential_legacy_abundances(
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
pub(super) fn compute_best_15_from_top_abundances(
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

    (best_15.try_as_u128().unwrap_or(u128::MAX), tail_padded)
}

/// Odd primes strictly below `PRIME_SPLIT_THRESHOLD` (61), matching offsets `0..16`
/// in `STATIC_SUFFIX_BOUNDS_OFFSET`.
pub(crate) const OFFSET_TABLE_PRIMES: [u64;
    crate::manifest_constants::STATIC_SUFFIX_BOUNDS_OFFSET_COUNT] =
    [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59];

/// Returns the largest `offset < STATIC_SUFFIX_BOUNDS_OFFSET_COUNT` such that
/// `oddPrime(offset) <= min_suffix_p`, or `None` when `min_suffix_p >= PRIME_SPLIT_THRESHOLD`.
#[inline]
pub(super) fn offset_index_for_min_prime(min_suffix_p: u64) -> Option<usize> {
    if min_suffix_p >= crate::manifest_constants::PRIME_SPLIT_THRESHOLD {
        return None;
    }
    let idx = OFFSET_TABLE_PRIMES
        .partition_point(|&p| p <= min_suffix_p)
        .saturating_sub(1);
    Some(idx)
}

/// Cached offset-indexed static suffix bounds populated via Lean FFI.
pub(super) fn get_static_suffix_bounds_offset_table(
) -> &'static [[u128; crate::manifest_constants::STATIC_SUFFIX_BOUNDS_OFFSET_LEN];
                crate::manifest_constants::STATIC_SUFFIX_BOUNDS_OFFSET_COUNT] {
    static TABLE: std::sync::OnceLock<
        [[u128; crate::manifest_constants::STATIC_SUFFIX_BOUNDS_OFFSET_LEN];
            crate::manifest_constants::STATIC_SUFFIX_BOUNDS_OFFSET_COUNT],
    > = std::sync::OnceLock::new();
    TABLE.get_or_init(|| {
        let mut table = [[0u128; crate::manifest_constants::STATIC_SUFFIX_BOUNDS_OFFSET_LEN];
            crate::manifest_constants::STATIC_SUFFIX_BOUNDS_OFFSET_COUNT];
        for (offset, row) in table.iter_mut().enumerate() {
            for (k, slot) in row.iter_mut().enumerate() {
                *slot = crate::lean_ffi::get_static_suffix_bound_from(offset as u32, k as u32);
            }
        }
        table
    })
}

/// Computes `UALBF.Fixed64.omittedTailMultiplierFP(max_p)`:
/// `2^64 + ceil(2^64 / max(max_p, 2))`, a conservative Q64.64 upper bound on `1 + 1 / max(max_p, 2)`.
#[inline]
pub(super) fn compute_omitted_tail_multiplier_fp(max_p: u64) -> Uint {
    let p_sieve = Uint::from_u64(max_p.max(2));
    let one_fp = Uint::one() << 64;
    let tail_frac = (one_fp + p_sieve - Uint::one()) / p_sieve;
    one_fp + tail_frac
}

pub(super) fn compute_dynamic_best_achievable_fp(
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
static EULER_CEILING: OnceLock<(Uint, Uint)> = OnceLock::new();
static EULER_CEILING_DIV_5_COPRIME_3: OnceLock<(Uint, Uint)> = OnceLock::new();
static EULER_CEILING_DIV_3: OnceLock<(Uint, Uint)> = OnceLock::new();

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

    let euler_ceiling = crate::lean_ffi::get_euler_ceiling();
    if euler_ceiling.0.is_zero() || euler_ceiling.1.is_zero() {
        panic!("Failed to resolve Euler ceiling from proof bridge");
    }
    EULER_CEILING.set(euler_ceiling).unwrap();

    let euler_ceiling_div5 = crate::lean_ffi::get_euler_ceiling_div_5_coprime_3();
    if euler_ceiling_div5.0.is_zero() || euler_ceiling_div5.1.is_zero() {
        panic!("Failed to resolve Euler ceiling (div 5 coprime 3) from proof bridge");
    }
    EULER_CEILING_DIV_5_COPRIME_3
        .set(euler_ceiling_div5)
        .unwrap();

    let euler_ceiling_div3 = crate::lean_ffi::get_euler_ceiling_div_3();
    if euler_ceiling_div3.0.is_zero() || euler_ceiling_div3.1.is_zero() {
        panic!("Failed to resolve Euler ceiling (div 3) from proof bridge");
    }
    EULER_CEILING_DIV_3.set(euler_ceiling_div3).unwrap();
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

pub fn is_axiomatic_proof_mode() -> bool {
    #[cfg(test)]
    {
        std::env::var("UALBF_PROOF_MODE")
            .map(|v| v.eq_ignore_ascii_case("axiomatic"))
            .unwrap_or(false)
    }
    #[cfg(not(test))]
    {
        static IS_AXIOMATIC_PROOF_MODE: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
        *IS_AXIOMATIC_PROOF_MODE.get_or_init(|| crate::policy::get_proof_mode() == "axiomatic")
    }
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

#[inline]
pub fn get_euler_ceiling() -> (Uint, Uint) {
    *EULER_CEILING.get_or_init(|| {
        crate::lean_ffi::initialize_lean_runtime();
        let v = crate::lean_ffi::get_euler_ceiling();
        if v.0.is_zero() || v.1.is_zero() {
            panic!("Failed to resolve Euler ceiling from proof bridge");
        }
        v
    })
}

#[inline]
pub fn get_euler_ceiling_div_5_coprime_3() -> (Uint, Uint) {
    *EULER_CEILING_DIV_5_COPRIME_3.get_or_init(|| {
        crate::lean_ffi::initialize_lean_runtime();
        let v = crate::lean_ffi::get_euler_ceiling_div_5_coprime_3();
        if v.0.is_zero() || v.1.is_zero() {
            panic!("Failed to resolve Euler ceiling (div 5 coprime 3) from proof bridge");
        }
        v
    })
}

#[inline]
pub fn get_euler_ceiling_div_3() -> (Uint, Uint) {
    *EULER_CEILING_DIV_3.get_or_init(|| {
        crate::lean_ffi::initialize_lean_runtime();
        let v = crate::lean_ffi::get_euler_ceiling_div_3();
        if v.0.is_zero() || v.1.is_zero() {
            panic!("Failed to resolve Euler ceiling (div 3) from proof bridge");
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

/// Selects the applicable minimum-prime-factor lower bound and Lean 4 verification status
/// for a prefix given whether factors `3` and `5` are starved and the maximum achievable
/// factor count `hypothetical_len`.
///
/// Returns `Some((baseline_min, verification_status))` when `hypothetical_len < baseline_min`,
/// or `None` when the node survives the minimum-factor check.
#[inline]
pub(crate) fn select_min_factor_bound_and_status(
    factor_3_starved: bool,
    factor_5_starved: bool,
    hypothetical_len: usize,
) -> Option<(usize, &'static str)> {
    let prasad_sunitha_bound = get_prasad_sunitha_bound();
    let baseline_proof_bound = get_min_prime_factors_proof_bound();
    let baseline_min_val = get_min_prime_factors();
    let div_5_coprime_3_bound = get_div_5_coprime_3_bound();

    let (baseline_min, is_coprime_15, is_coprime_3) = if factor_3_starved && factor_5_starved {
        (prasad_sunitha_bound, true, true)
    } else if factor_3_starved {
        (div_5_coprime_3_bound, false, true)
    } else {
        (baseline_min_val, false, false)
    };

    if hypothetical_len < baseline_min {
        let verification_status = if is_coprime_15 {
            "lean: UALBF.Engine.prasad_sunitha_component_bound_qpn"
        } else if is_coprime_3 {
            "lean: UALBF.Engine.coprime_3_component_bound_qpn"
        } else {
            assert!(
                baseline_min <= baseline_proof_bound,
                "baseline_min ({}) exceeds Lean-verified baseline_proof_bound ({})",
                baseline_min,
                baseline_proof_bound
            );
            "lean: UALBF.Engine.baseline_component_bound_qpn"
        };
        Some((baseline_min, verification_status))
    } else {
        None
    }
}

pub(super) const TELEMETRY_UNINITIALIZED: u64 = crate::events::TELEMETRY_UNINITIALIZED;
pub(super) static LAST_TELEMETRY: std::sync::atomic::AtomicU64 =
    std::sync::atomic::AtomicU64::new(TELEMETRY_UNINITIALIZED);
static CONJECTURAL_LIMIT: std::sync::OnceLock<Uint> = std::sync::OnceLock::new();

pub fn get_conjectural_limit() -> Uint {
    *CONJECTURAL_LIMIT.get_or_init(|| {
        Uint::from_u64(10).pow(crate::lean_ffi::get_conjectural_max_log10_ceiling())
    })
}
