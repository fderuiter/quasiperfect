use crate::math_utils::SigmaCache;
use crate::schema_generated::Prefix;
use crate::types::{Int, PrimePower, Uint, UintExt};
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::Arc;

use super::bounds::{
    get_conjectural_limit, get_div_5_coprime_3_bound, get_min_prime_factors,
    get_min_prime_factors_proof_bound, get_prasad_sunitha_bound, get_target_abundance_den,
    get_target_abundance_num,
};
use super::eval::{check_and_evaluate_node, resolve_lazy_factors, LazyFactorError};
use crate::raycast::phase4_exact_ray_casting;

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

#[cfg(test)]
thread_local! {
    static TEST_FFI_TRY_PUSH_CALLS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
    static TEST_FFI_PS_INFO_CALLS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

#[cfg(test)]
pub(crate) fn reset_ffi_dfs_callback_counters() {
    TEST_FFI_TRY_PUSH_CALLS.with(|c| c.set(0));
    TEST_FFI_PS_INFO_CALLS.with(|c| c.set(0));
}

#[cfg(test)]
pub(crate) fn get_ffi_dfs_callback_counters() -> (usize, usize) {
    (
        TEST_FFI_TRY_PUSH_CALLS.with(std::cell::Cell::get),
        TEST_FFI_PS_INFO_CALLS.with(std::cell::Cell::get),
    )
}

#[no_mangle]
pub extern "C" fn _rust_dfs_try_push(
    ctx: u64,
    i: u32,
    _w: *mut crate::lean_ffi::lean_object,
) -> *mut crate::lean_ffi::lean_object {
    #[cfg(test)]
    TEST_FFI_TRY_PUSH_CALLS.with(|c| c.set(c.get() + 1));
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
pub extern "C" fn _rust_dfs_evaluate_omitted_tail(
    ctx: u64,
    _w: *mut crate::lean_ffi::lean_object,
) -> *mut crate::lean_ffi::lean_object {
    crate::ffi_boundary::catch_ffi_panic((), || __rust_dfs_evaluate_omitted_tail(ctx));
    unsafe { crate::lean_ffi::rs_lean_io_result_mk_ok(crate::lean_ffi::rs_lean_box_unit()) }
}

#[no_mangle]
pub extern "C" fn _rust_dfs_get_prasad_sunitha_info(
    ctx: u64,
    _w: *mut crate::lean_ffi::lean_object,
) -> *mut crate::lean_ffi::lean_object {
    #[cfg(test)]
    TEST_FFI_PS_INFO_CALLS.with(|c| c.set(c.get() + 1));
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

/// Pure-Rust DFS loop driver mirroring `UALBF/FFI.lean::ualbf_dfs_loop_impl` for
/// `allow-unverified-stub-fallback` builds where the compiled Lean FFI archive is absent.
#[cfg(feature = "allow-unverified-stub-fallback")]
#[cfg_attr(not(unverified_build), allow(dead_code))]
pub(crate) fn run_rust_dfs_loop(ctx: u64) {
    let curr = __rust_dfs_get_curr_last_idx(ctx);
    let mut stack: Vec<u32> = Vec::with_capacity(64);
    stack.push(curr);

    while let Some(mut i) = stack.pop() {
        let mut pushed = false;
        let comp_len = __rust_dfs_get_components_len(ctx);
        while i < comp_len {
            let current_i = i;
            i += 1;
            if __rust_dfs_try_push(ctx, current_i) {
                let info = __rust_dfs_get_prasad_sunitha_info(ctx);
                let c3 = (info & 1) as u8;
                let c5 = ((info >> 1) & 1) as u8;
                let s3 = ((info >> 2) & 1) as u8;
                let s5 = ((info >> 3) & 1) as u8;
                let baseline_min =
                    unsafe { crate::lean_ffi::ualbf_evaluate_baseline_min_ffi(c3, c5, s3, s5) };
                if __rust_dfs_check_evaluate(ctx, baseline_min) {
                    stack.push(i);
                    let new_curr = __rust_dfs_get_curr_last_idx(ctx);
                    stack.push(new_curr);
                    pushed = true;
                    break;
                } else {
                    __rust_dfs_pop(ctx);
                }
            }
        }

        if !pushed && !stack.is_empty() {
            __rust_dfs_evaluate_omitted_tail(ctx);
            __rust_dfs_pop(ctx);
        }
    }
}

#[cfg(all(feature = "allow-unverified-stub-fallback", unverified_build))]
#[no_mangle]
pub extern "C" fn ualbf_dfs_loop(
    ctx: u64,
    _w: *mut crate::lean_ffi::lean_object,
) -> *mut crate::lean_ffi::lean_object {
    crate::ffi_boundary::catch_ffi_panic((), || run_rust_dfs_loop(ctx));
    unsafe { crate::lean_ffi::rs_lean_io_result_mk_ok(crate::lean_ffi::rs_lean_box_unit()) }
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
    pub undo_slab: Vec<u64>,
    pub undo_stride: usize,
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

impl<'a> DfsContext<'a> {
    /// Pops the most recent state snapshot and restores `curr` in-place using the
    /// preallocated depth-indexed undo slab.
    #[inline(always)]
    pub(crate) fn pop_state(&mut self) {
        if let Some(parent) = self.saved_states.pop() {
            let depth = self.saved_states.len();
            let undo_buf = if self.undo_stride == 0 {
                &[][..]
            } else {
                let start = depth * self.undo_stride;
                let end = start + self.undo_stride;
                &self.undo_slab[start..end]
            };
            self.curr.restore_state(&parent, undo_buf);
        }
    }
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

    /// Mutates the active BitSet in-place with a mask on words starting at `start_word`,
    /// recording cleared bits in `diff_out`.
    #[cfg(test)]
    #[inline(always)]
    pub fn intersect_bit_set(&mut self, mask: &[u64], start_word: usize, diff_out: &mut [u64]) {
        self.ctx
            .curr
            .active_mask
            .intersect_with_undo(mask, start_word, diff_out);
    }

    /// Reverts a bit set intersection in-place on words starting at `start_word`
    /// using the recorded cleared bits.
    #[cfg(test)]
    #[inline(always)]
    pub fn undo_intersect_bit_set(&mut self, start_word: usize, diff: &[u64]) {
        self.ctx.curr.active_mask.undo_intersect(start_word, diff);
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

pub(crate) fn try_push_child(dfs_ctx: &mut DfsContext<'_>, i: usize) -> bool {
    if dfs_ctx
        .shutdown_flag
        .is_some_and(|flag| flag.load(Ordering::Relaxed))
    {
        return false;
    }
    if i >= dfs_ctx.components.len() {
        return false;
    }
    if !dfs_ctx.curr.active_mask.is_empty() && !dfs_ctx.curr.active_mask.contains(i) {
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
    let depth = dfs_ctx.saved_states.len();
    let stride = dfs_ctx.undo_stride;
    let snap = if stride == 0 {
        dfs_ctx.curr.capture_state_and_intersect(row, &mut [])
    } else {
        let start = depth * stride;
        let end = start + stride;
        if end > dfs_ctx.undo_slab.len() {
            dfs_ctx.undo_slab.resize(end, 0);
        }
        dfs_ctx
            .curr
            .capture_state_and_intersect(row, &mut dfs_ctx.undo_slab[start..end])
    };
    dfs_ctx.saved_states.push(snap);
    dfs_ctx.curr.n_l = next_n_l;
    dfs_ctx.curr.s_l = next_s_l;
    let comp_sigma_mod24 = dfs_ctx.backbone.sigma_mod24[i] as u32;
    dfs_ctx.curr.sigma_mod24 = (dfs_ctx.curr.sigma_mod24 * comp_sigma_mod24) % 24;
    let comp_sigma_mod72 = (comp.sigma % Uint::from_u64(72)).as_u32() as u8;
    dfs_ctx.curr.sigma_mod72 =
        ((dfs_ctx.curr.sigma_mod72 as u16 * comp_sigma_mod72 as u16) % 72) as u8;
    let comp_sigma_mod5 = (comp.sigma % Uint::from_u64(5)).as_u32() as u8;
    dfs_ctx.curr.sigma_mod5 = (dfs_ctx.curr.sigma_mod5 * comp_sigma_mod5) % 5;
    let comp_is_special = u8::from(comp.p % 4 == 1 && comp.two_e % 4 == 2);
    dfs_ctx.curr.special_factor_parity ^= comp_is_special;
    if !dfs_ctx.curr.euler_overflowed {
        match (
            dfs_ctx.curr.euler_num.checked_mul(Uint::from_u64(comp.p)),
            dfs_ctx
                .curr
                .euler_den
                .checked_mul(Uint::from_u64(comp.p - 1)),
        ) {
            (Some(next_num), Some(next_den)) => {
                dfs_ctx.curr.euler_num = next_num;
                dfs_ctx.curr.euler_den = next_den;
            }
            _ => {
                dfs_ctx.curr.euler_overflowed = true;
            }
        }
    }
    dfs_ctx.curr.last_idx = i + 1;
    dfs_ctx.curr.factors.push(comp.p);
    dfs_ctx
        .curr
        .sigma_factors
        .extend_from_slice(&comp.sigma_factors);
    dfs_ctx.curr.sigma_factors.extend_from_slice(extra_factors);
    // Don't forget to push sigma_factors_u64 for the sequential engine
    for sf in &comp.sigma_factors {
        if *sf <= Uint::from_u128(u64::MAX as u128) {
            dfs_ctx.curr.sigma_factors_u64.push(sf.as_u64());
        }
    }
    for sf in extra_factors {
        if *sf <= Uint::from_u128(u64::MAX as u128) {
            dfs_ctx.curr.sigma_factors_u64.push(sf.as_u64());
        }
    }
    true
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
    try_push_child(dfs_ctx, i as usize)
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
    dfs_ctx.pop_state();
}

/// Computes the conservative Q64 fixed-point upper bound `ceil(tail_multiplier_fp^k_tail)`
/// for `k_tail` omitted odd primes `q > max_prime_in_sieve`.
#[inline]
pub(crate) fn compute_pure_tail_best_achievable_fp(
    k_tail: usize,
    tail_multiplier_fp: Uint,
) -> u128 {
    let offset = (Uint::one() << 64) - Uint::one();
    let mut best_fp: Uint = Uint::one() << 64;
    for _ in 0..k_tail {
        let prod = best_fp.checked_mul(tail_multiplier_fp).unwrap_or(Uint::MAX);
        best_fp = prod.checked_add(offset).unwrap_or(Uint::MAX) >> 64;
    }
    best_fp.try_as_u128().unwrap_or(u128::MAX)
}

/// Evaluates omitted-prime suffixes (`q > backbone.max_prime_in_sieve`) for a small prefix
/// (`curr.n_l < *stop_threshold`) in post-order after all in-table children have been explored.
pub(crate) fn evaluate_omitted_tail(dfs_ctx: &mut DfsContext<'_>) {
    if dfs_ctx
        .shutdown_flag
        .is_some_and(|flag| flag.load(Ordering::Relaxed))
    {
        return;
    }

    let curr = &*dfs_ctx.curr;
    if curr.n_l >= *dfs_ctx.stop_threshold
        || curr.n_l > *dfs_ctx.target_bound
        || (!curr.factors.is_empty() && curr.last_idx >= dfs_ctx.components.len())
    {
        return;
    }

    let k_tail = dfs_ctx.backbone.max_allowed_factors(
        dfs_ctx.backbone.num_components,
        curr.n_l,
        *dfs_ctx.target_bound,
    );
    if k_tail == 0 {
        return;
    }

    let trace_emitter: Option<&dyn crate::trace::TraceEmitter> = dfs_ctx
        .trace_sink
        .map(|s| s as &dyn crate::trace::TraceEmitter)
        .or_else(|| {
            dfs_ctx
                .trace_tx
                .as_ref()
                .map(|tx| tx as &dyn crate::trace::TraceEmitter)
        });

    let tail_best_achievable_fp =
        compute_pure_tail_best_achievable_fp(k_tail, dfs_ctx.backbone.tail_multiplier_fp);
    let target_num = get_target_abundance_num();
    let target_den = get_target_abundance_den();

    if crate::pruning_dispatch::dispatch_starvation_check(
        curr.s_l,
        curr.n_l,
        tail_best_achievable_fp,
        target_num,
        target_den,
    ) {
        dfs_ctx.abundance_pruned.fetch_add(1, Ordering::Relaxed);
        if let Some(tx) = trace_emitter {
            let tail_best_u512 = Uint::from_u128(tail_best_achievable_fp);
            let target_num_u = Uint::from_u64(target_num);
            let target_den_u = Uint::from_u64(target_den);
            let lhs = curr.s_l * tail_best_u512 * target_den_u;
            let rhs = (curr.n_l * target_num_u) << 64;
            let mut f_vec = smallvec::SmallVec::new();
            f_vec.extend_from_slice(&curr.factors);
            let step_index = dfs_ctx.step_counter.fetch_add(1, Ordering::Relaxed);
            tx.emit_trace_event(crate::trace::TraceEvent {
                work_unit_id: dfs_ctx.work_unit_id,
                step_index,
                partition: Some(dfs_ctx.partition),
                factors: f_vec,
                n_l: curr.n_l,
                s_l: curr.s_l,
                reason: crate::trace::PruneReason::OmittedTailStarvation {
                    tail_best_achievable_fp,
                    lhs,
                    rhs,
                    k_tail,
                },
                verification_status: "lean: UALBF.QPN.AbundancyBound.abundancy_starvation_omitted_tail_unconditional",
            });
        }
        return;
    }

    let max_p = dfs_ctx.backbone.max_prime_in_sieve;
    let factor_3_present = curr.factors.contains(&3);
    let factor_5_present = curr.factors.contains(&5);
    let factor_3_starved = dfs_ctx.partition == crate::obstruction::Mod3Partition::CoprimeTo3
        || (!factor_3_present && max_p >= 3);
    let factor_5_starved = !factor_5_present && max_p >= 5;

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

    let hypothetical_len = curr.factors.len() + k_tail;
    if hypothetical_len < baseline_min {
        let verification_status = if is_coprime_15 {
            "lean: UALBF.Engine.prasad_sunitha_component_bound_qpn"
        } else if is_coprime_3 {
            "lean: UALBF.Engine.coprime_3_component_bound_qpn"
        } else {
            assert!(
                baseline_min <= baseline_proof_bound,
                "baseline_min ({}) must not exceed verified baseline_proof_bound ({})",
                baseline_min,
                baseline_proof_bound
            );
            "lean: UALBF.Engine.baseline_component_bound_qpn"
        };
        if let Some(tx) = trace_emitter {
            let mut f_vec = smallvec::SmallVec::new();
            f_vec.extend_from_slice(&curr.factors);
            let step_index = dfs_ctx.step_counter.fetch_add(1, Ordering::Relaxed);
            tx.emit_trace_event(crate::trace::TraceEvent {
                work_unit_id: dfs_ctx.work_unit_id,
                step_index,
                partition: Some(dfs_ctx.partition),
                factors: f_vec,
                n_l: curr.n_l,
                s_l: curr.s_l,
                reason: crate::trace::PruneReason::OmittedTailMinFactors {
                    dynamic_min_factors: baseline_min,
                    curr_factors: curr.factors.len(),
                    remaining_components: k_tail,
                },
                verification_status,
            });
        }
        return;
    }

    dfs_ctx.count.fetch_add(1, Ordering::Relaxed);
    if let Some(tx) = trace_emitter {
        let mut f_vec = smallvec::SmallVec::new();
        f_vec.extend_from_slice(&curr.factors);
        let step_index = dfs_ctx.step_counter.fetch_add(1, Ordering::Relaxed);
        tx.emit_trace_event(crate::trace::TraceEvent {
            work_unit_id: dfs_ctx.work_unit_id,
            step_index,
            partition: Some(dfs_ctx.partition),
            factors: f_vec,
            n_l: curr.n_l,
            s_l: curr.s_l,
            reason: crate::trace::PruneReason::OmittedTailRaycast {
                min_suffix_prime: max_p,
            },
            verification_status: "diagnostic: handed off to omitted-tail ray casting (non-pruning)",
        });
    }

    let min_suffix_prime = (max_p > 0).then_some(max_p);
    let _outcome = phase4_exact_ray_casting(
        dfs_ctx.curr,
        dfs_ctx.target_min,
        dfs_ctx.target_bound,
        dfs_ctx.illegal_valuations,
        dfs_ctx.pruned_count,
        dfs_ctx.math_interruptions,
        dfs_ctx.sigma_cache,
        dfs_ctx.reporter,
        dfs_ctx.max_idx_3,
        dfs_ctx.max_idx_5,
        dfs_ctx.components.len(),
        min_suffix_prime,
    );
}

pub fn __rust_dfs_evaluate_omitted_tail(ctx: u64) {
    let Some(ctx_handle) = crate::ffi_boundary::NonNullContext::<DfsContext>::from_u64(ctx) else {
        return;
    };
    let dfs_ctx = unsafe {
        match ctx_handle.as_mut() {
            Some(r) => r,
            None => return,
        }
    };
    evaluate_omitted_tail(dfs_ctx);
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
