use crate::math_utils::SigmaCache;
use crate::schema_generated::Prefix;
use crate::types::{Int, PrimePower, Uint, UintExt};
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::sync::Arc;

use super::bounds::get_conjectural_limit;
use super::eval::{check_and_evaluate_node, resolve_lazy_factors, LazyFactorError};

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
