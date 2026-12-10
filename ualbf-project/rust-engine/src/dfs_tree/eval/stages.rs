use crate::raycast::{phase4_exact_ray_casting, RaycastOutcome};
use crate::schema_generated::Prefix;
use crate::types::{Uint, UintExt};
use std::sync::atomic::Ordering;

use super::super::bounds::{
    compute_dynamic_best_achievable_fp, get_euler_ceiling, get_euler_ceiling_div_3,
    get_euler_ceiling_div_5_coprime_3, get_target_abundance_den, get_target_abundance_num,
    is_axiomatic_proof_mode, select_min_factor_bound_and_status, LAST_TELEMETRY,
};
use super::{
    can_reach_sigma_div_by_3, read_active_primes, should_emit_leaf_telemetry_with, EvalContext,
};

#[inline]
fn check_and_report_direct_qpn(
    curr: &Prefix,
    reporter: Option<&crossbeam_channel::Sender<crate::events::SearchEvent>>,
    min_n_l: &Uint,
) -> bool {
    if curr.n_l < *min_n_l {
        return false;
    }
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
            crate::events::send_event(
                r,
                crate::events::SearchEvent::Candidate {
                    len: curr.factors.len(),
                    factors_str: curr.n_l.to_string(),
                    rem_str: String::new(),
                },
            );
        }
        return true;
    }
    false
}

impl<'a> EvalContext<'a> {
    #[inline]
    pub(super) fn emit_trace(
        &self,
        curr: &Prefix,
        reason: crate::trace::PruneReason,
        verification_status: &'static str,
    ) {
        if let Some(tx) = self.trace_tx {
            let mut f_vec = smallvec::SmallVec::new();
            f_vec.extend_from_slice(&curr.factors);
            let step_index = self.step_counter.fetch_add(1, Ordering::Relaxed);
            tx.emit_trace_event(crate::trace::TraceEvent {
                work_unit_id: self.work_unit_id,
                step_index,
                partition: Some(self.partition),
                factors: f_vec,
                n_l: curr.n_l,
                s_l: curr.s_l,
                reason,
                verification_status,
            });
        }
    }

    #[inline]
    fn stage_target_bound_and_direct_qpn(&self, curr: &Prefix) -> bool {
        if curr.n_l > *self.target_bound {
            self.emit_trace(
                curr,
                crate::trace::PruneReason::TargetBound,
                "lean: UALBF.Engine.ruleA_safe",
            );
            return false;
        }

        // Direct QPN leaf check: if this prefix itself is in [target_min, target_bound] and
        // satisfies sigma(N) == 2N + 1, report it before any pruning or raycast fallback.
        !check_and_report_direct_qpn(curr, self.reporter, self.target_min)
    }

    #[inline]
    fn prune_abundance(
        &self,
        curr: &Prefix,
        reason: crate::trace::PruneReason,
        status: &'static str,
    ) -> bool {
        self.abundance_pruned.fetch_add(1, Ordering::Relaxed);
        self.emit_trace(curr, reason, status);
        false
    }

    #[inline]
    fn stage_touchard_and_mod3_reachability(&self, curr: &Prefix) -> bool {
        use crate::pruning_dispatch as pd;
        let (mask, last, comps) = (&curr.active_mask, curr.last_idx, self.components);

        // Touchard mod-24 filter reachability check dispatched through proof mode guard
        if pd::dispatch_touchard_reachability_check(curr.sigma_mod24, mask, last, comps) {
            return self.prune_abundance(
                curr,
                crate::trace::PruneReason::Touchard {
                    sigma_mod24: curr.sigma_mod24,
                },
                "lean: UALBF.Engine.TouchardBridge.reachability_soundness",
            );
        }

        let next_omitted_p_val = self.backbone.max_prime_in_sieve.max(3).saturating_add(2);
        let next_omitted_p = Uint::from_u64(next_omitted_p_val);
        let omitted_prime_fits = next_omitted_p
            .checked_mul(next_omitted_p)
            .and_then(|sq| curr.n_l.checked_mul(sq))
            .is_some_and(|prod| prod <= *self.target_bound);

        // CoprimeTo3 (3 ∤ N) reachability check: N = m^2 ≡ 1 (mod 3) => σ(N) = 2N + 1 ≡ 0 (mod 3),
        // so if 3 ∤ σ(n_l), no omitted prime q > max_prime_in_sieve can fit within target_bound,
        // and no remaining active component satisfies 3 | σ(p^(2e)), prune.
        if self.partition == crate::obstruction::Mod3Partition::CoprimeTo3 {
            let s_l_mod3 = (curr.sigma_mod24 % 3) as u8;
            if s_l_mod3 != 0
                && !omitted_prime_fits
                && !can_reach_sigma_div_by_3(mask, last, &self.backbone.sigma_div_by_3_mask)
            {
                return self.prune_abundance(
                    curr,
                    crate::trace::PruneReason::Mod3Reachability { s_l_mod3 },
                    "lean: UALBF.Engine.Mod3Bridge.coprime_3_reachability_soundness",
                );
            }
        }

        // Partition-conditioned mod-72 (3 | N => σ(N) ≡ 19 mod 72) / mod-24 (3 ∤ N => σ(N) ≡ 3 mod 24)
        // reachability check backed by `qpn_mod_9_eq_1` and `reachability_soundness`.
        let div_by_3_committed = curr.factors.contains(&3);
        if pd::dispatch_conditioned_mod72_reachability_check(
            curr.sigma_mod72,
            self.partition,
            div_by_3_committed,
            omitted_prime_fits,
            mask,
            last,
            &self.backbone.sigma_mod72,
            &self.backbone.sigma_mod24,
        ) {
            return self.prune_abundance(
                curr,
                crate::trace::PruneReason::Mod72Reachability {
                    sigma_mod72: curr.sigma_mod72,
                },
                "lean: UALBF.QPN.Obstruction.qpn_mod_9_eq_1",
            );
        }

        // Mod-5 reachability check backed by `qpn_mod_5_eq_1` and `qpn_mod_5_neq`.
        let div_by_5_committed = curr.factors.contains(&5);
        if pd::dispatch_mod5_reachability_check(
            curr.sigma_mod5,
            div_by_5_committed,
            omitted_prime_fits,
            mask,
            last,
            &self.backbone.sigma_mod5,
        ) {
            return self.prune_abundance(
                curr,
                crate::trace::PruneReason::Mod5Reachability {
                    sigma_mod5: curr.sigma_mod5,
                },
                "lean: UALBF.QPN.Obstruction.qpn_mod_5_neq",
            );
        }

        // Full Z/4Z mod-16 conservation check backed by `qpn_mod16_conservation`.
        let next_omitted_any = Uint::from_u64(next_omitted_p_val.max(3));
        let omitted_any_prime_fits = next_omitted_any
            .checked_mul(next_omitted_any)
            .and_then(|sq| curr.n_l.checked_mul(sq))
            .is_some_and(|prod| prod <= *self.target_bound);
        let next_omitted_mod4_eq1_val = match next_omitted_p_val.max(5) % 4 {
            1 => next_omitted_p_val.max(5),
            0 => next_omitted_p_val.max(5).saturating_add(1),
            2 => next_omitted_p_val.max(5).saturating_add(3),
            _ => next_omitted_p_val.max(5).saturating_add(2),
        };
        let next_omitted_mod4_eq1 = Uint::from_u64(next_omitted_mod4_eq1_val);
        let omitted_mod4_eq1_fits = next_omitted_mod4_eq1
            .checked_mul(next_omitted_mod4_eq1)
            .and_then(|sq| curr.n_l.checked_mul(sq))
            .is_some_and(|prod| prod <= *self.target_bound);
        if pd::dispatch_mod16_conservation_check(
            curr.sigma_chi16,
            omitted_any_prime_fits,
            omitted_mod4_eq1_fits,
            mask,
            last,
            &self.backbone.sigma_chi16,
        ) {
            return self.prune_abundance(
                curr,
                crate::trace::PruneReason::Mod16Conservation {
                    sigma_chi16: curr.sigma_chi16,
                },
                "lean: UALBF.QPN.PrasadSunitha.qpn_mod16_conservation",
            );
        }
        true
    }

    #[inline]
    fn stage_static_starvation_and_overflow(
        &self,
        curr: &Prefix,
        max_allowed_universe: usize,
    ) -> Option<u128> {
        // Derive a sound lower bound on every odd prime factor remaining in the suffix
        // from the precomputed suffix minimum prime and the CoprimeTo3 partition rule.
        let mut min_suffix_p = self.backbone.min_suffix_prime(curr.last_idx).max(3);
        if self.partition == crate::obstruction::Mod3Partition::CoprimeTo3 {
            min_suffix_p = min_suffix_p.max(5);
        }

        // Only execute static unconditional starvation when the chosen bound table covers
        // max_allowed_universe (never clamp max_allowed_universe downward).
        // Preserve synthetic test overrides where suffix_abundance[0] != 2^64.
        let use_certified_offset_bounds = self.suffix_abundance.first() == Some(&(1u128 << 64));
        let offset_opt = if use_certified_offset_bounds {
            super::super::bounds::offset_index_for_min_prime(min_suffix_p)
        } else {
            Some(0)
        };
        let (candidate_bound, starvation_status) = match offset_opt {
            Some(0) => (
                self.suffix_abundance.get(max_allowed_universe).copied(),
                "lean: UALBF.QPN.AbundancyBound.abundancy_starvation_unconditional",
            ),
            Some(offset) => (
                super::super::bounds::get_static_suffix_bounds_offset_table()[offset]
                    .get(max_allowed_universe)
                    .copied(),
                "lean: UALBF.QPN.AbundancyBound.abundancy_starvation_offset_fixed64_unconditional",
            ),
            None => {
                // min_suffix_p >= PRIME_SPLIT_THRESHOLD (61): every remaining suffix prime q
                // satisfies q >= min_suffix_p > min_suffix_p - 1, justified by
                // abundancy_starvation_omitted_tail_unconditional and omittedTailBoundFPSat.
                let tail_mult_fp = super::super::bounds::compute_omitted_tail_multiplier_fp(
                    min_suffix_p.saturating_sub(1),
                );
                let bound = super::super::lean_callbacks::compute_pure_tail_best_achievable_fp(
                    max_allowed_universe,
                    tail_mult_fp,
                );
                (
                    Some(bound),
                    "lean: UALBF.QPN.AbundancyBound.abundancy_starvation_omitted_tail_unconditional",
                )
            }
        };

        let static_best_remaining = if let Some(bound) = candidate_bound {
            let target_num = get_target_abundance_num();
            let target_den = get_target_abundance_den();

            let pruned = crate::pruning_dispatch::dispatch_starvation_check(
                curr.s_l, curr.n_l, bound, target_num, target_den,
            );

            if pruned {
                self.abundance_pruned.fetch_add(1, Ordering::Relaxed);
                if self.trace_tx.is_some() {
                    let static_best_u256 = Uint::from_u128(bound);
                    let target_num_u = Uint::from_u64(target_num);
                    let target_den_u = Uint::from_u64(target_den);
                    let lhs = curr.s_l * static_best_u256 * target_den_u;
                    let rhs = (curr.n_l * target_num_u) << 64;
                    self.emit_trace(
                        curr,
                        crate::trace::PruneReason::UnconditionalStarvation {
                            max_allowed: max_allowed_universe,
                            static_best_remaining: bound,
                            lhs,
                            rhs,
                        },
                        starvation_status,
                    );
                }
                return None;
            }
            bound
        } else {
            u128::MAX
        };

        // Exact QPN Prefix Check: if N_L > 0 and sigma(N_L) == 2 * N_L + 1,
        // emit a Candidate event regardless of target_min and skip proper extensions (N_R > 1),
        // which are ruled out by abundancy_overflow_proper_extension_not_qpn.
        if check_and_report_direct_qpn(curr, self.reporter, &Uint::one()) {
            return None;
        }

        // Overflow Kill: Instantly drop if running sigma exceeds 2 * n_l + 1
        // (s_l * target_den > n_l * target_num + target_den)
        if crate::universal_bounds::cpu_check_abundancy_overflow(
            &curr.s_l,
            &curr.n_l,
            get_target_abundance_num(),
            get_target_abundance_den(),
        ) {
            self.abundance_pruned.fetch_add(1, Ordering::Relaxed);
            if self.trace_tx.is_some() {
                let overflow_den_u = Uint::from_u64(get_target_abundance_den());
                let overflow_num_u = Uint::from_u64(get_target_abundance_num());
                self.emit_trace(
                    curr,
                    crate::trace::PruneReason::OverflowKill {
                        s_l_mul: curr.s_l * overflow_den_u,
                        n_l_mul: curr.n_l * overflow_num_u,
                    },
                    "lean: UALBF.QPN.AbundancyBound.abundancy_overflow_kill_sound",
                );
            }
            return None;
        }

        Some(static_best_remaining)
    }

    #[inline]
    fn stage_euler_ceiling_prune(&self, curr: &Prefix) -> bool {
        // Partition-matched Euler Ceiling pruning backed by Lean 4 totient bounds:
        // - 3 | N:              UALBF.QPN.AbundancyBound.qpn_totient_bound_div_3
        // - gcd(N, 15) = 1:     UALBF.QPN.AbundancyBound.qpn_totient_bound
        // - 3 ∤ N ∧ 5 | N:      UALBF.QPN.AbundancyBound.qpn_totient_bound_div_5_coprime_3
        // - 3 ∤ N (5 undecided): UALBF.QPN.AbundancyBound.qpn_totient_bound_coprime_3
        let (euler_num, euler_den, euler_status) =
            if self.partition == crate::obstruction::Mod3Partition::DivisibleBy3 {
                let (n, d) = get_euler_ceiling_div_3();
                (
                    n,
                    d,
                    "lean: UALBF.QPN.AbundancyBound.qpn_totient_bound_div_3",
                )
            } else {
                let has_5 = curr.factors.contains(&5);
                let starved_5 = !has_5 && curr.last_idx > self.max_idx_5;
                if starved_5 {
                    let (n, d) = get_euler_ceiling();
                    (n, d, "lean: UALBF.QPN.AbundancyBound.qpn_totient_bound")
                } else if has_5 {
                    let (n, d) = get_euler_ceiling_div_5_coprime_3();
                    (
                        n,
                        d,
                        "lean: UALBF.QPN.AbundancyBound.qpn_totient_bound_div_5_coprime_3",
                    )
                } else {
                    let (n, d) = get_euler_ceiling_div_5_coprime_3();
                    (
                        n,
                        d,
                        "lean: UALBF.QPN.AbundancyBound.qpn_totient_bound_coprime_3",
                    )
                }
            };
        let num = curr.euler_num;
        let den = curr.euler_den;
        if !curr.euler_overflowed
            && !crate::universal_bounds::cpu_check_euler_ceiling(&num, &den, &euler_num, &euler_den)
        {
            self.abundance_pruned.fetch_add(1, Ordering::Relaxed);
            self.emit_trace(
                curr,
                crate::trace::PruneReason::EulerCeiling {
                    num,
                    den,
                    euler_num,
                    euler_den,
                },
                euler_status,
            );
            return false;
        }

        true
    }

    #[inline]
    fn stage_dynamic_starvation_prune(
        &self,
        curr: &Prefix,
        max_allowed: usize,
        static_best_remaining: u128,
    ) -> bool {
        // Dynamic Starvation Kill based on modular divisibility chains.
        // Gated to `axiomatic` proof mode because the dynamic modular-chain suffix bound is not
        // yet formalized in Lean 4; `pure` mode relies on the formally proven static bound above.
        if !is_axiomatic_proof_mode() {
            return true;
        }

        let (dynamic_best_achievable_fp, tail_padded) = if !curr.factors.is_empty() {
            compute_dynamic_best_achievable_fp(
                &curr.active_mask,
                curr.last_idx,
                self.components,
                self.backbone,
                max_allowed,
            )
        } else {
            (static_best_remaining, false)
        };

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
            self.abundance_pruned.fetch_add(1, Ordering::Relaxed);
            if self.trace_tx.is_some() {
                let dyn_best_u256 = Uint::from_u128(dynamic_best_achievable_fp);
                let target_num_u = Uint::from_u64(target_num);
                let target_den_u = Uint::from_u64(target_den);
                let lhs_dyn = curr.s_l * dyn_best_u256 * target_den_u;
                let rhs_dyn = (curr.n_l * target_num_u) << 64;
                self.emit_trace(
                    curr,
                    crate::trace::PruneReason::DynamicStarvation {
                        dynamic_best_achievable_fp,
                        lhs: lhs_dyn,
                        rhs: rhs_dyn,
                        tail_padded,
                    },
                    "conditional: UALBF.QPN.AbundancyBound.abundancy_starvation (dynamic suffix bound assumed)",
                );
            }
            return false;
        }

        true
    }

    #[inline]
    fn stage_min_factors_prune(&self, curr: &Prefix, max_allowed_universe: usize) -> bool {
        let factor_3_present = curr.factors.contains(&3);
        let factor_5_present = curr.factors.contains(&5);
        let factor_3_starved = self.partition == crate::obstruction::Mod3Partition::CoprimeTo3
            || (!factor_3_present && (curr.last_idx > self.max_idx_3));
        let factor_5_starved = !factor_5_present && (curr.last_idx > self.max_idx_5);
        let can_still_commit_3 = self.partition == crate::obstruction::Mod3Partition::DivisibleBy3
            && !factor_3_present
            && curr.last_idx <= self.max_idx_3;
        let can_still_commit_5 = !factor_5_present && curr.last_idx <= self.max_idx_5;

        let remaining_components = max_allowed_universe;
        let hypothetical_len = curr.factors.len()
            + (usize::from(can_still_commit_3) + usize::from(can_still_commit_5))
                .max(remaining_components);

        if let Some((baseline_min, verification_status)) =
            select_min_factor_bound_and_status(factor_3_starved, factor_5_starved, hypothetical_len)
        {
            self.emit_trace(
                curr,
                crate::trace::PruneReason::MinFactors {
                    dynamic_min_factors: baseline_min,
                    curr_factors: curr.factors.len(),
                    remaining_components,
                },
                verification_status,
            );
            return false;
        }

        true
    }

    #[inline]
    fn stage_raycast_handoff(&self, curr: &Prefix) -> bool {
        let c = self.count.fetch_add(1, Ordering::Relaxed) + 1;
        if should_emit_leaf_telemetry_with(
            c,
            &LAST_TELEMETRY,
            crate::profile::get_profile().engine_telemetry_interval_ms,
            crate::events::telemetry_now_ms,
        ) {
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
                println!(
                    "PROGRESS|CONJECTURAL_DISTANCE|remaining_distance={:.4}|percentage_remaining={:.2}%",
                    remaining, pct_remaining
                );
            }
            if let Some(r) = self.reporter {
                let pr = self.pruned_count.load(Ordering::Relaxed);
                let comp = self.completed_weight_scaled.load(Ordering::Relaxed);
                let ap = self.abundance_pruned.load(Ordering::Relaxed);

                let active = read_active_primes(self.active_primes);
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

                crate::events::send_event(
                    r,
                    crate::events::SearchEvent::StatusUpdate {
                        c,
                        total_weight_scaled: self.total_weight_scaled,
                        comp,
                        pr,
                        active_str,
                        prefixes: c,
                        ap,
                    },
                );
            }
        }

        self.emit_trace(
            curr,
            crate::trace::PruneReason::Raycast,
            "diagnostic: handed off to ray casting (non-pruning)",
        );

        let outcome = phase4_exact_ray_casting(
            curr,
            self.target_min,
            self.target_bound,
            self.illegal_valuations,
            self.pruned_count,
            self.math_interruptions,
            self.sigma_cache,
            self.reporter,
            self.max_idx_3,
            self.max_idx_5,
            self.components.len(),
            None,
        );
        match outcome {
            RaycastOutcome::Handled => false,
            RaycastOutcome::Inconclusive => true,
        }
    }
}

pub fn check_and_evaluate_node(curr: &Prefix, ctx: &EvalContext<'_>) -> bool {
    if !ctx.stage_target_bound_and_direct_qpn(curr) {
        return false;
    }

    if !ctx.stage_touchard_and_mod3_reachability(curr) {
        return false;
    }

    // Calculate the maximum number of new prime factors we can possibly add
    // without exceeding the target_bound over the full universe of odd prime powers.
    let max_allowed_universe =
        ctx.backbone
            .max_allowed_factors(curr.last_idx, curr.n_l, *ctx.target_bound);

    let Some(static_best_remaining) =
        ctx.stage_static_starvation_and_overflow(curr, max_allowed_universe)
    else {
        return false;
    };

    if !ctx.stage_euler_ceiling_prune(curr) {
        return false;
    }

    // The Component Dependency Graph (CDG) "forced cascade" prune was removed (#566).
    // LLL lattice pruning (`crate::lattice::lll_prune_decision`) is excluded from certified search
    // paths because its SVP basis only covers remaining entries in the finite `components` slice
    // and does not bound the infinite tail of omitted prime powers above the prefix table.

    if !ctx.stage_dynamic_starvation_prune(curr, max_allowed_universe, static_best_remaining) {
        return false;
    }

    if !ctx.stage_min_factors_prune(curr, max_allowed_universe) {
        return false;
    }

    if curr.n_l >= *ctx.stop_threshold || curr.last_idx >= ctx.components.len() {
        return ctx.stage_raycast_handoff(curr);
    }

    true
}
