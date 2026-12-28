import Quasiperfect.UpperBoundByOmega.Defs
import Quasiperfect.UpperBoundByOmega.UVHelpers
import Quasiperfect.UpperBoundByOmega.UVInduction
import Quasiperfect.UpperBoundByOmega.PrefixBound
import Quasiperfect.UpperBoundByOmega.NielsenAllK
import Quasiperfect.Kernel.Soundness.Context

/-!
# Unconditional Effective Upper Bound on Quasiperfect Numbers by `ω(N)`

This facade module re-exports the modular formalization in `Quasiperfect.UpperBoundByOmega.*`:
- `Defs`: `omegaStepBound`, gap-preserving `omegaUpperBoundAux`, uniform `omegaUpperBound`,
  agreement with `ReflectiveCertCore`, and tightened `m = 1` base case `qpn_prefix_base_case`.
- `UVHelpers` & `UVInduction`: gap-preserving `(U, V, W)` Nielsen–Sylvester induction
  `qpn_uv_upper_bound`.
- `PrefixBound`: gap-preserving prefix bounds `qpn_prefix_upper_bound` and
  `qpn_prefix_upper_bound_le` retaining the exact `2 * A - sigma(A)` denominator and `C = 1`
  scale whenever `m ≤ sigma(A) + 1`.
- `NielsenAllK`: uniform all-`k` Nielsen bound `qpn_nielsen_all_k` proving `N < 2 ^ (4 ^ k)`
  for every `k = ω(N) ≥ 1`.

Zero `sorry`, zero `admit`, zero custom axioms, and zero `native_decide`.
-/

namespace UALBF.QPN.UpperBoundByOmega

open UALBF NumberTheory.Arithmetic UALBF.QPN.BasicProperties UALBF.QPN.CofactorIdentity

/-- **Unconditional Effective Upper Bound by `ω(N)`**:
    every quasiperfect number `N` satisfies `N < omegaUpperBound N.primeFactors.card`
    (uniformly `N < 2 ^ (4 ^ ω(N))` for all `ω(N) ≥ 1`). -/
@[ualbf_core_theorem]
theorem qpn_upper_bound_by_omega {N : ℕ} (h_qpn : IsQuasiperfect N) :
    N < omegaUpperBound N.primeFactors.card := by
  have hN_gt1 : 1 < N := by
    by_contra hle
    have hN1 : N = 1 := by have := h_qpn.1; omega
    have hsig := h_qpn.2; rw [hN1] at hsig; revert hsig; unfold sigma; decide
  have hk1 : 1 ≤ N.primeFactors.card := by
    obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : N ≠ 1)
    exact Finset.card_pos.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, h_qpn.1.ne'⟩⟩
  rw [omegaUpperBound_eq hk1]
  exact qpn_nielsen_all_k h_qpn hk1

/-- **Monotone `ω(N)` Ceiling**: `IsQuasiperfect N → ω(N) ≤ k → N < omegaUpperBound k`. -/
@[ualbf_core_theorem]
theorem qpn_upper_bound_of_omega_le {N k : ℕ}
    (h_qpn : IsQuasiperfect N) (h_omega : N.primeFactors.card ≤ k) :
    N < omegaUpperBound k :=
  lt_of_lt_of_le (qpn_upper_bound_by_omega h_qpn) (omegaUpperBound_mono h_omega)

/-- **Terminal Real Square-Root Prime-Power Ceiling**: combines
    `qpn_cofactor_pow_lt_sqrt_bound` with `qpn_upper_bound_of_omega_le` to bound
    every exact prime-power divisor `p^(2a) ‖ N` unconditionally by `omegaUpperBound k`. -/
theorem qpn_cofactor_pow_lt_sqrt_omega_bound {N k p a : ℕ}
    (h_qpn : IsQuasiperfect N) (h_omega : N.primeFactors.card ≤ k)
    (hp : p.Prime) (ha : 1 ≤ a) (h_exact : ExactValuation p (2 * a) N) :
    ((p ^ (2 * a) : ℕ) : ℝ) <
      ((p : ℝ) + Real.sqrt ((p : ℝ) ^ 2 + 8 * (omegaUpperBound k : ℝ))) / 2 := by
  have hsqrt := qpn_cofactor_pow_lt_sqrt_bound h_qpn hp ha h_exact
  have hN_lt : (N : ℝ) < (omegaUpperBound k : ℝ) := by
    exact_mod_cast qpn_upper_bound_of_omega_le h_qpn h_omega
  have hrad_le : (p : ℝ) ^ 2 + 8 * (N : ℝ) ≤ (p : ℝ) ^ 2 + 8 * (omegaUpperBound k : ℝ) := by
    linarith
  have hsqrt_le := Real.sqrt_le_sqrt hrad_le
  linarith

/-- **Unconditional Finiteness for Bounded `ω(N)`**: unconditional counterpart to
    `ABCBridge.qpn_abc_powerful_finiteness`. -/
@[ualbf_core_theorem]
theorem qpn_finite_of_omega_le (k : ℕ) :
    Set.Finite {N : ℕ | IsQuasiperfect N ∧ N.primeFactors.card ≤ k} := by
  apply (Set.finite_Iic (omegaUpperBound k)).subset
  intro N ⟨h_qpn, h_omega⟩
  exact Nat.le_of_lt (qpn_upper_bound_of_omega_le h_qpn h_omega)

/-- **Branch-Closing Pruning Theorem**: any branch with `ω(N) ≤ k` and a proven
    lower bound `L ≤ N` closes immediately whenever `omegaUpperBound k ≤ L`. -/
@[ualbf_core_theorem]
theorem qpn_omega_branch_close {N k L : ℕ}
    (h_qpn : IsQuasiperfect N) (h_omega : N.primeFactors.card ≤ k)
    (h_lower : L ≤ N) (h_ceil : omegaUpperBound k ≤ L) :
    False := by
  have := qpn_upper_bound_of_omega_le h_qpn h_omega
  omega

/-- **Kernel `BranchCtx` Branch-Closing Theorem**: wired into
    `UALBF.Certificate.Soundness.CtxHolds`; any certificate branch whose forced
    divisor `ctx.forcedDiv` meets or exceeds `omegaUpperBound k` with `ω(N) ≤ k`
    closes immediately. -/
@[ualbf_core_theorem]
theorem qpn_ctx_omega_branch_close {ctx : UALBF.Certificate.BranchCtx} {N k : ℕ}
    (hctx : UALBF.Certificate.Soundness.CtxHolds ctx N)
    (h_qpn : IsQuasiperfect N) (h_omega : N.primeFactors.card ≤ k)
    (h_ceil : omegaUpperBound k ≤ ctx.forcedDiv) :
    False :=
  qpn_omega_branch_close h_qpn h_omega
    (Nat.le_of_dvd h_qpn.1 (UALBF.Certificate.Soundness.forcedDiv_dvd hctx)) h_ceil

end UALBF.QPN.UpperBoundByOmega
