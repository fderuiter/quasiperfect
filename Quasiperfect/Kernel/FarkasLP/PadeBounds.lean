import Quasiperfect.Kernel.FarkasLP.Core

/-!
# Tight Rational Bounds for `log 2` and `log(p / (p - 1))`

Provides real-valued soundness proofs for:
1. `QNum.logTwoLower` (`693147180 / 10^9 < Real.log 2`) via Mathlib's `Real.log_two_gt_d9`.
2. `QNum.logEulerUpperPade p`, a Padé-series rational upper bound on `Real.log (p / (p - 1))`
   obtained by setting `u = 1 / (2p - 1)` so `p / (p - 1) = (1 + u) / (1 - u)` and bounding
   `log((1 + u) / (1 - u)) ≤ 2 * (u + u^3 / 3 + u^5 / (5 * (1 - u^2)))`.
-/

namespace UALBF.Certificate.FarkasLP

/-- Exact Padé-series upper bound on `log((1 + u) / (1 - u))` for `0 ≤ u < 1`:
    `log((1 + u) / (1 - u)) ≤ 2 * (u + u^3 / 3 + u^5 / (5 * (1 - u^2)))`.
    Proof: `g(u) = 2 * (u + u^3 / 3 + u^5 / (5 * (1 - u^2))) - log((1 + u) / (1 - u))`
    satisfies `g(0) = 0` and `g'(u) = 4 * u^6 / (5 * (1 - u^2)^2) ≥ 0` on `[0, 1)`. -/
@[ualbf_core_theorem]
theorem log_one_add_div_one_sub_le_pade {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Real.log ((1 + u) / (1 - u)) ≤
      2 * (u + u ^ 3 / 3 + u ^ 5 / (5 * (1 - u ^ 2))) := by
  set g : ℝ → ℝ := fun v =>
    2 * (v + v ^ 3 / 3 + v ^ 5 / (5 * (1 - v ^ 2))) - Real.log ((1 + v) / (1 - v))
  have hg_deriv : ∀ v ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt g (4 * v ^ 6 / (5 * (1 - v ^ 2) ^ 2)) v := by
    intro v hv
    have hv0 : 0 ≤ v := hv.1
    have hv1 : v < 1 := hv.2
    have h1p : 0 < 1 + v := by linarith
    have h1m : 0 < 1 - v := by linarith
    have h1m2 : 0 < 1 - v ^ 2 := by nlinarith
    have hden_ne : 5 * (1 - v ^ 2) ≠ 0 := by linarith
    have hrat : HasDerivAt (fun w : ℝ => w ^ 5 / (5 * (1 - w ^ 2)))
        ((5 * v ^ 4 * (5 * (1 - v ^ 2)) - v ^ 5 * (-10 * v)) / (5 * (1 - v ^ 2)) ^ 2) v := by
      have hnum : HasDerivAt (fun w : ℝ => w ^ 5) (5 * v ^ 4) v := by
        simpa using hasDerivAt_pow 5 v
      have hden : HasDerivAt (fun w : ℝ => 5 * (1 - w ^ 2)) (-10 * v) v := by
        have hsq : HasDerivAt (fun w : ℝ => w ^ 2) (2 * v) v := by
          simpa using hasDerivAt_pow 2 v
        have hsub : HasDerivAt (fun w : ℝ => 1 - w ^ 2) (0 - 2 * v) v :=
          (hasDerivAt_const v (1 : ℝ)).sub hsq
        have hmul := hsub.const_mul (5 : ℝ)
        convert hmul using 1
        ring
      exact hnum.div hden hden_ne
    have hpoly : HasDerivAt (fun w : ℝ => 2 * (w + w ^ 3 / 3 + w ^ 5 / (5 * (1 - w ^ 2))))
        (2 * (1 + v ^ 2 +
          (5 * v ^ 4 * (5 * (1 - v ^ 2)) - v ^ 5 * (-10 * v)) / (5 * (1 - v ^ 2)) ^ 2)) v := by
      have h1 : HasDerivAt (fun w : ℝ => w) 1 v := hasDerivAt_id v
      have h3 : HasDerivAt (fun w : ℝ => w ^ 3 / 3) (v ^ 2) v := by
        have hp := (hasDerivAt_pow 3 v).div_const 3
        convert hp using 1
        ring
      exact ((h1.add h3).add hrat).const_mul 2
    have hlog : HasDerivAt (fun w : ℝ => Real.log ((1 + w) / (1 - w)))
        (2 / (1 - v ^ 2)) v := by
      have hq : HasDerivAt (fun w : ℝ => (1 + w) / (1 - w))
          ((1 * (1 - v) - (1 + v) * (-1)) / (1 - v) ^ 2) v := by
        have ha : HasDerivAt (fun w : ℝ => 1 + w) 1 v := (hasDerivAt_id v).const_add 1
        have hb : HasDerivAt (fun w : ℝ => 1 - w) (-1) v := by
          simpa using (hasDerivAt_const v (1 : ℝ)).sub (hasDerivAt_id v)
        exact ha.div hb (ne_of_gt h1m)
      have hq_pos : 0 < (1 + v) / (1 - v) := div_pos h1p h1m
      have hl := hq.log (ne_of_gt hq_pos)
      convert hl using 1
      field_simp [ne_of_gt h1p, ne_of_gt h1m, ne_of_gt h1m2]
      ring
    have hsub := hpoly.sub hlog
    convert hsub using 1
    field_simp [ne_of_gt h1m2]
    ring
  have hg_mono : MonotoneOn g (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · intro v hv
      exact (hg_deriv v hv).continuousAt.continuousWithinAt
    · intro v hv
      rw [interior_Ico] at hv
      have hv_ico : v ∈ Set.Ico (0 : ℝ) 1 := ⟨le_of_lt hv.1, hv.2⟩
      exact (hg_deriv v hv_ico).differentiableAt.differentiableWithinAt
    · intro v hv
      rw [interior_Ico] at hv
      have hv_ico : v ∈ Set.Ico (0 : ℝ) 1 := ⟨le_of_lt hv.1, hv.2⟩
      rw [(hg_deriv v hv_ico).deriv]
      apply div_nonneg
      · positivity
      · positivity
  have h0_mem : (0 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := ⟨le_refl 0, by norm_num⟩
  have hu_mem : u ∈ Set.Ico (0 : ℝ) 1 := ⟨hu0, hu1⟩
  have hle : g 0 ≤ g u := hg_mono h0_mem hu_mem hu0
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at hle
  simp only [g] at hle
  linarith

/-- For every `p ≥ 2`, `log(p / (p - 1)) ≤ (QNum.logEulerUpperPade p).toReal`. -/
@[ualbf_core_theorem]
theorem log_euler_factor_le_pade {p : ℕ} (hp : 2 ≤ p) :
    Real.log ((p : ℝ) / ((p : ℝ) - 1)) ≤ (QNum.logEulerUpperPade p).toReal := by
  set m : ℕ := 2 * p - 1
  have hm_ge3 : 3 ≤ m := by omega
  have hm_r_ge3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge3
  have hm_eq : (m : ℝ) = 2 * (p : ℝ) - 1 := by
    have h1 : 1 ≤ 2 * p := by omega
    unfold m
    rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  set u : ℝ := 1 / (m : ℝ)
  have hu0 : 0 ≤ u := by
    unfold u
    positivity
  have hu1 : u < 1 := by
    unfold u
    rw [div_lt_one (by linarith)]
    linarith
  have hratio : (p : ℝ) / ((p : ℝ) - 1) = (1 + u) / (1 - u) := by
    have hp1 : (p : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
      linarith
    have hm_ne : (m : ℝ) ≠ 0 := by linarith
    have hm1_ne : (m : ℝ) - 1 ≠ 0 := by linarith
    unfold u
    field_simp [hp1, hm_ne, hm1_ne]
    linarith [hm_eq]
  rw [hratio]
  refine le_trans (log_one_add_div_one_sub_le_pade hu0 hu1) ?_
  unfold QNum.logEulerUpperPade
  have hnot_lt : ¬ (p < 2) := by omega
  rw [if_neg hnot_lt]
  dsimp only
  have hm_pos : 0 < m := by omega
  have hm2_gt1 : 1 < m * m := by nlinarith
  have hm2_sub_pos : 0 < m * m - 1 := by omega
  have hden_pos : 0 < 15 * (m * m * m) * (m * m - 1) :=
    Nat.mul_pos (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.mul_pos hm_pos hm_pos) hm_pos))
      hm2_sub_pos
  rw [QNum.norm_toReal hden_pos]
  have hsub1 : 10 * (m * m) ≤ 15 * (m * m * (m * m)) := by nlinarith
  have hsub2 : 2 ≤ 15 * (m * m * (m * m)) - 10 * (m * m) := by
    have h12 : 10 * (m * m) + 2 ≤ 15 * (m * m * (m * m)) := by nlinarith
    omega
  have hcast_num :
      ((Int.ofNat (2 * (15 * (m * m * (m * m)) - 10 * (m * m) - 2)) : Int) : ℝ) =
        2 * (15 * (m : ℝ) ^ 4 - 10 * (m : ℝ) ^ 2 - 2) := by
    change (((2 * (15 * (m * m * (m * m)) - 10 * (m * m) - 2) : ℕ) : ℝ)) =
      2 * (15 * (m : ℝ) ^ 4 - 10 * (m : ℝ) ^ 2 - 2)
    rw [Nat.cast_mul, Nat.cast_sub hsub2, Nat.cast_sub hsub1]
    push_cast
    ring
  have hcast_den :
      ((15 * (m * m * m) * (m * m - 1) : Nat) : ℝ) =
        15 * (m : ℝ) ^ 3 * ((m : ℝ) ^ 2 - 1) := by
    rw [Nat.cast_mul, Nat.cast_sub (le_of_lt hm2_gt1)]
    push_cast
    ring
  rw [hcast_num, hcast_den]
  have hm_ne : (m : ℝ) ≠ 0 := by linarith
  have hm2_ne : (m : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have h1u2_ne : 1 - u ^ 2 ≠ 0 := by
    have : u ^ 2 < 1 := by nlinarith
    linarith
  apply le_of_eq
  unfold u
  field_simp [hm_ne, hm2_ne, h1u2_ne]
  ring

/-- Tight 9-digit rational lower bound `693147180 / 10^9 < Real.log 2`
    justified directly by Mathlib's `Real.log_two_gt_d9`. -/
@[ualbf_core_theorem]
theorem qnum_log_two_lower_tight : QNum.logTwoLower.toReal < Real.log 2 := by
  unfold QNum.logTwoLower QNum.toReal
  calc ((693147180 : ℤ) : ℝ) / (1000000000 : ℕ)
      < (0.6931471803 : ℝ) := by norm_num
    _ < Real.log 2 := Real.log_two_gt_d9

end UALBF.Certificate.FarkasLP
