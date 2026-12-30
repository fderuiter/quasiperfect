import NumberTheory.Attributes
import NumberTheory.EulerProduct.Basic
import NumberTheory.FarkasLP.Soundness
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pure Logarithmic Euler-Product Bounds & Prime-Indicator Lemmas (Layer 1)

Provides real-analytic logarithmic bounds on Euler factors `p / (p - 1)` and
`abundancy_index N`, together with rational `QNum` upper/lower bounds (cubic and
Padé series, 9-digit `log 2`) and pure prime-indicator cardinality inequalities
for arbitrary integers `N : ℕ`.

Strictly Layer 1: zero domain-specific assumptions.
-/

namespace NumberTheory.EulerProduct

open NumberTheory.FarkasLP
open Finset

/-! ### Part 1: Cubic & Antitone Logarithmic Euler-Factor Bounds -/

/-- Exact cubic upper bound on `log(1 + t)` for `t ≥ 0`:
    `log(1 + t) ≤ t - t^2 / 2 + t^3 / 3`.
    Proof: `f(t) = t - t^2/2 + t^3/3 - log(1 + t)` has `f(0) = 0` and
    `f'(t) = t^3 / (1 + t) ≥ 0` on `[0, ∞)`. -/
@[ualbf_core_theorem]
theorem log_one_add_le_cubic {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1 + t) ≤ t - t ^ 2 / 2 + t ^ 3 / 3 := by
  set f : ℝ → ℝ := fun u => u - u ^ 2 / 2 + u ^ 3 / 3 - Real.log (1 + u)
  have hf_deriv : ∀ u ∈ Set.Ici (0 : ℝ),
      HasDerivAt f (u ^ 3 / (1 + u)) u := by
    intro u hu
    have hu_pos : 0 < 1 + u := by
      have : 0 ≤ u := hu
      linarith
    have hpoly : HasDerivAt (fun v : ℝ => v - v ^ 2 / 2 + v ^ 3 / 3) (1 - u + u ^ 2) u := by
      have h1 : HasDerivAt (fun v : ℝ => v) 1 u := hasDerivAt_id u
      have h2 : HasDerivAt (fun v : ℝ => v ^ 2 / 2) u u := by
        have hp := (hasDerivAt_pow 2 u).div_const 2
        convert hp using 1
        ring
      have h3 : HasDerivAt (fun v : ℝ => v ^ 3 / 3) (u ^ 2) u := by
        have hp := (hasDerivAt_pow 3 u).div_const 3
        convert hp using 1
        ring
      exact (h1.sub h2).add h3
    have hlog : HasDerivAt (fun v : ℝ => Real.log (1 + v)) (1 / (1 + u)) u := by
      have hadd : HasDerivAt (fun v : ℝ => 1 + v) 1 u := (hasDerivAt_id u).const_add 1
      have hl := hadd.log (ne_of_gt hu_pos)
      simpa using hl
    have hsub := hpoly.sub hlog
    convert hsub using 1
    field_simp [ne_of_gt hu_pos]
    ring
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro u hu
      exact (hf_deriv u hu).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Ici] at hu
      exact (hf_deriv u (Set.mem_Ici.mpr (le_of_lt hu))).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ici] at hu
      have hu_ge : 0 ≤ u := le_of_lt (Set.mem_Ioi.mp hu)
      rw [(hf_deriv u (Set.mem_Ici.mpr hu_ge)).deriv]
      exact div_nonneg (pow_nonneg hu_ge 3) (by linarith)
  have h0_mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.self_mem_Ici
  have ht_mem : t ∈ Set.Ici (0 : ℝ) := ht
  have hle : f 0 ≤ f t := hf_mono h0_mem ht_mem ht
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at hle
  simp only [f] at hle
  linarith

/-- For every `p ≥ 2`, `log(p / (p - 1)) ≤ (QNum.logEulerUpper p).toReal`. -/
@[ualbf_core_theorem]
theorem log_euler_factor_le_upper {p : ℕ} (hp : 2 ≤ p) :
    Real.log ((p : ℝ) / ((p : ℝ) - 1)) ≤ (QNum.logEulerUpper p).toReal := by
  have hm_pos : 0 < p - 1 := by omega
  have hm_r_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hm_pos
  have hm_eq : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  set t : ℝ := 1 / ((p : ℝ) - 1)
  have ht_pos : 0 ≤ t := by
    apply div_nonneg (by norm_num)
    linarith [hm_eq ▸ hm_r_pos]
  have hratio : (p : ℝ) / ((p : ℝ) - 1) = 1 + t := by
    have hne : (p : ℝ) - 1 ≠ 0 := by linarith [hm_eq ▸ hm_r_pos]
    unfold t
    field_simp [hne]
    ring
  rw [hratio]
  have hcubic := log_one_add_le_cubic ht_pos
  refine le_trans hcubic ?_
  unfold QNum.logEulerUpper
  dsimp only
  set m := p - 1
  have hden_pos : 0 < 6 * (m * (m * m)) :=
    Nat.mul_pos (by decide) (Nat.mul_pos hm_pos (Nat.mul_pos hm_pos hm_pos))
  rw [QNum.norm_toReal hden_pos]
  have hsub_ok : 3 * m ≤ 6 * (m * m) := by nlinarith
  have hm_ne : ((m : ℕ) : ℝ) ≠ 0 := ne_of_gt hm_r_pos
  have hcast_num :
      ((Int.ofNat ((6 * (m * m) - 3 * m) + 2) : Int) : ℝ) =
        6 * ((m : ℝ) ^ 2) - 3 * (m : ℝ) + 2 := by
    change (((6 * (m * m) - 3 * m + 2 : ℕ) : ℝ)) = 6 * ((m : ℝ) ^ 2) - 3 * (m : ℝ) + 2
    rw [Nat.cast_add, Nat.cast_sub hsub_ok]
    push_cast
    ring
  have hcast_den :
      ((6 * (m * (m * m)) : Nat) : ℝ) = 6 * (m : ℝ) ^ 3 := by
    push_cast
    ring
  rw [hcast_num, hcast_den]
  have ht_eq : t = 1 / (m : ℝ) := by
    unfold t
    rw [← hm_eq]
  rw [ht_eq]
  apply le_of_eq
  field_simp [hm_ne]
  ring

/-- Antitonicity of `log(p / (p - 1))`: if `2 ≤ q ≤ p`, then
    `log(p / (p - 1)) ≤ log(q / (q - 1))`. -/
lemma log_euler_factor_antitone {q p : ℕ} (hq : 2 ≤ q) (hqp : q ≤ p) :
    Real.log ((p : ℝ) / ((p : ℝ) - 1)) ≤ Real.log ((q : ℝ) / ((q : ℝ) - 1)) := by
  have hq_r : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hp_r : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hqp_r : (q : ℝ) ≤ (p : ℝ) := by exact_mod_cast hqp
  apply Real.log_le_log (div_pos (by linarith) (by linarith))
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-! ### Part 2: Tight Padé-Series Bounds & 9-Digit `log 2` Lower Bound -/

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

/-- Rational lower bound `693147180 / 10^9 < Real.log 2` backed by `Real.log_two_gt_d9`. -/
lemma qnum_log_two_lower : QNum.logTwoLower.toReal < Real.log 2 :=
  qnum_log_two_lower_tight

/-! ### Part 3: General Logarithmic Abundancy Inequality -/

/-- **General Logarithmic Abundancy Inequality**:
    For every integer `N > 1`,
    `Real.log (abundancy_index N) ≤ ∑ p ∈ N.primeFactors, Real.log (p / (p - 1))`. -/
@[ualbf_core_theorem]
theorem log_abundancy_le_sum_log_euler {N : ℕ} (hN : 1 < N) :
    Real.log (abundancy_index N : ℝ) ≤
      ∑ p ∈ N.primeFactors, Real.log ((p : ℝ) / ((p : ℝ) - 1)) := by
  have h_decomp := totient_ratio_decomp hN
  have h_corr_ge1 : (1 : ℚ) ≤ ∏ p ∈ N.primeFactors,
      ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) := by
    apply Finset.one_le_prod
    intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.one_lt
    have hpow_gt1 : (1 : ℚ) < (p : ℚ) ^ (N.factorization p + 1) := by
      calc (1 : ℚ) = 1 ^ (N.factorization p + 1) := (one_pow _).symm
        _ < (p : ℚ) ^ (N.factorization p + 1) :=
          pow_lt_pow_left₀ hp_gt1 (by norm_num) (by omega)
    rw [one_le_div (by linarith)]
    linarith
  have h_ab_pos_q : (0 : ℚ) < abundancy_index N := by
    unfold abundancy_index sigma
    have hN_mem : N ∈ N.divisors := Nat.mem_divisors.mpr ⟨dvd_refl N, by omega⟩
    have hsig_ge : N ≤ ∑ d ∈ N.divisors, d :=
      Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) hN_mem
    have hsig_pos : (0 : ℚ) < ((∑ d ∈ N.divisors, d : ℕ) : ℚ) :=
      Nat.cast_pos.mpr (by omega)
    have hN_pos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr (by omega)
    exact div_pos hsig_pos hN_pos
  have h_ab_le_prod_q : abundancy_index N ≤
      ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := by
    rw [← totient_ratio_eq_prod_primeFactors (by omega : 0 < N), h_decomp]
    nlinarith
  have h_ab_pos_r : (0 : ℝ) < (abundancy_index N : ℝ) := by exact_mod_cast h_ab_pos_q
  have h_prod_r : (abundancy_index N : ℝ) ≤
      ∏ p ∈ N.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
    have hcast : ((abundancy_index N : ℚ) : ℝ) ≤
        ((∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) : ℚ) : ℝ) :=
      Rat.cast_le.mpr h_ab_le_prod_q
    simpa [Rat.cast_prod] using hcast
  have h_log := Real.log_le_log h_ab_pos_r h_prod_r
  have h_ne0 : ∀ p ∈ N.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ≠ 0 := by
    intro p hp
    have hp_gt1 : (1 : ℝ) < (p : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    exact ne_of_gt (div_pos (by linarith) (by linarith))
  rw [Real.log_prod h_ne0] at h_log
  exact h_log

/-! ### Part 4: Pure Prime-Indicator Cardinality Lemmas -/

/-- Prime-indicator vector `x : Nat → ℝ` for a finite prime basis `basis : List Nat`
    plus a tail-count variable at index `basis.length` counting prime factors `p ∉ basis`. -/
noncomputable def primeIndicator (N : ℕ) (basis : List ℕ) (j : ℕ) : ℝ :=
  match basis[j]? with
  | some p => if p ∈ N.primeFactors then 1 else 0
  | none =>
    if j = basis.length then
      ((N.primeFactors.filter (fun p => p ∉ basis)).card : ℝ)
    else 0

lemma primeIndicator_nonneg (N : ℕ) (basis : List ℕ) (j : ℕ) :
    0 ≤ primeIndicator N basis j := by
  unfold primeIndicator
  cases basis[j]? with
  | some p =>
    dsimp only
    split_ifs <;> norm_num
  | none =>
    dsimp only
    split_ifs
    · exact Nat.cast_nonneg _
    · norm_num

lemma primeIndicator_le_one (N : ℕ) (basis : List ℕ) {j p : ℕ} (h : basis[j]? = some p) :
    primeIndicator N basis j ≤ 1 := by
  unfold primeIndicator
  rw [h]
  dsimp only
  split_ifs <;> norm_num

/-- Sum of `w p` over `p ∈ basis` with `p ∈ N.primeFactors` when `basis.Nodup`. -/
lemma sum_basis_primeIndicator (N : ℕ) (basis : List ℕ) (hnodup : basis.Nodup)
    (w : ℕ → ℝ) :
    ∑ j ∈ Finset.range basis.length,
        w (basis.getD j 0) * primeIndicator N basis j =
      ∑ p ∈ N.primeFactors.filter (fun p => p ∈ basis), w p := by
  induction basis with
  | nil => simp
  | cons p ps ih =>
    rw [List.nodup_cons] at hnodup
    obtain ⟨hp_not_ps, hps_nodup⟩ := hnodup
    rw [List.length_cons, Finset.sum_range_succ']
    have h0 : w ((p :: ps).getD 0 0) * primeIndicator N (p :: ps) 0 =
        if p ∈ N.primeFactors then w p else 0 := by
      unfold primeIndicator
      simp only [List.getD_cons_zero, List.getElem?_cons_zero]
      split_ifs <;> ring
    have htail : ∑ j ∈ Finset.range ps.length,
        w ((p :: ps).getD (j + 1) 0) * primeIndicator N (p :: ps) (j + 1) =
        ∑ j ∈ Finset.range ps.length,
        w (ps.getD j 0) * primeIndicator N ps j := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj_lt : j < ps.length := Finset.mem_range.mp hj
      unfold primeIndicator
      simp [hj_lt]
    rw [h0, htail, ih hps_nodup]
    by_cases hp_mem : p ∈ N.primeFactors
    · rw [if_pos hp_mem]
      have hset : N.primeFactors.filter (fun q => q ∈ p :: ps) =
          insert p (N.primeFactors.filter (fun q => q ∈ ps)) := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_insert, List.mem_cons]
        constructor
        · rintro ⟨hq, rfl | hqps⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hq, hqps⟩
        · rintro (rfl | ⟨hq, hqps⟩)
          · exact ⟨hp_mem, Or.inl rfl⟩
          · exact ⟨hq, Or.inr hqps⟩
      have hp_not_filt : p ∉ N.primeFactors.filter (fun q => q ∈ ps) := by
        simp [hp_not_ps]
      rw [hset, Finset.sum_insert hp_not_filt, add_comm]
    · rw [if_neg hp_mem, add_zero]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext q
      simp only [Finset.mem_filter, List.mem_cons]
      constructor
      · intro ⟨hq, hqps⟩; exact ⟨hq, Or.inr hqps⟩
      · rintro ⟨hq, rfl | hqps⟩
        · exact absurd hq hp_mem
        · exact ⟨hq, hqps⟩

/-- **Prime-Indicator Cardinality Linear Inequality**:
    If `N.primeFactors.card ≤ k` and `basis.Nodup`, then the sum of `primeIndicator N basis j`
    over `j ∈ [0, basis.length]` (basis primes plus tail count) is `≤ k`. -/
lemma primeIndicator_cardinality_bound (N : ℕ) (basis : List ℕ) (hnodup : basis.Nodup)
    (k : ℕ) (hk : N.primeFactors.card ≤ k) :
    ∑ j ∈ Finset.range (basis.length + 1), primeIndicator N basis j ≤ (k : ℝ) := by
  rw [Finset.sum_range_succ]
  have h1 := sum_basis_primeIndicator N basis hnodup (fun _ => (1 : ℝ))
  simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
  rw [h1]
  have htail : primeIndicator N basis basis.length =
      ((N.primeFactors.filter (fun p => p ∉ basis)).card : ℝ) := by
    unfold primeIndicator
    have hnone : basis[basis.length]? = none := List.getElem?_eq_none (le_refl _)
    rw [hnone]
    dsimp only
    rw [if_pos rfl]
  rw [htail]
  have hpart : (N.primeFactors.filter (fun p => p ∈ basis)).card +
      (N.primeFactors.filter (fun p => p ∉ basis)).card = N.primeFactors.card :=
    Finset.card_filter_add_card_filter_not (fun p => p ∈ basis)
  have hle : ((N.primeFactors.filter (fun p => p ∈ basis)).card : ℝ) +
      ((N.primeFactors.filter (fun p => p ∉ basis)).card : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (hpart.symm ▸ hk)
  exact hle

end NumberTheory.EulerProduct
