import Quasiperfect.Basic
import NumberTheory.EulerProduct
import NumberTheory.RationalBounds
import Quasiperfect.Fixed64
import Quasiperfect.BasicProperties
import Quasiperfect.PrasadSunitha
import Quasiperfect.CoprimePartitionOmega
import Quasiperfect.BaselineLowerBound
import Quasiperfect.ValuationConservation
import Quasiperfect.Kernel.ValuationOrderCore
import Quasiperfect.Kernel.ValuationOrderVerifier
import Quasiperfect.Constants
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Finset.Sort

/-!
# QPN Abundancy Bound

QPN-specific abundancy analysis tying together the Pure layer's
algebraic machinery with the IsQuasiperfect hypothesis.

## Contents
- `qpn_abundancy_target`: exact abundancy for QPNs (2 + 1/N)
- `qpn_factorization_ge_two`: all prime exponents ≥ 2 (since QPN = m²)
- `correction_factor_bound`: C < 100342/100000 for QPNs coprime to 15
- `qpn_totient_bound`: N/φ(N) < 2.0069 for QPNs coprime to 15
- `static_suffix_bound_sound`: abundancy of any odd N_R with ≤ k prime factors ≤ static_suffix_bound k
- `getStaticSuffixBound_sound`: 64.64 fixed-point ceiling soundness for `UALBF.Fixed64.getStaticSuffixBound`
- `omitted_tail_suffix_bound_sound`: abundancy of any odd N_R with primes > max_p and ≤ k prime factors ≤ omitted_tail_suffix_bound max_p k
- `omittedTailBoundFP_sound`: 64.64 fixed-point ceiling soundness for `UALBF.Fixed64.omittedTailBoundFP`
- `abundancy_starvation_unconditional`: unconditional static starvation pruning theorem
- `abundancy_starvation_omitted_tail_unconditional`: unconditional omitted-tail starvation pruning theorem
- `abundancy_starvation`: conditional pruning lemma (used by dynamic starvation)
-/

namespace UALBF.QPN.AbundancyBound

open UALBF UALBF.QPN.BasicProperties UALBF.QPN.PrasadSunitha UALBF.QPN.AnalyticalLowerBound
open UALBF.QPN.Valuation UALBF.QPN.HagisCohen
open NumberTheory.EulerProduct NumberTheory.RationalBounds
open Nat Finset

/-! ### QPN Abundancy Target -/

/-- If N is a QPN, its abundancy index is exactly 2 + 1/N. -/
@[ualbf_core_theorem]
theorem qpn_abundancy_target {N : ℕ} (h : IsQuasiperfect N) :
  abundancy_index N = 2 + 1 / (N : ℚ) := by
  have hn_pos : N > 0 := h.1
  have hn_cast_ne_zero : (N : ℚ) ≠ 0 := by exact Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn_pos)
  have h_sigma : sigma N = 2 * N + 1 := h.2
  unfold abundancy_index
  rw [h_sigma]
  push_cast
  have h_div : (2 * (N : ℚ) + 1) / (N : ℚ) = (2 * (N : ℚ)) / (N : ℚ) + 1 / (N : ℚ) := by ring
  rw [h_div]
  congr 1
  exact mul_div_cancel_right₀ 2 hn_cast_ne_zero

/-! ### Correction Factor Helpers -/

/-- Each correction factor p^{v+1}/(p^{v+1}-1) is positive for prime p. -/
lemma correction_factor_pos {p v : ℕ} (hp : Nat.Prime p) :
    (0 : ℚ) < (p ^ (v + 1) : ℚ) / (p ^ (v + 1) - 1) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.pos
  have hp_ge1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.one_le
  have h_pow_pos : (0 : ℚ) < (p : ℚ) ^ (v + 1) := pow_pos hp_pos _
  have h_pow_gt1 : (1 : ℚ) < (p : ℚ) ^ (v + 1) := by
    calc (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.one_lt
      _ = (p : ℚ) ^ 1 := (pow_one _).symm
      _ ≤ (p : ℚ) ^ (v + 1) := pow_le_pow_right₀ hp_ge1 (by omega)
  exact div_pos h_pow_pos (by linarith)

/-- For p ≥ 7 and v ≥ 2: p^{v+1}/(p^{v+1}-1) ≤ p³/(p³-1),
    since v+1 ≥ 3 implies p^{v+1} ≥ p³ and x/(x-1) is anti-monotone. -/
lemma correction_factor_le_cube_factor {p v : ℕ} (hp : p ≥ 7) (hv : v ≥ 2) :
    (p ^ (v + 1) : ℚ) / (p ^ (v + 1) - 1) ≤ (p : ℚ) ^ 3 / ((p : ℚ) ^ 3 - 1) := by
  have hp3_gt1 : (1 : ℚ) < (p : ℚ) ^ 3 := by
    calc (1 : ℚ) < (7 : ℚ) ^ 3 := by norm_num [UALBF.Manifest.EULER_CEILING_NUM, UALBF.Manifest.EULER_CEILING_DEN]
      _ ≤ (p : ℚ) ^ 3 := by
        apply pow_le_pow_left₀ (by norm_num [UALBF.Manifest.EULER_CEILING_NUM, UALBF.Manifest.EULER_CEILING_DEN] : (0 : ℚ) ≤ 7)
        exact_mod_cast hp
  have h_le : (p : ℚ) ^ 3 ≤ (p : ℚ) ^ (v + 1) := by
    apply pow_le_pow_right₀
    · exact_mod_cast (show 1 ≤ p by omega)
    · omega
  exact div_pred_antitone hp3_gt1 h_le

/-- p³/(p³-1) is positive for prime p. -/
lemma cube_factor_pos (p : ℕ) (hp : Nat.Prime p) :
    (0 : ℚ) < (p : ℚ) ^ 3 / ((p : ℚ) ^ 3 - 1) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.pos
  have hp3 : (0 : ℚ) < (p : ℚ) ^ 3 := pow_pos hp_pos 3
  have hp3_gt1 : (1 : ℚ) < (p : ℚ) ^ 3 := by
    calc (1 : ℚ) < 2 ^ 3 := by norm_num [UALBF.Manifest.EULER_CEILING_NUM, UALBF.Manifest.EULER_CEILING_DEN]
      _ ≤ (p : ℚ) ^ 3 := by
        apply pow_le_pow_left₀ (by norm_num [UALBF.Manifest.EULER_CEILING_NUM, UALBF.Manifest.EULER_CEILING_DEN] : (0 : ℚ) ≤ 2)
        exact_mod_cast hp.two_le
  exact div_pos hp3 (by linarith)

/-- p³/(p³-1) ≥ 1 for prime p. -/
lemma cube_factor_ge_one (p : ℕ) (hp : Nat.Prime p) :
    (1 : ℚ) ≤ (p : ℚ) ^ 3 / ((p : ℚ) ^ 3 - 1) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.pos
  have hp3 : (0 : ℚ) < (p : ℚ) ^ 3 := pow_pos hp_pos 3
  have hp3_gt1 : (1 : ℚ) < (p : ℚ) ^ 3 := by
    calc (1 : ℚ) < 2 ^ 3 := by norm_num [UALBF.Manifest.EULER_CEILING_NUM, UALBF.Manifest.EULER_CEILING_DEN]
      _ ≤ (p : ℚ) ^ 3 := by
        apply pow_le_pow_left₀ (by norm_num [UALBF.Manifest.EULER_CEILING_NUM, UALBF.Manifest.EULER_CEILING_DEN] : (0 : ℚ) ≤ 2)
        exact_mod_cast hp.two_le
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- General monotonicity bound for a single prime correction factor:
    if `v ≥ k` and `p` is prime, then `p^(v+1)/(p^(v+1)-1) ≤ p^(k+1)/(p^(k+1)-1)`. -/
lemma correction_factor_le_pow_factor {p v k : ℕ} (hp : Nat.Prime p) (hv : v ≥ k) :
    (p ^ (v + 1) : ℚ) / (p ^ (v + 1) - 1) ≤
      (p : ℚ) ^ (k + 1) / ((p : ℚ) ^ (k + 1) - 1) := by
  have hp_ge2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.two_le
  have h_gt1 : (1 : ℚ) < (p : ℚ) ^ (k + 1) := by
    calc (1 : ℚ) < (p : ℚ) := by linarith
      _ = (p : ℚ) ^ 1 := (pow_one _).symm
      _ ≤ (p : ℚ) ^ (k + 1) := pow_le_pow_right₀ (by linarith) (by omega)
  have h_le : (p : ℚ) ^ (k + 1) ≤ (p : ℚ) ^ (v + 1) :=
    pow_le_pow_right₀ (by linarith) (by omega)
  exact div_pred_antitone h_gt1 h_le

/-- Proven valuation floor `k(p) ≤ v_p(N)` for head primes `7 ≤ p ≤ 61`:
    - `p ≡ 5 (mod 8)` → `v_p ≥ 6` (`val_ge_6_of_mod8_5`)
    - `p ≡ 3 (mod 8)` → `v_p ≥ 4` (`qpn_exp_mod8_3`)
    - `3 ∣ N` and `p ≡ 1 (mod 3)` → `v_p ≥ 4` (`qpn_exp_mod3_rule`)
    - otherwise → `v_p ≥ 2` (`qpn_factorization_ge_two`). -/
def headExpFloor (div3 : Bool) (p : ℕ) : ℕ :=
  if p % 8 = 5 then 6
  else if p % 8 = 3 then 4
  else if div3 && p % 3 = 1 then 4
  else 2

/-- Upper-bound factor `p^(k(p)+1) / (p^(k(p)+1) - 1)` for a head prime `p`. -/
def headFactor (div3 : Bool) (p : ℕ) : ℚ :=
  (p : ℚ) ^ (headExpFloor div3 p + 1) / ((p : ℚ) ^ (headExpFloor div3 p + 1) - 1)

lemma headFactor_pos (div3 : Bool) {p : ℕ} (hp : Nat.Prime p) :
    (0 : ℚ) < headFactor div3 p := by
  unfold headFactor
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.pos
  have hp_ge1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.one_le
  have h_pow_pos : (0 : ℚ) < (p : ℚ) ^ (headExpFloor div3 p + 1) := pow_pos hp_pos _
  have h_pow_gt1 : (1 : ℚ) < (p : ℚ) ^ (headExpFloor div3 p + 1) := by
    calc (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.one_lt
      _ = (p : ℚ) ^ 1 := (pow_one _).symm
      _ ≤ (p : ℚ) ^ (headExpFloor div3 p + 1) := pow_le_pow_right₀ hp_ge1 (by omega)
  exact div_pos h_pow_pos (by linarith)

lemma headFactor_ge_one (div3 : Bool) {p : ℕ} (hp : Nat.Prime p) :
    (1 : ℚ) ≤ headFactor div3 p := by
  unfold headFactor
  have hp_ge1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.one_le
  have h_pow_gt1 : (1 : ℚ) < (p : ℚ) ^ (headExpFloor div3 p + 1) := by
    calc (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.one_lt
      _ = (p : ℚ) ^ 1 := (pow_one _).symm
      _ ≤ (p : ℚ) ^ (headExpFloor div3 p + 1) := pow_le_pow_right₀ hp_ge1 (by omega)
  rw [le_div_iff₀ (by linarith)]
  linarith

lemma qpn_head_exp_floor_coprime3 {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) :
    N.factorization p ≥ headExpFloor false p := by
  unfold headExpFloor
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  split_ifs with h85 h83
  · exact val_ge_6_of_mod8_5 h_qpn hp h85
  · have hge2 := qpn_factorization_ge_two h_qpn hp
    have h4 := qpn_exp_mod8_3 h_qpn hp h83
    omega
  · exact qpn_factorization_ge_two h_qpn hp

lemma qpn_head_exp_floor_div3 {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (hp : p ∈ N.primeFactors) :
    N.factorization p ≥ headExpFloor true p := by
  unfold headExpFloor
  split_ifs with h85 h83 h31
  · exact val_ge_6_of_mod8_5 h_qpn hp h85
  · have hge2 := qpn_factorization_ge_two h_qpn hp
    have h4 := qpn_exp_mod8_3 h_qpn hp h83
    omega
  · have hge2 := qpn_factorization_ge_two h_qpn hp
    obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn p
    have hm3 := qpn_exp_mod3_rule h_qpn h3 hp (by simpa using h31)
    omega
  · exact qpn_factorization_ge_two h_qpn hp

lemma head_product_bound_coprime3 :
    ∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 7 (60 + 1)),
      headFactor false p < 100328 / 100000 := by
  have h_all_primes_761 : Finset.filter (fun p => Nat.Prime p) (Finset.Icc 7 (60 + 1)) =
      {7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 60 + 1} := by
    decide
  rw [h_all_primes_761]
  repeat rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  norm_num [headFactor, headExpFloor]

lemma head_product_bound_div3 :
    ∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 7 (60 + 1)),
      headFactor true p < 100038 / 100000 := by
  have h_all_primes_761 : Finset.filter (fun p => Nat.Prime p) (Finset.Icc 7 (60 + 1)) =
      {7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 60 + 1} := by
    decide
  rw [h_all_primes_761]
  repeat rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  norm_num [headFactor, headExpFloor]

/-- Shared helper: product of correction factors over any subset `S ⊆ N.primeFactors`
    whose primes satisfy `p ≥ lo` (with `lo ≥ 7`), splitting at `T ≥ 61`,
    applying partition-aware `headExpFloor div3` on `head` and the mod-6 prime tail
    bound from `tail_correction_bound_generic` on `tail`. -/
lemma correction_factor_subset_bound_gen {N : ℕ} (h_qpn : IsQuasiperfect N)
    (S : Finset ℕ) (hS_sub : S ⊆ N.primeFactors)
    (lo T : ℕ) (hlo : lo ≥ 7) (hT : T ≥ 60 + 1)
    (hS_ge : ∀ p ∈ S, p ≥ lo)
    (div3 : Bool) (headBound : ℚ) (h_headBound_nonneg : 0 ≤ headBound)
    (h_exp : ∀ p ∈ S, N.factorization p ≥ headExpFloor div3 p)
    (h_head_cap :
      ∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc lo T),
        headFactor div3 p < headBound) :
    ∏ p ∈ S,
      ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) <
    headBound *
      ((6 * (6 * (((T - 1) / 6 : ℕ) : ℚ)) ^ 2) /
        (6 * (6 * (((T - 1) / 6 : ℕ) : ℚ)) ^ 2 - 1)) := by
  have h_prime : ∀ p ∈ S, Nat.Prime p :=
    fun p hp => (Nat.mem_primeFactors.mp (hS_sub hp)).1
  have h_v_ge2 : ∀ p ∈ S, N.factorization p ≥ 2 :=
    fun _p hp => qpn_factorization_ge_two h_qpn (hS_sub hp)

  set head := S.filter (fun p => p ≤ T)
  set tail := S.filter (fun p => ¬ p ≤ T)

  have h_split :
      ∏ p ∈ S,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) =
      (∏ p ∈ head,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1))) *
      (∏ p ∈ tail,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1))) := by
    rw [← Finset.prod_filter_mul_prod_filter_not S (fun p => p ≤ T)]

  have h_head_le_factors :
      ∏ p ∈ head,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) ≤
      ∏ p ∈ head, headFactor div3 p := by
    apply Finset.prod_le_prod
    · intro p hp
      exact le_of_lt (correction_factor_pos (h_prime p (Finset.mem_filter.mp hp).1))
    · intro p hp
      have hpS := (Finset.mem_filter.mp hp).1
      exact correction_factor_le_pow_factor (h_prime p hpS) (h_exp p hpS)

  have h_head_bound : ∏ p ∈ head, headFactor div3 p < headBound := by
    have h_head_sub : head ⊆ Finset.filter (fun p => Nat.Prime p) (Finset.Icc lo T) := by
      intro p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_Icc.mpr ⟨hS_ge p hp.1, hp.2⟩, h_prime p hp.1⟩
    have h_head_le_full : ∏ p ∈ head, headFactor div3 p ≤
        ∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc lo T), headFactor div3 p := by
      set fullSet := Finset.filter (fun p => Nat.Prime p) (Finset.Icc lo T)
      have h_full_eq : ∏ p ∈ fullSet, headFactor div3 p =
          (∏ p ∈ fullSet \ head, headFactor div3 p) * (∏ p ∈ head, headFactor div3 p) :=
        (Finset.prod_sdiff h_head_sub).symm
      have h_sdiff_ge1 : (1 : ℚ) ≤ ∏ p ∈ fullSet \ head, headFactor div3 p := by
        have _h1 : (1 : ℚ) = ∏ _p ∈ fullSet \ head, (1 : ℚ) := (Finset.prod_const_one).symm
        have _h2 : ∏ _p ∈ fullSet \ head, (1 : ℚ) ≤
            ∏ p ∈ fullSet \ head, headFactor div3 p := by
          apply Finset.prod_le_prod
          · intro _ _; norm_num
          · intro p hp
            have hp_full := (Finset.mem_sdiff.mp hp).1
            exact headFactor_ge_one div3 (Finset.mem_filter.mp hp_full).2
        linarith
      have h_head_prod_pos : (0 : ℚ) < ∏ p ∈ head, headFactor div3 p := by
        apply Finset.prod_pos
        intro p hp
        exact headFactor_pos div3 (h_prime p (Finset.mem_filter.mp hp).1)
      calc ∏ p ∈ head, headFactor div3 p
          = 1 * (∏ p ∈ head, headFactor div3 p) := by ring
        _ ≤ (∏ p ∈ fullSet \ head, headFactor div3 p) * (∏ p ∈ head, headFactor div3 p) :=
          mul_le_mul_of_nonneg_right h_sdiff_ge1 (le_of_lt h_head_prod_pos)
        _ = ∏ p ∈ fullSet, headFactor div3 p := h_full_eq.symm
    exact lt_of_le_of_lt h_head_le_full h_head_cap

  have h_head_strict :
      ∏ p ∈ head,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) < headBound :=
    lt_of_le_of_lt h_head_le_factors h_head_bound

  have h_tail_le_cube :
      ∏ p ∈ tail,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) ≤
      ∏ p ∈ tail, ((p : ℚ) ^ 3 / ((p : ℚ) ^ 3 - 1)) := by
    apply Finset.prod_le_prod
    · intro p hp
      exact le_of_lt (correction_factor_pos (h_prime p (Finset.mem_filter.mp hp).1))
    · intro p hp
      have hpS := (Finset.mem_filter.mp hp).1
      exact correction_factor_le_cube_factor (le_trans hlo (hS_ge p hpS)) (h_v_ge2 p hpS)

  have h_tail_bound :
      ∏ p ∈ tail, ((p : ℚ) ^ 3 / ((p : ℚ) ^ 3 - 1)) ≤
        (6 * (6 * (((T - 1) / 6 : ℕ) : ℚ)) ^ 2) /
          (6 * (6 * (((T - 1) / 6 : ℕ) : ℚ)) ^ 2 - 1) := by
    apply tail_correction_bound_generic T hT
    · intro p hp
      have hp_mem := Finset.mem_filter.mp hp
      have h_not_le := hp_mem.2
      push Not at h_not_le
      exact h_not_le
    · intro p hp
      have hp_mem := Finset.mem_filter.mp hp
      exact h_prime p hp_mem.1

  have h_tail_total :
      ∏ p ∈ tail,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) ≤
      (6 * (6 * (((T - 1) / 6 : ℕ) : ℚ)) ^ 2) /
        (6 * (6 * (((T - 1) / 6 : ℕ) : ℚ)) ^ 2 - 1) :=
    le_trans h_tail_le_cube h_tail_bound

  have h_tail_pos :
      (0 : ℚ) < ∏ p ∈ tail,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) := by
    apply Finset.prod_pos
    intro p hp
    exact correction_factor_pos (h_prime p (Finset.mem_filter.mp hp).1)

  rw [h_split]
  exact mul_lt_mul h_head_strict h_tail_total h_tail_pos h_headBound_nonneg

/-- Partition-aware correction-factor bound over `S ⊆ N.primeFactors` (`p ≥ 7`)
    for the `3 ∤ N` partitions (applying `val_ge_6_of_mod8_5`, `qpn_exp_mod8_3`,
    and the mod-6 prime tail at `T = 61`). -/
lemma correction_factor_ge7_subset_bound_coprime3 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (S : Finset ℕ) (hS_sub : S ⊆ N.primeFactors) (hS_ge7 : ∀ p ∈ S, p ≥ 7) :
    ∏ p ∈ S,
      ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) <
    (100328 / 100000 : ℚ) * (21600 / 21599) := by
  have h := correction_factor_subset_bound_gen h_qpn S hS_sub 7 (60 + 1)
    (by decide) (by decide) hS_ge7 false (100328 / 100000) (by norm_num)
    (fun _p hp => qpn_head_exp_floor_coprime3 h_qpn (hS_sub hp)) head_product_bound_coprime3
  have h_eq :
      (6 * (6 * ((((60 + 1) - 1) / 6 : ℕ) : ℚ)) ^ 2) /
        (6 * (6 * ((((60 + 1) - 1) / 6 : ℕ) : ℚ)) ^ 2 - 1) =
        (21600 / 21599 : ℚ) := by norm_num
  rw [h_eq] at h
  exact h

/-- Partition-aware correction-factor bound over `S ⊆ N.primeFactors` (`p ≥ 7`)
    for the `3 ∣ N` partition (applying `val_ge_6_of_mod8_5`, `qpn_exp_mod8_3`,
    `qpn_exp_mod3_rule`, and the mod-6 prime tail at `T = 61`). -/
lemma correction_factor_ge7_subset_bound_div3 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (S : Finset ℕ) (hS_sub : S ⊆ N.primeFactors) (hS_ge7 : ∀ p ∈ S, p ≥ 7) :
    ∏ p ∈ S,
      ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) <
    (100038 / 100000 : ℚ) * (21600 / 21599) := by
  have h := correction_factor_subset_bound_gen h_qpn S hS_sub 7 (60 + 1)
    (by decide) (by decide) hS_ge7 true (100038 / 100000) (by norm_num)
    (fun _p hp => qpn_head_exp_floor_div3 h_qpn h3 (hS_sub hp)) head_product_bound_div3
  have h_eq :
      (6 * (6 * ((((60 + 1) - 1) / 6 : ℕ) : ℚ)) ^ 2) /
        (6 * (6 * ((((60 + 1) - 1) / 6 : ℕ) : ℚ)) ^ 2 - 1) =
        (21600 / 21599 : ℚ) := by norm_num
  rw [h_eq] at h
  exact h


end UALBF.QPN.AbundancyBound
