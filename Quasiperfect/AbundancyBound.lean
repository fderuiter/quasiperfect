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
private lemma correction_factor_pos {p v : ℕ} (hp : Nat.Prime p) :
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
private lemma cube_factor_pos (p : ℕ) (hp : Nat.Prime p) :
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
private lemma cube_factor_ge_one (p : ℕ) (hp : Nat.Prime p) :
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
private lemma correction_factor_le_pow_factor {p v k : ℕ} (hp : Nat.Prime p) (hv : v ≥ k) :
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
private def headExpFloor (div3 : Bool) (p : ℕ) : ℕ :=
  if p % 8 = 5 then 6
  else if p % 8 = 3 then 4
  else if div3 && p % 3 = 1 then 4
  else 2

/-- Upper-bound factor `p^(k(p)+1) / (p^(k(p)+1) - 1)` for a head prime `p`. -/
private def headFactor (div3 : Bool) (p : ℕ) : ℚ :=
  (p : ℚ) ^ (headExpFloor div3 p + 1) / ((p : ℚ) ^ (headExpFloor div3 p + 1) - 1)

private lemma headFactor_pos (div3 : Bool) {p : ℕ} (hp : Nat.Prime p) :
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

private lemma headFactor_ge_one (div3 : Bool) {p : ℕ} (hp : Nat.Prime p) :
    (1 : ℚ) ≤ headFactor div3 p := by
  unfold headFactor
  have hp_ge1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.one_le
  have h_pow_gt1 : (1 : ℚ) < (p : ℚ) ^ (headExpFloor div3 p + 1) := by
    calc (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.one_lt
      _ = (p : ℚ) ^ 1 := (pow_one _).symm
      _ ≤ (p : ℚ) ^ (headExpFloor div3 p + 1) := pow_le_pow_right₀ hp_ge1 (by omega)
  rw [le_div_iff₀ (by linarith)]
  linarith

private lemma qpn_head_exp_floor_coprime3 {N p : ℕ} (h_qpn : IsQuasiperfect N)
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

private lemma qpn_head_exp_floor_div3 {N p : ℕ} (h_qpn : IsQuasiperfect N)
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

private lemma head_product_bound_coprime3 :
    ∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 7 (60 + 1)),
      headFactor false p < 100328 / 100000 := by
  have h_all_primes_761 : Finset.filter (fun p => Nat.Prime p) (Finset.Icc 7 (60 + 1)) =
      {7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 60 + 1} := by
    decide
  rw [h_all_primes_761]
  repeat rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  norm_num [headFactor, headExpFloor]

private lemma head_product_bound_div3 :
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
private lemma correction_factor_subset_bound_gen {N : ℕ} (h_qpn : IsQuasiperfect N)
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
private lemma correction_factor_ge7_subset_bound_coprime3 {N : ℕ} (h_qpn : IsQuasiperfect N)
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
private lemma correction_factor_ge7_subset_bound_div3 {N : ℕ} (h_qpn : IsQuasiperfect N)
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

/-! ### Chunked Head Product Bounds for Sub-Partition Ceilings (`T = 61` and `T = 251`) -/

private lemma head_product_bound_coprime3_ge11_61 :
    ∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 11 (60 + 1)),
      headFactor false p < 100035017 / 100000000 := by
  have h_primes : Finset.filter (fun p => Nat.Prime p) (Finset.Icc 11 (60 + 1)) =
      {11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 60 + 1} := by
    decide
  rw [h_primes]
  repeat rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  norm_num [headFactor, headExpFloor]

private lemma head_product_bound_div3_7_61_tight :
    ∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 7 (60 + 1)),
      headFactor true p < 10003762 / (10 : ℚ) ^ 7 := by
  have h_primes : Finset.filter (fun p => Nat.Prime p) (Finset.Icc 7 (60 + 1)) =
      {7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 60 + 1} := by
    decide
  rw [h_primes]
  repeat rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  norm_num [headFactor, headExpFloor]

private lemma head_product_bound_div3_62_131 :
    ∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 62 131),
      headFactor true p < 10000050 / (10 : ℚ) ^ 7 := by
  have h_primes : Finset.filter (fun p => Nat.Prime p) (Finset.Icc 62 131) =
      {67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131} := by
    decide
  rw [h_primes]
  repeat rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  norm_num [headFactor, headExpFloor]

private lemma prime_Icc_split (lo mid hi : ℕ) (h1 : lo ≤ mid) (h2 : mid < hi) :
    Finset.filter (fun p => Nat.Prime p) (Finset.Icc lo hi) =
      Finset.filter (fun p => Nat.Prime p) (Finset.Icc lo mid) ∪
      Finset.filter (fun p => Nat.Prime p) (Finset.Icc (mid + 1) hi) := by
  ext p
  simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hp⟩
    by_cases hm : p ≤ mid
    · exact Or.inl ⟨⟨hlo, hm⟩, hp⟩
    · exact Or.inr ⟨⟨by omega, hhi⟩, hp⟩
  · rintro (⟨⟨hlo, hm⟩, hp⟩ | ⟨⟨hm, hhi⟩, hp⟩)
    · exact ⟨⟨hlo, by omega⟩, hp⟩
    · exact ⟨⟨by omega, hhi⟩, hp⟩

private lemma prime_Icc_disjoint (lo mid hi : ℕ) :
    Disjoint
      (Finset.filter (fun p => Nat.Prime p) (Finset.Icc lo mid))
      (Finset.filter (fun p => Nat.Prime p) (Finset.Icc (mid + 1) hi)) := by
  rw [Finset.disjoint_left]
  intro p hp1 hp2
  rw [Finset.mem_filter, Finset.mem_Icc] at hp1 hp2
  omega

private lemma head_prod_pos (div3 : Bool) (lo hi : ℕ) :
    (0 : ℚ) < ∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc lo hi), headFactor div3 p := by
  apply Finset.prod_pos
  intro p hp
  exact headFactor_pos div3 (Finset.mem_filter.mp hp).2

private lemma prime_ge17_not_dvd_small {p : ℕ} (hp : Nat.Prime p) (h17 : p ≥ 17) :
    p % 2 ≠ 0 ∧ p % 3 ≠ 0 ∧ p % 5 ≠ 0 ∧ p % 7 ≠ 0 ∧ p % 11 ≠ 0 ∧ p % 13 ≠ 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro hmod
    have hdvd : _ ∣ p := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h | h <;> omega

private lemma headFactor_ge_one_of_ge2 (div3 : Bool) {p : ℕ} (hp : p ≥ 2) :
    (1 : ℚ) ≤ headFactor div3 p := by
  unfold headFactor
  have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast (show 1 < p by omega)
  have h_pow_gt1 : (1 : ℚ) < (p : ℚ) ^ (headExpFloor div3 p + 1) := by
    calc (1 : ℚ) < (p : ℚ) := hp_gt1
      _ = (p : ℚ) ^ 1 := (pow_one _).symm
      _ ≤ (p : ℚ) ^ (headExpFloor div3 p + 1) := pow_le_pow_right₀ (le_of_lt hp_gt1) (by omega)
  rw [le_div_iff₀ (by linarith)]
  linarith

private lemma head_prod_le_of_subset (div3 : Bool) {S T : Finset ℕ}
    (hsub : S ⊆ T) (hT : ∀ p ∈ T, p ≥ 2) :
    ∏ p ∈ S, headFactor div3 p ≤ ∏ p ∈ T, headFactor div3 p := by
  have h_eq : ∏ p ∈ T, headFactor div3 p =
      (∏ p ∈ T \ S, headFactor div3 p) * (∏ p ∈ S, headFactor div3 p) :=
    (Finset.prod_sdiff hsub).symm
  have h_sdiff_ge1 : (1 : ℚ) ≤ ∏ p ∈ T \ S, headFactor div3 p := by
    have h1 : (1 : ℚ) = ∏ _p ∈ T \ S, (1 : ℚ) := (Finset.prod_const_one).symm
    rw [h1]
    exact Finset.prod_le_prod (fun _ _ => by norm_num)
      (fun p hp => headFactor_ge_one_of_ge2 div3 (hT p (Finset.mem_sdiff.mp hp).1))
  have hS_pos : (0 : ℚ) < ∏ p ∈ S, headFactor div3 p :=
    Finset.prod_pos (fun p hp => lt_of_lt_of_le (by norm_num)
      (headFactor_ge_one_of_ge2 div3 (hT p (hsub hp))))
  calc ∏ p ∈ S, headFactor div3 p
      = 1 * ∏ p ∈ S, headFactor div3 p := by ring
    _ ≤ (∏ p ∈ T \ S, headFactor div3 p) * (∏ p ∈ S, headFactor div3 p) :=
      mul_le_mul_of_nonneg_right h_sdiff_ge1 (le_of_lt hS_pos)
    _ = ∏ p ∈ T, headFactor div3 p := h_eq.symm

private lemma primes_132_167_sub :
    Finset.filter (fun p => Nat.Prime p) (Finset.Icc 132 167) ⊆
      {137, 139, 149, 151, 157, 163, 167} := by
  have hdec : ∀ p ∈ Finset.Icc 132 167,
      (p % 2 ≠ 0 ∧ p % 3 ≠ 0 ∧ p % 5 ≠ 0 ∧ p % 7 ≠ 0 ∧ p % 11 ≠ 0 ∧ p % 13 ≠ 0) →
      p ∈ ({137, 139, 149, 151, 157, 163, 167} : Finset ℕ) := by decide
  intro p hp
  rw [Finset.mem_filter] at hp
  exact hdec p hp.1 (prime_ge17_not_dvd_small hp.2 (by have := (Finset.mem_Icc.mp hp.1).1; omega))

private lemma primes_168_199_sub :
    Finset.filter (fun p => Nat.Prime p) (Finset.Icc 168 199) ⊆
      {173, 179, 181, 191, 193, 197, 199} := by
  have hdec : ∀ p ∈ Finset.Icc 168 199,
      (p % 2 ≠ 0 ∧ p % 3 ≠ 0 ∧ p % 5 ≠ 0 ∧ p % 7 ≠ 0 ∧ p % 11 ≠ 0 ∧ p % 13 ≠ 0) →
      p ∈ ({173, 179, 181, 191, 193, 197, 199} : Finset ℕ) := by decide
  intro p hp
  rw [Finset.mem_filter] at hp
  exact hdec p hp.1 (prime_ge17_not_dvd_small hp.2 (by have := (Finset.mem_Icc.mp hp.1).1; omega))

private lemma primes_200_229_sub :
    Finset.filter (fun p => Nat.Prime p) (Finset.Icc 200 229) ⊆
      {211, 223, 227, 229} := by
  have hdec : ∀ p ∈ Finset.Icc 200 229,
      (p % 2 ≠ 0 ∧ p % 3 ≠ 0 ∧ p % 5 ≠ 0 ∧ p % 7 ≠ 0 ∧ p % 11 ≠ 0 ∧ p % 13 ≠ 0) →
      p ∈ ({211, 223, 227, 229} : Finset ℕ) := by decide
  intro p hp
  rw [Finset.mem_filter] at hp
  exact hdec p hp.1 (prime_ge17_not_dvd_small hp.2 (by have := (Finset.mem_Icc.mp hp.1).1; omega))

private lemma primes_230_251_sub :
    Finset.filter (fun p => Nat.Prime p) (Finset.Icc 230 251) ⊆
      {233, 239, 241, 251} := by
  have hdec : ∀ p ∈ Finset.Icc 230 251,
      (p % 2 ≠ 0 ∧ p % 3 ≠ 0 ∧ p % 5 ≠ 0 ∧ p % 7 ≠ 0 ∧ p % 11 ≠ 0 ∧ p % 13 ≠ 0) →
      p ∈ ({233, 239, 241, 251} : Finset ℕ) := by decide
  intro p hp
  rw [Finset.mem_filter] at hp
  exact hdec p hp.1 (prime_ge17_not_dvd_small hp.2 (by have := (Finset.mem_Icc.mp hp.1).1; omega))

private lemma head_product_bound_div3_132_167 :
    ∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 132 167),
      headFactor true p < 100000061 / 100000000 := by
  refine lt_of_le_of_lt (head_prod_le_of_subset true primes_132_167_sub (by decide)) ?_
  repeat rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  norm_num [headFactor, headExpFloor]

private lemma head_product_bound_div3_168_199 :
    ∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 168 199),
      headFactor true p < 100000015 / 100000000 := by
  refine lt_of_le_of_lt (head_prod_le_of_subset true primes_168_199_sub (by decide)) ?_
  repeat rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  norm_num [headFactor, headExpFloor]

private lemma head_product_bound_div3_132_199 :
    ∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 132 199),
      headFactor true p < 100000077 / 100000000 := by
  rw [prime_Icc_split 132 167 199 (by decide) (by decide),
    Finset.prod_union (prime_Icc_disjoint 132 167 199)]
  have h := mul_lt_mul head_product_bound_div3_132_167
    (le_of_lt head_product_bound_div3_168_199) (head_prod_pos true 168 199) (by norm_num)
  exact lt_trans h (by norm_num)

private lemma head_product_bound_div3_200_229 :
    ∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 200 229),
      headFactor true p < 100000001 / 100000000 := by
  refine lt_of_le_of_lt (head_prod_le_of_subset true primes_200_229_sub (by decide)) ?_
  repeat rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  norm_num [headFactor, headExpFloor]

private lemma head_product_bound_div3_230_251 :
    ∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 230 251),
      headFactor true p < 100000016 / 100000000 := by
  refine lt_of_le_of_lt (head_prod_le_of_subset true primes_230_251_sub (by decide)) ?_
  repeat rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  norm_num [headFactor, headExpFloor]

private lemma head_product_bound_div3_200_251 :
    ∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 200 251),
      headFactor true p < 100000018 / 100000000 := by
  rw [prime_Icc_split 200 229 251 (by decide) (by decide),
    Finset.prod_union (prime_Icc_disjoint 200 229 251)]
  have h := mul_lt_mul head_product_bound_div3_200_229
    (le_of_lt head_product_bound_div3_230_251) (head_prod_pos true 230 251) (by norm_num)
  exact lt_trans h (by norm_num)

private lemma head_product_bound_coprime3_62_131 :
    ∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 62 131),
      headFactor false p < 100001201 / 100000000 := by
  have h_primes : Finset.filter (fun p => Nat.Prime p) (Finset.Icc 62 131) =
      {67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131} := by
    decide
  rw [h_primes]
  repeat rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  norm_num [headFactor, headExpFloor]

private lemma head_product_bound_coprime3_132_167 :
    ∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 132 167),
      headFactor false p < 100000090 / 100000000 := by
  refine lt_of_le_of_lt (head_prod_le_of_subset false primes_132_167_sub (by decide)) ?_
  repeat rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  norm_num [headFactor, headExpFloor]

private lemma head_product_bound_coprime3_168_199 :
    ∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 168 199),
      headFactor false p < 100000041 / 100000000 := by
  refine lt_of_le_of_lt (head_prod_le_of_subset false primes_168_199_sub (by decide)) ?_
  repeat rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  norm_num [headFactor, headExpFloor]

private lemma head_product_bound_coprime3_132_199 :
    ∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 132 199),
      headFactor false p < 100000132 / 100000000 := by
  rw [prime_Icc_split 132 167 199 (by decide) (by decide),
    Finset.prod_union (prime_Icc_disjoint 132 167 199)]
  have h := mul_lt_mul head_product_bound_coprime3_132_167
    (le_of_lt head_product_bound_coprime3_168_199) (head_prod_pos false 168 199) (by norm_num)
  exact lt_trans h (by norm_num)

private lemma head_product_bound_coprime3_200_229 :
    ∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 200 229),
      headFactor false p < 100000010 / 100000000 := by
  refine lt_of_le_of_lt (head_prod_le_of_subset false primes_200_229_sub (by decide)) ?_
  repeat rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  norm_num [headFactor, headExpFloor]

private lemma head_product_bound_coprime3_230_251 :
    ∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 230 251),
      headFactor false p < 100000023 / 100000000 := by
  refine lt_of_le_of_lt (head_prod_le_of_subset false primes_230_251_sub (by decide)) ?_
  repeat rw [Finset.prod_insert (by decide)]
  rw [Finset.prod_singleton]
  norm_num [headFactor, headExpFloor]

private lemma head_product_bound_coprime3_200_251 :
    ∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 200 251),
      headFactor false p < 100000034 / 100000000 := by
  rw [prime_Icc_split 200 229 251 (by decide) (by decide),
    Finset.prod_union (prime_Icc_disjoint 200 229 251)]
  have h := mul_lt_mul head_product_bound_coprime3_200_229
    (le_of_lt head_product_bound_coprime3_230_251) (head_prod_pos false 230 251) (by norm_num)
  exact lt_trans h (by norm_num)

private lemma head_product_bound_div3_7_251 :
    ∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 7 251),
      headFactor true p < 10003824 / (10 : ℚ) ^ 7 := by
  rw [prime_Icc_split 7 (60 + 1) 251 (by decide) (by decide),
    Finset.prod_union (prime_Icc_disjoint 7 (60 + 1) 251),
    prime_Icc_split 62 131 251 (by decide) (by decide),
    Finset.prod_union (prime_Icc_disjoint 62 131 251),
    prime_Icc_split 132 199 251 (by decide) (by decide),
    Finset.prod_union (prime_Icc_disjoint 132 199 251)]
  have h1 := head_product_bound_div3_7_61_tight
  have h2 := head_product_bound_div3_62_131
  have h3 := head_product_bound_div3_132_199
  have h4 := head_product_bound_div3_200_251
  have hp2 := head_prod_pos true 62 131
  have hp3 := head_prod_pos true 132 199
  have hp4 := head_prod_pos true 200 251
  have h34 :
      (∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 132 199), headFactor true p) *
      (∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 200 251), headFactor true p) <
      (100000077 / 100000000 : ℚ) * (100000018 / 100000000) :=
    mul_lt_mul h3 (le_of_lt h4) hp4 (by norm_num)
  have h234 :
      (∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 62 131), headFactor true p) *
      ((∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 132 199), headFactor true p) *
      (∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 200 251), headFactor true p)) <
      (10000050 / (10 : ℚ) ^ 7) * ((100000077 / 100000000) * (100000018 / 100000000)) :=
    mul_lt_mul h2 (le_of_lt h34) (mul_pos hp3 hp4) (by norm_num)
  have h1234 :
      (∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 7 (60 + 1)), headFactor true p) *
      ((∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 62 131), headFactor true p) *
      ((∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 132 199), headFactor true p) *
      (∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 200 251), headFactor true p))) <
      (10003762 / (10 : ℚ) ^ 7) *
      ((10000050 / (10 : ℚ) ^ 7) * ((100000077 / 100000000) * (100000018 / 100000000))) :=
    mul_lt_mul h1 (le_of_lt h234) (mul_pos hp2 (mul_pos hp3 hp4)) (by norm_num)
  exact lt_trans h1234 (by norm_num)

private lemma head_product_bound_coprime3_11_251 :
    ∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 11 251),
      headFactor false p < 100036385 / 100000000 := by
  rw [prime_Icc_split 11 (60 + 1) 251 (by decide) (by decide),
    Finset.prod_union (prime_Icc_disjoint 11 (60 + 1) 251),
    prime_Icc_split 62 131 251 (by decide) (by decide),
    Finset.prod_union (prime_Icc_disjoint 62 131 251),
    prime_Icc_split 132 199 251 (by decide) (by decide),
    Finset.prod_union (prime_Icc_disjoint 132 199 251)]
  have h1 := head_product_bound_coprime3_ge11_61
  have h2 := head_product_bound_coprime3_62_131
  have h3 := head_product_bound_coprime3_132_199
  have h4 := head_product_bound_coprime3_200_251
  have hp2 := head_prod_pos false 62 131
  have hp3 := head_prod_pos false 132 199
  have hp4 := head_prod_pos false 200 251
  have h34 :
      (∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 132 199), headFactor false p) *
      (∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 200 251), headFactor false p) <
      (100000132 / 100000000 : ℚ) * (100000034 / 100000000) :=
    mul_lt_mul h3 (le_of_lt h4) hp4 (by norm_num)
  have h234 :
      (∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 62 131), headFactor false p) *
      ((∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 132 199), headFactor false p) *
      (∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 200 251), headFactor false p)) <
      (100001201 / 100000000 : ℚ) * ((100000132 / 100000000) * (100000034 / 100000000)) :=
    mul_lt_mul h2 (le_of_lt h34) (mul_pos hp3 hp4) (by norm_num)
  have h1234 :
      (∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 11 (60 + 1)), headFactor false p) *
      ((∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 62 131), headFactor false p) *
      ((∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 132 199), headFactor false p) *
      (∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 200 251), headFactor false p))) <
      (100035017 / 100000000 : ℚ) *
      ((100001201 / 100000000) * ((100000132 / 100000000) * (100000034 / 100000000))) :=
    mul_lt_mul h1 (le_of_lt h234) (mul_pos hp2 (mul_pos hp3 hp4)) (by norm_num)
  exact lt_trans h1234 (by norm_num)

/-- Helper: every quasiperfect number satisfies `N > 1`. -/
private lemma qpn_gt_one {N : ℕ} (h_qpn : IsQuasiperfect N) : N > 1 := by
  by_contra hle; push Not at hle
  have hp_cases : N = 0 ∨ N = 1 := by omega
  rcases hp_cases with rfl | rfl
  · have h_eq : sigma 0 = 2 * 0 + 1 := h_qpn.2
    revert h_eq; decide
  · have h_eq : sigma 1 = 2 * 1 + 1 := h_qpn.2
    revert h_eq; decide

/-- Helper: the full correction-factor product over `N.primeFactors` is strictly positive. -/
private lemma full_correction_factor_pos {N : ℕ} :
    0 < ∏ p ∈ N.primeFactors,
      ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) := by
  apply Finset.prod_pos
  intro p hp
  exact correction_factor_pos (Nat.mem_primeFactors.mp hp).1

/-! ### Full Correction Factor Bounds (Partitioned) -/

/-- The full correction factor C = ∏ p^{v+1}/(p^{v+1}-1) over all
    prime factors of a QPN with gcd(N,15) = 1 is < 100333/100000.
    Uses partition-aware valuation floors on head primes (7 ≤ p ≤ 61)
    and the mod-6 prime tail bound (p > 61). -/
lemma correction_factor_bound {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 15 = 1) :
    ∏ p ∈ N.primeFactors,
      ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) <
    100333 / 100000 := by
  have h_ge7 := qpn_coprime_15_primes_ge_7 h_qpn h_coprime
  have h_sub := correction_factor_ge7_subset_bound_coprime3 h_qpn N.primeFactors
    (Finset.Subset.refl _) h_ge7
  have h_arith : (100328 / 100000 : ℚ) * (21600 / 21599) < 100333 / 100000 := by
    norm_num
  exact lt_trans h_sub h_arith

/-- Partitioned correction factor bound for `3 ∤ N ∧ 5 ∣ N`:
    using `v_5(N) ≥ 6` (`val_5_ge_6`), the factor at `p = 5` is `≤ 5^7 / (5^7 - 1)`
    and all remaining prime factors satisfy `p ≥ 7`, yielding `C < 100334 / 100000`. -/
@[ualbf_core_theorem]
lemma correction_factor_bound_div_5_coprime_3 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime_3 : N.gcd 3 = 1) (h_div_5 : 5 ∣ N) :
    ∏ p ∈ N.primeFactors,
      ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) <
    100334 / 100000 := by
  have h5_mem : 5 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h_div_5, Nat.ne_of_gt h_qpn.1⟩
  have h_split :
      ∏ p ∈ N.primeFactors,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) =
      ((5 ^ (N.factorization 5 + 1) : ℚ) / (5 ^ (N.factorization 5 + 1) - 1)) *
      ∏ p ∈ N.primeFactors.erase 5,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) :=
    (Finset.mul_prod_erase N.primeFactors _ h5_mem).symm
  have h5_le :
      ((5 ^ (N.factorization 5 + 1) : ℚ) / (5 ^ (N.factorization 5 + 1) - 1)) ≤
        (5 : ℚ) ^ 7 / ((5 : ℚ) ^ 7 - 1) :=
    correction_factor_le_pow_factor (by decide) (val_5_ge_6 h_qpn h5_mem)
  have h_ge7 : ∀ p ∈ N.primeFactors.erase 5, p ≥ 7 := by
    intro p hp
    have hp_ne5 : p ≠ 5 := (Finset.mem_erase.mp hp).1
    have hp_pf : p ∈ N.primeFactors := (Finset.mem_erase.mp hp).2
    have hp_prime := (Nat.mem_primeFactors.mp hp_pf).1
    have hp_dvd := (Nat.mem_primeFactors.mp hp_pf).2.1
    have hp_odd := qpn_prime_odd h_qpn hp_pf
    have hp_ne3 : p ≠ 3 := by
      rintro rfl
      have h3_gcd : 3 ∣ N.gcd 3 := Nat.dvd_gcd hp_dvd (dvd_refl 3)
      rw [h_coprime_3] at h3_gcd
      omega
    have hp2 := hp_prime.two_le
    have hp_ne2 : p ≠ 2 := by omega
    have hp_ne4 : p ≠ 4 := by intro h4; subst h4; exact absurd hp_prime (by decide)
    have hp_ne6 : p ≠ 6 := by intro h6; subst h6; exact absurd hp_prime (by decide)
    omega
  have h_rest := correction_factor_ge7_subset_bound_coprime3 h_qpn (N.primeFactors.erase 5)
    (Finset.erase_subset 5 N.primeFactors) h_ge7
  have h_rest_pos :
      (0 : ℚ) < ∏ p ∈ N.primeFactors.erase 5,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) := by
    apply Finset.prod_pos
    intro p hp
    exact correction_factor_pos (Nat.mem_primeFactors.mp (Finset.mem_erase.mp hp).2).1
  rw [h_split]
  have h_mul :
      ((5 ^ (N.factorization 5 + 1) : ℚ) / (5 ^ (N.factorization 5 + 1) - 1)) *
        (∏ p ∈ N.primeFactors.erase 5,
          ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1))) <
      ((5 : ℚ) ^ 7 / ((5 : ℚ) ^ 7 - 1)) *
        ((100328 / 100000 : ℚ) * (21600 / 21599)) :=
    mul_lt_mul' h5_le h_rest (le_of_lt h_rest_pos) (by positivity)
  have h_arith :
      ((5 : ℚ) ^ 7 / ((5 : ℚ) ^ 7 - 1)) *
        ((100328 / 100000 : ℚ) * (21600 / 21599)) < 100334 / 100000 := by
    norm_num
  exact lt_trans h_mul h_arith

/-- Partitioned correction factor bound for `3 ∣ N`:
    using `v_3(N) ≥ 4` (`val_3_ge_4`), `v_5(N) ≥ 6` (`val_5_ge_6`) when `5 ∣ N`,
    and partition-aware valuation floors for `p ≥ 7`, yielding `C < 100458 / 100000`. -/
@[ualbf_core_theorem]
lemma correction_factor_bound_div_3 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_div_3 : 3 ∣ N) :
    ∏ p ∈ N.primeFactors,
      ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) <
    100458 / 100000 := by
  have h3_mem : 3 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h_div_3, Nat.ne_of_gt h_qpn.1⟩
  have h_split3 :
      ∏ p ∈ N.primeFactors,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) =
      ((3 ^ (N.factorization 3 + 1) : ℚ) / (3 ^ (N.factorization 3 + 1) - 1)) *
      ∏ p ∈ N.primeFactors.erase 3,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) :=
    (Finset.mul_prod_erase N.primeFactors _ h3_mem).symm
  have h3_le :
      ((3 ^ (N.factorization 3 + 1) : ℚ) / (3 ^ (N.factorization 3 + 1) - 1)) ≤
        (3 : ℚ) ^ 5 / ((3 : ℚ) ^ 5 - 1) :=
    correction_factor_le_pow_factor (by decide) (val_3_ge_4 h_qpn h3_mem)
  set S1 := N.primeFactors.erase 3
  have hS1_pos :
      (0 : ℚ) < ∏ p ∈ S1,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) := by
    apply Finset.prod_pos
    intro p hp
    exact correction_factor_pos (Nat.mem_primeFactors.mp (Finset.mem_erase.mp hp).2).1
  have hS1_bound :
      ∏ p ∈ S1,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) <
      ((5 : ℚ) ^ 7 / ((5 : ℚ) ^ 7 - 1)) *
        ((100038 / 100000 : ℚ) * (21600 / 21599)) := by
    by_cases h5_mem : 5 ∈ S1
    · have h5_pf : 5 ∈ N.primeFactors := (Finset.mem_erase.mp h5_mem).2
      have h_split5 :
          ∏ p ∈ S1,
            ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) =
          ((5 ^ (N.factorization 5 + 1) : ℚ) / (5 ^ (N.factorization 5 + 1) - 1)) *
          ∏ p ∈ S1.erase 5,
            ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) :=
        (Finset.mul_prod_erase S1 _ h5_mem).symm
      have h5_le :
          ((5 ^ (N.factorization 5 + 1) : ℚ) / (5 ^ (N.factorization 5 + 1) - 1)) ≤
            (5 : ℚ) ^ 7 / ((5 : ℚ) ^ 7 - 1) :=
        correction_factor_le_pow_factor (by decide) (val_5_ge_6 h_qpn h5_pf)
      have h_ge7 : ∀ p ∈ S1.erase 5, p ≥ 7 := by
        intro p hp
        have hp_ne5 : p ≠ 5 := (Finset.mem_erase.mp hp).1
        have hp_s1 : p ∈ S1 := (Finset.mem_erase.mp hp).2
        have hp_ne3 : p ≠ 3 := (Finset.mem_erase.mp hp_s1).1
        have hp_pf : p ∈ N.primeFactors := (Finset.mem_erase.mp hp_s1).2
        have hp_prime := (Nat.mem_primeFactors.mp hp_pf).1
        have hp_odd := qpn_prime_odd h_qpn hp_pf
        have hp2 := hp_prime.two_le
        have hp_ne2 : p ≠ 2 := by omega
        have hp_ne4 : p ≠ 4 := by intro h4; subst h4; exact absurd hp_prime (by decide)
        have hp_ne6 : p ≠ 6 := by intro h6; subst h6; exact absurd hp_prime (by decide)
        omega
      have h_sub : S1.erase 5 ⊆ N.primeFactors :=
        Finset.Subset.trans (Finset.erase_subset 5 S1) (Finset.erase_subset 3 N.primeFactors)
      have h_rest := correction_factor_ge7_subset_bound_div3 h_qpn h_div_3 (S1.erase 5) h_sub h_ge7
      have h_rest_pos :
          (0 : ℚ) < ∏ p ∈ S1.erase 5,
            ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) := by
        apply Finset.prod_pos
        intro p hp
        exact correction_factor_pos (Nat.mem_primeFactors.mp (h_sub hp)).1
      rw [h_split5]
      exact mul_lt_mul' h5_le h_rest (le_of_lt h_rest_pos) (by positivity)
    · have h_ge7 : ∀ p ∈ S1, p ≥ 7 := by
        intro p hp
        have hp_ne5 : p ≠ 5 := by rintro rfl; exact h5_mem hp
        have hp_ne3 : p ≠ 3 := (Finset.mem_erase.mp hp).1
        have hp_pf : p ∈ N.primeFactors := (Finset.mem_erase.mp hp).2
        have hp_prime := (Nat.mem_primeFactors.mp hp_pf).1
        have hp_odd := qpn_prime_odd h_qpn hp_pf
        have hp2 := hp_prime.two_le
        have hp_ne2 : p ≠ 2 := by omega
        have hp_ne4 : p ≠ 4 := by intro h4; subst h4; exact absurd hp_prime (by decide)
        have hp_ne6 : p ≠ 6 := by intro h6; subst h6; exact absurd hp_prime (by decide)
        omega
      have h_rest := correction_factor_ge7_subset_bound_div3 h_qpn h_div_3 S1
        (Finset.erase_subset 3 N.primeFactors) h_ge7
      have h_one_le : (1 : ℚ) ≤ (5 : ℚ) ^ 7 / ((5 : ℚ) ^ 7 - 1) := by norm_num
      calc ∏ p ∈ S1,
            ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1))
          = 1 * ∏ p ∈ S1,
              ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) := by ring
        _ < ((5 : ℚ) ^ 7 / ((5 : ℚ) ^ 7 - 1)) *
              ((100038 / 100000 : ℚ) * (21600 / 21599)) :=
            mul_lt_mul' h_one_le h_rest (le_of_lt hS1_pos) (by positivity)
  rw [h_split3]
  have h_mul :
      ((3 ^ (N.factorization 3 + 1) : ℚ) / (3 ^ (N.factorization 3 + 1) - 1)) *
        (∏ p ∈ S1,
          ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1))) <
      ((3 : ℚ) ^ 5 / ((3 : ℚ) ^ 5 - 1)) *
        (((5 : ℚ) ^ 7 / ((5 : ℚ) ^ 7 - 1)) *
          ((100038 / 100000 : ℚ) * (21600 / 21599))) :=
    mul_lt_mul' h3_le hS1_bound (le_of_lt hS1_pos) (by positivity)
  have h_arith :
      ((3 : ℚ) ^ 5 / ((3 : ℚ) ^ 5 - 1)) *
        (((5 : ℚ) ^ 7 / ((5 : ℚ) ^ 7 - 1)) *
          ((100038 / 100000 : ℚ) * (21600 / 21599))) < 100458 / 100000 := by
    norm_num
  exact lt_trans h_mul h_arith

/-! ### Totient Geometric Windows (Partitioned) -/

/-- Helper: compare a product of two natural-number fractions against a third
    via pure-kernel `Nat` cross-multiplication, without expanding manifest constants
    or large powers into raw `Expr` literals. -/
private lemma nat_mul_div_lt_nat_div {a b c d e f : ℕ}
    (hb : 0 < b) (hd : 0 < d) (hf : 0 < f)
    (h : (a * c) * f < e * (b * d)) :
    ((a : ℚ) / (b : ℚ)) * ((c : ℚ) / (d : ℚ)) < (e : ℚ) / (f : ℚ) := by
  have hb' : (0 : ℚ) < b := Nat.cast_pos.mpr hb
  have hd' : (0 : ℚ) < d := Nat.cast_pos.mpr hd
  have hf' : (0 : ℚ) < f := Nat.cast_pos.mpr hf
  have hbd : (0 : ℚ) < (b : ℚ) * (d : ℚ) := mul_pos hb' hd'
  have hmul : ((a : ℚ) / (b : ℚ)) * ((c : ℚ) / (d : ℚ)) =
      ((a : ℚ) * (c : ℚ)) / ((b : ℚ) * (d : ℚ)) := by ring
  rw [hmul, div_lt_div_iff₀ hbd hf']
  exact_mod_cast h

/-- Elementary Layer 2 lower bound `2000000 < N` for every quasiperfect number `N`,
    proved directly from `qpn_is_odd_square`, `val_3_ge_4`, `val_5_ge_6`, and
    `qpn_prod_ratio_gt_two` without importing any Layer 3 certificate. -/
private lemma qpn_gt_two_million {N : ℕ} (h_qpn : IsQuasiperfect N) :
    2000000 < N := by
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  have hN_gt1 := qpn_gt_one h_qpn
  have h_gt2 := qpn_prod_ratio_gt_two h_qpn
  have h_ratio_le : ∀ {p a : ℕ}, 2 ≤ a → a ≤ p →
      ((p : ℚ) / ((p : ℚ) - 1)) ≤ ((a : ℚ) / ((a : ℚ) - 1)) := by
    intro p a ha hap
    have ha_q : (2 : ℚ) ≤ (a : ℚ) := by exact_mod_cast ha
    have hap_q : (a : ℚ) ≤ (p : ℚ) := by exact_mod_cast hap
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  by_cases h3 : 3 ∣ N
  · by_cases h5 : 5 ∣ N
    · have h3_mem : 3 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, hN_ne⟩
      have h5_mem : 5 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h5, hN_ne⟩
      have hv3 : 4 ≤ N.factorization 3 := UALBF.QPN.Valuation.val_3_ge_4 h_qpn h3_mem
      have hv5 : 6 ≤ N.factorization 5 := UALBF.QPN.Valuation.val_5_ge_6 h_qpn h5_mem
      have h34 : 3 ^ 4 ∣ N := dvd_trans (Nat.pow_dvd_pow 3 hv3) (Nat.ordProj_dvd N 3)
      have h56 : 5 ^ 6 ∣ N := dvd_trans (Nat.pow_dvd_pow 5 hv5) (Nat.ordProj_dvd N 5)
      have hdvd : 3 ^ 4 * 5 ^ 6 ∣ N :=
        (by decide : Nat.Coprime (3 ^ 4) (5 ^ 6)).mul_dvd_of_dvd_of_dvd h34 h56
      rcases hdvd with ⟨k, hk⟩
      have hk_ne0 : k ≠ 0 := by intro h0; rw [h0, mul_zero] at hk; exact hN_ne hk
      have hk_ne1 : k ≠ 1 := by
        intro h1
        rw [h1, mul_one] at hk
        have hsig := h_qpn.2
        rw [hk] at hsig
        have hval : sigma (3 ^ 4 * 5 ^ 6) = 2363251 := by
          have hsig_eq : sigma (3 ^ 4 * 5 ^ 6) = ArithmeticFunction.sigma 1 (3 ^ 4 * 5 ^ 6) := by
            simp [sigma, ArithmeticFunction.sigma_apply]
          rw [hsig_eq,
            ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
              (by decide : Nat.Coprime (3 ^ 4) (5 ^ 6)),
            ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
            ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 5)]
          norm_num [Finset.sum_range_succ]
        have hprod : 3 ^ 4 * 5 ^ 6 = 1265625 := by norm_num
        rw [hval, hprod] at hsig
        linarith
      have hprod : 3 ^ 4 * 5 ^ 6 = 1265625 := by norm_num
      rw [hprod] at hk
      have hk2 : 2 ≤ k :=
        Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.pos_of_ne_zero hk_ne0) hk_ne1.symm)
      nlinarith
    · have h3_mem : 3 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, hN_ne⟩
      have h_ge7_erase : ∀ p ∈ N.primeFactors.erase 3, 7 ≤ p := by
        intro p hp
        have ⟨hp_ne3, hp_mem⟩ := Finset.mem_erase.mp hp
        have hp_prime := Nat.prime_of_mem_primeFactors hp_mem
        have hp_odd := qpn_prime_odd h_qpn hp_mem
        have hp_ne5 : p ≠ 5 := fun h => h5 (h ▸ Nat.dvd_of_mem_primeFactors hp_mem)
        have hp2 := hp_prime.two_le
        have : p ≠ 2 := by omega
        have : p ≠ 4 := by intro h; subst h; exact absurd hp_prime (by decide)
        have : p ≠ 6 := by intro h; subst h; exact absurd hp_prime (by decide)
        omega
      have h_card : 4 ≤ N.primeFactors.card := by
        by_contra hlt
        have hS_le : (N.primeFactors.erase 3).card ≤ 2 := by
          have := Finset.card_erase_of_mem h3_mem
          omega
        have hsplit : ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) =
            ((3 : ℚ) / 2) * ∏ p ∈ N.primeFactors.erase 3, ((p : ℚ) / ((p : ℚ) - 1)) := by
          rw [← Finset.mul_prod_erase N.primeFactors (fun p => (p : ℚ) / ((p : ℚ) - 1)) h3_mem]
          norm_num
        rw [hsplit] at h_gt2
        set S := N.primeFactors.erase 3
        interval_cases hSc : S.card
        · have h_emp : S = ∅ := Finset.card_eq_zero.mp hSc
          rw [h_emp, Finset.prod_empty] at h_gt2; norm_num at h_gt2
        · obtain ⟨p, hpS⟩ := Finset.card_eq_one.mp hSc
          have hp7 : 7 ≤ p := h_ge7_erase p (by rw [hpS]; simp)
          have hle := h_ratio_le (by decide : 2 ≤ 7) hp7
          rw [hpS, Finset.prod_singleton] at h_gt2
          nlinarith
        · obtain ⟨p, q, hne, hpqS⟩ := Finset.card_eq_two.mp hSc
          have hp7 : 7 ≤ p := h_ge7_erase p (by rw [hpqS]; simp)
          have hq7 : 7 ≤ q := h_ge7_erase q (by rw [hpqS]; simp)
          have hp_memS : p ∈ N.primeFactors.erase 3 := by change p ∈ S; rw [hpqS]; simp
          have hq_memS : q ∈ N.primeFactors.erase 3 := by change q ∈ S; rw [hpqS]; simp
          have hp_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp_memS)
          have hq_pr := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq_memS)
          have hmax11 : 11 ≤ max p q := by
            by_contra hlt11
            have hp_lt : p < 11 := by omega
            have hq_lt : q < 11 := by omega
            have hp_eq : p = 7 := by
              interval_cases p <;> first | rfl | exact absurd hp_pr (by decide)
            have hq_eq : q = 7 := by
              interval_cases q <;> first | rfl | exact absurd hq_pr (by decide)
            omega
          rw [hpqS, Finset.prod_pair hne] at h_gt2
          have hpos_p : (0 : ℚ) ≤ (p : ℚ) / ((p : ℚ) - 1) := by
            have : (7 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp7
            exact div_nonneg (by linarith) (by linarith)
          have hpos_q : (0 : ℚ) ≤ (q : ℚ) / ((q : ℚ) - 1) := by
            have : (7 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq7
            exact div_nonneg (by linarith) (by linarith)
          rcases le_total p q with hpq | hqp
          · have hq11 : 11 ≤ q := by omega
            have h1 := h_ratio_le (by decide : 2 ≤ 7) hp7
            have h2 := h_ratio_le (by decide : 2 ≤ 11) hq11
            nlinarith [mul_le_mul h1 h2 hpos_q (by norm_num : (0 : ℚ) ≤ 7 / (7 - 1))]
          · have hp11 : 11 ≤ p := by omega
            have h1 := h_ratio_le (by decide : 2 ≤ 11) hp11
            have h2 := h_ratio_le (by decide : 2 ≤ 7) hq7
            nlinarith [mul_le_mul h1 h2 hpos_q (by norm_num : (0 : ℚ) ≤ 11 / (11 - 1))]
      have h_ge3 : ∀ p ∈ N.primeFactors, 3 ≤ p := fun p hp => by
        have hp_pr := Nat.prime_of_mem_primeFactors hp
        have hp_odd := qpn_prime_odd h_qpn hp
        have := hp_pr.two_le; omega
      have h_prod_ge : ([3, 7, 11, 13].map (· ^ 2)).prod ≤ ∏ p ∈ N.primeFactors, p ^ 2 := by
        have h_erase_card : 3 ≤ (N.primeFactors.erase 3).card := by
          have := Finset.card_erase_of_mem h3_mem; omega
        have h_erase_prod := UALBF.QPN.AnalyticalLowerBound.finset_prod_sq_ge_of_prime_chain
          (S := N.primeFactors.erase 3) (lb := 7) [7, 11, 13] (by decide)
          (by simpa using h_erase_card)
          (fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp))
          h_ge7_erase
        have hsplit_sq : ∏ p ∈ N.primeFactors, p ^ 2 =
            3 ^ 2 * ∏ p ∈ N.primeFactors.erase 3, p ^ 2 :=
          (Finset.mul_prod_erase N.primeFactors (fun p => p ^ 2) h3_mem).symm
        rw [hsplit_sq]
        simpa [List.map_cons, List.prod_cons] using Nat.mul_le_mul_left (3 ^ 2) h_erase_prod
      have hN_ge := le_trans h_prod_ge (UALBF.QPN.AnalyticalLowerBound.qpn_prod_primeFactors_sq_le h_qpn)
      have hval : 2000000 < ([3, 7, 11, 13].map (· ^ 2)).prod := by decide
      omega
  · have h_ge5 : ∀ p ∈ N.primeFactors, 5 ≤ p := fun p hp => by
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      have hp_odd := qpn_prime_odd h_qpn hp
      have hp_ne3 : p ≠ 3 := fun h => h3 (h ▸ Nat.dvd_of_mem_primeFactors hp)
      have := hp_pr.two_le; omega
    have h_card : 4 ≤ N.primeFactors.card := by
      by_contra hlt
      have hle_pow : ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) ≤
          ((5 : ℚ) / 4) ^ N.primeFactors.card := by
        calc ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1))
            ≤ ∏ _p ∈ N.primeFactors, ((5 : ℚ) / 4) := by
              apply Finset.prod_le_prod
              · intro p hp
                have : (5 : ℚ) ≤ (p : ℚ) := by exact_mod_cast h_ge5 p hp
                exact div_nonneg (by linarith) (by linarith)
              · intro p hp
                have h := h_ratio_le (by decide : 2 ≤ 5) (h_ge5 p hp)
                linarith
          _ = ((5 : ℚ) / 4) ^ N.primeFactors.card := by rw [Finset.prod_const]
      have hpow_le : ((5 : ℚ) / 4) ^ N.primeFactors.card ≤ ((5 : ℚ) / 4) ^ 3 :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have hlt2 : ((5 : ℚ) / 4) ^ 3 < 2 := by norm_num
      linarith
    have h_prod_ge := UALBF.QPN.AnalyticalLowerBound.qpn_prod_sq_ge_of_prime_chain
      h_qpn [5, 7, 11, 13] (by decide) (by simpa using h_card) h_ge5
    have hval : 2000000 < ([5, 7, 11, 13].map (· ^ 2)).prod := by decide
    omega

/-- For QPNs with gcd(N, 15) = 1,
    the Euler ceiling N/φ(N) < EULER_CEILING_NUM / EULER_CEILING_DEN (= 2.0067).

    Chain: σ(N)/N = 2 + 1/N < 2 + 1/10^6,
           C < 100333/100000,
           product < 2.0067. -/
@[ualbf_core_theorem]
theorem qpn_totient_bound {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime : N.gcd 15 = 1) :
  (N : ℚ) / (N.totient : ℚ) < ((UALBF.Manifest.EULER_CEILING_NUM : ℚ) / (UALBF.Manifest.EULER_CEILING_DEN : ℚ)) := by
  have hN_gt1 := qpn_gt_one h_qpn
  have h_decomp := totient_ratio_decomp hN_gt1
  have h_abund := qpn_abundancy_target h_qpn
  have h_corr := correction_factor_bound h_qpn h_coprime
  have hN_pos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr (by omega)
  have hN_gt : (2000000 : ℚ) < (N : ℚ) := by
    exact_mod_cast qpn_gt_two_million h_qpn
  have h_abund_bound : abundancy_index N < (4000001 : ℚ) / 2000000 := by
    rw [h_abund]
    have h_inv : 1 / (N : ℚ) < 1 / (2000000 : ℚ) := by
      rw [div_lt_div_iff₀ hN_pos (by norm_num)]
      linarith
    linarith
  rw [h_decomp]
  calc abundancy_index N * ∏ p ∈ N.primeFactors,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1))
      < ((4000001 : ℚ) / 2000000) * (100333 / 100000) := by
        apply mul_lt_mul h_abund_bound (le_of_lt h_corr) full_correction_factor_pos (by norm_num)
    _ < ((UALBF.Manifest.EULER_CEILING_NUM : ℚ) / (UALBF.Manifest.EULER_CEILING_DEN : ℚ)) := by
        exact_mod_cast nat_mul_div_lt_nat_div
          (a := 4000001) (b := 2000000) (c := 100333) (d := 100000)
          (e := UALBF.Manifest.EULER_CEILING_NUM) (f := UALBF.Manifest.EULER_CEILING_DEN)
          (by decide) (by decide) (by decide) (by decide)

/-- Partitioned Euler ceiling for QPNs with `3 ∤ N ∧ 5 ∣ N`:
    uses `val_5_ge_6` (`correction_factor_bound_div_5_coprime_3`) and
    the mod-6 prime tail bound to prove `N / φ(N) < 20067 / 10000`. -/
@[ualbf_core_theorem]
theorem qpn_totient_bound_div_5_coprime_3 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime_3 : N.gcd 3 = 1) (h_div_5 : 5 ∣ N) :
    (N : ℚ) / (N.totient : ℚ) <
      ((UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM : ℚ) /
        (UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN : ℚ)) := by
  have hN_gt1 := qpn_gt_one h_qpn
  have h_decomp := totient_ratio_decomp hN_gt1
  have h_abund := qpn_abundancy_target h_qpn
  have h_corr := correction_factor_bound_div_5_coprime_3 h_qpn h_coprime_3 h_div_5
  have hN_pos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr (by omega)
  have h_N_ge : (2000000 : ℚ) < (N : ℚ) := by
    exact_mod_cast qpn_gt_two_million h_qpn
  have h_abund_bound : abundancy_index N < (4000001 : ℚ) / 2000000 := by
    rw [h_abund]
    have h_inv : 1 / (N : ℚ) < 1 / (2000000 : ℚ) := by
      rw [div_lt_div_iff₀ hN_pos (by norm_num)]
      linarith
    linarith
  rw [h_decomp]
  calc abundancy_index N * ∏ p ∈ N.primeFactors,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1))
      < ((4000001 : ℚ) / 2000000) * (100334 / 100000) := by
        apply mul_lt_mul h_abund_bound (le_of_lt h_corr) full_correction_factor_pos (by norm_num)
    _ < ((UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM : ℚ) /
          (UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN : ℚ)) := by
        exact_mod_cast nat_mul_div_lt_nat_div
          (a := 4000001) (b := 2000000) (c := 100334) (d := 100000)
          (e := UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM)
          (f := UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN)
          (by decide) (by decide) (by decide) (by decide)

/-- Combined Euler ceiling for all QPNs coprime to 3 (regardless of divisibility by 5). -/
@[ualbf_core_theorem]
theorem qpn_totient_bound_coprime_3 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime_3 : N.gcd 3 = 1) :
    (N : ℚ) / (N.totient : ℚ) <
      ((UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM : ℚ) /
        (UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN : ℚ)) := by
  by_cases h5 : 5 ∣ N
  · exact qpn_totient_bound_div_5_coprime_3 h_qpn h_coprime_3 h5
  · have h_cop5 : N.Coprime 5 := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h5 |>.symm
    have h_cop3 : N.Coprime 3 := h_coprime_3
    have h_cop15 : N.gcd 15 = 1 := (h_cop3.mul_right h_cop5).gcd_eq_one
    have h15 := qpn_totient_bound h_qpn h_cop15
    have h_le : ((UALBF.Manifest.EULER_CEILING_NUM : ℚ) / (UALBF.Manifest.EULER_CEILING_DEN : ℚ)) ≤
        ((UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM : ℚ) /
          (UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN : ℚ)) := by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by decide)) (Nat.cast_pos.mpr (by decide))]
      exact_mod_cast (by decide :
        UALBF.Manifest.EULER_CEILING_NUM * UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN ≤
          UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM * UALBF.Manifest.EULER_CEILING_DEN)
    exact lt_of_lt_of_le h15 h_le

/-- Partitioned Euler ceiling for QPNs with `3 ∣ N`:
    uses `val_3_ge_4`, `val_5_ge_6` (`correction_factor_bound_div_3`), and
    the mod-6 prime tail bound to prove `N / φ(N) < 20092 / 10000`. -/
@[ualbf_core_theorem]
theorem qpn_totient_bound_div_3 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_div_3 : 3 ∣ N) :
    (N : ℚ) / (N.totient : ℚ) <
      ((UALBF.Manifest.EULER_CEILING_DIV_3_NUM : ℚ) /
        (UALBF.Manifest.EULER_CEILING_DIV_3_DEN : ℚ)) := by
  have hN_gt1 := qpn_gt_one h_qpn
  have h_decomp := totient_ratio_decomp hN_gt1
  have h_abund := qpn_abundancy_target h_qpn
  have h_corr := correction_factor_bound_div_3 h_qpn h_div_3
  have hN_pos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr (by omega)
  have h_N_ge : (2000000 : ℚ) < (N : ℚ) := by
    exact_mod_cast qpn_gt_two_million h_qpn
  have h_abund_bound : abundancy_index N < (4000001 : ℚ) / 2000000 := by
    rw [h_abund]
    have h_inv : 1 / (N : ℚ) < 1 / (2000000 : ℚ) := by
      rw [div_lt_div_iff₀ hN_pos (by norm_num)]
      linarith
    linarith
  rw [h_decomp]
  calc abundancy_index N * ∏ p ∈ N.primeFactors,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1))
      < ((4000001 : ℚ) / 2000000) * (100458 / 100000) := by
        apply mul_lt_mul h_abund_bound (le_of_lt h_corr) full_correction_factor_pos (by norm_num)
    _ < ((UALBF.Manifest.EULER_CEILING_DIV_3_NUM : ℚ) /
          (UALBF.Manifest.EULER_CEILING_DIV_3_DEN : ℚ)) := by
        exact_mod_cast nat_mul_div_lt_nat_div
          (a := 4000001) (b := 2000000) (c := 100458) (d := 100000)
          (e := UALBF.Manifest.EULER_CEILING_DIV_3_NUM)
          (f := UALBF.Manifest.EULER_CEILING_DIV_3_DEN)
          (by decide) (by decide) (by decide) (by decide)

/-- Unconditional Euler ceiling for any QPN `N`: `N / φ(N) < EULER_CEILING_DIV_3_NUM / EULER_CEILING_DIV_3_DEN`. -/
@[ualbf_core_theorem]
theorem qpn_totient_bound_unconditional {N : ℕ} (h_qpn : IsQuasiperfect N) :
    (N : ℚ) / (N.totient : ℚ) <
      ((UALBF.Manifest.EULER_CEILING_DIV_3_NUM : ℚ) /
        (UALBF.Manifest.EULER_CEILING_DIV_3_DEN : ℚ)) := by
  by_cases h3 : 3 ∣ N
  · exact qpn_totient_bound_div_3 h_qpn h3
  · have h_cop3 : N.gcd 3 = 1 :=
      ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h3).symm.gcd_eq_one
    have hc3 := qpn_totient_bound_coprime_3 h_qpn h_cop3
    have h_le :
        ((UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM : ℚ) /
          (UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN : ℚ)) ≤
        ((UALBF.Manifest.EULER_CEILING_DIV_3_NUM : ℚ) /
          (UALBF.Manifest.EULER_CEILING_DIV_3_DEN : ℚ)) := by
      rw [div_le_div_iff₀ (Nat.cast_pos.mpr (by decide)) (Nat.cast_pos.mpr (by decide))]
      exact_mod_cast (by decide :
        UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM * UALBF.Manifest.EULER_CEILING_DIV_3_DEN ≤
          UALBF.Manifest.EULER_CEILING_DIV_3_NUM * UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN)
    exact lt_of_lt_of_le hc3 h_le

/-! ### Layer 2 Sub-Partition Euler Ceilings (`33 ∣ N`, `gcd(N, 105) = 1`, `3 ∤ N ∧ 19 ∣ N`) -/

/-- Helper: unconditional abundancy upper bound `abundancy_index N < 2 + 1 / 2000000`. -/
private lemma qpn_abundancy_lt_two_plus_inv_million {N : ℕ} (h_qpn : IsQuasiperfect N) :
    abundancy_index N < (4000001 : ℚ) / 2000000 := by
  have hN_gt1 := qpn_gt_one h_qpn
  have hN_pos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr (by omega)
  have h_N_ge : (2000000 : ℚ) < (N : ℚ) := by
    exact_mod_cast qpn_gt_two_million h_qpn
  rw [qpn_abundancy_target h_qpn]
  have h_inv : 1 / (N : ℚ) < 1 / (2000000 : ℚ) := by
    rw [div_lt_div_iff₀ hN_pos (by norm_num)]
    linarith
  linarith

/-- Helper: primes in `N.primeFactors` excluding `{3, 5}` satisfy `p ≥ 7`. -/
private lemma prime_ge7_of_not_3_not_5 {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp_pf : p ∈ N.primeFactors) (hp3 : p ≠ 3) (hp5 : p ≠ 5) : p ≥ 7 := by
  have hp_prime := (Nat.mem_primeFactors.mp hp_pf).1
  have hp_odd := qpn_prime_odd h_qpn hp_pf
  have hp2 := hp_prime.two_le
  have hp_ne2 : p ≠ 2 := by omega
  have hp_ne4 : p ≠ 4 := by intro h4; subst h4; exact absurd hp_prime (by decide)
  have hp_ne6 : p ≠ 6 := by intro h6; subst h6; exact absurd hp_prime (by decide)
  omega

/-- Helper: primes in `N.primeFactors` excluding `{3, 5, 7}` satisfy `p ≥ 11`. -/
private lemma prime_ge11_of_not_3_5_7 {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp_pf : p ∈ N.primeFactors) (hp3 : p ≠ 3) (hp5 : p ≠ 5) (hp7 : p ≠ 7) : p ≥ 11 := by
  have hp_prime := (Nat.mem_primeFactors.mp hp_pf).1
  have hp_ge7 := prime_ge7_of_not_3_not_5 h_qpn hp_pf hp3 hp5
  have hp_ne8 : p ≠ 8 := by intro h; subst h; exact absurd hp_prime (by decide)
  have hp_ne9 : p ≠ 9 := by intro h; subst h; exact absurd hp_prime (by decide)
  have hp_ne10 : p ≠ 10 := by intro h; subst h; exact absurd hp_prime (by decide)
  omega

/-- Correction factor bound for `33 ∣ N` at `T = 61`:
    uses `val_3_ge_6_of_div_33` (`v_3(N) ≥ 6`) and `val_5_ge_6` when `5 ∣ N`. -/
lemma correction_factor_bound_div_33_t61 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h33 : 33 ∣ N) :
    ∏ p ∈ N.primeFactors,
      ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) <
    1000898 / (10 : ℚ) ^ 6 := by
  have h3 : 3 ∣ N := dvd_trans (by decide : 3 ∣ 33) h33
  have h3_mem : 3 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h3, Nat.ne_of_gt h_qpn.1⟩
  have h_split3 :
      ∏ p ∈ N.primeFactors,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) =
      ((3 ^ (N.factorization 3 + 1) : ℚ) / (3 ^ (N.factorization 3 + 1) - 1)) *
      ∏ p ∈ N.primeFactors.erase 3,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) :=
    (Finset.mul_prod_erase N.primeFactors _ h3_mem).symm
  have h3_le :
      ((3 ^ (N.factorization 3 + 1) : ℚ) / (3 ^ (N.factorization 3 + 1) - 1)) ≤
        (3 : ℚ) ^ 7 / ((3 : ℚ) ^ 7 - 1) :=
    correction_factor_le_pow_factor (by decide) (val_3_ge_6_of_div_33 h_qpn h33)
  set S1 := N.primeFactors.erase 3
  have hS1_pos :
      (0 : ℚ) < ∏ p ∈ S1,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) := by
    apply Finset.prod_pos
    intro p hp
    exact correction_factor_pos (Nat.mem_primeFactors.mp (Finset.mem_erase.mp hp).2).1
  have hS1_bound :
      ∏ p ∈ S1,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) <
      ((5 : ℚ) ^ 7 / ((5 : ℚ) ^ 7 - 1)) *
        ((100038 / 100000 : ℚ) * (21600 / 21599)) := by
    by_cases h5_mem : 5 ∈ S1
    · have h5_pf : 5 ∈ N.primeFactors := (Finset.mem_erase.mp h5_mem).2
      have h_split5 :
          ∏ p ∈ S1,
            ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) =
          ((5 ^ (N.factorization 5 + 1) : ℚ) / (5 ^ (N.factorization 5 + 1) - 1)) *
          ∏ p ∈ S1.erase 5,
            ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) :=
        (Finset.mul_prod_erase S1 _ h5_mem).symm
      have h5_le :
          ((5 ^ (N.factorization 5 + 1) : ℚ) / (5 ^ (N.factorization 5 + 1) - 1)) ≤
            (5 : ℚ) ^ 7 / ((5 : ℚ) ^ 7 - 1) :=
        correction_factor_le_pow_factor (by decide) (val_5_ge_6 h_qpn h5_pf)
      have h_sub : S1.erase 5 ⊆ N.primeFactors :=
        Finset.Subset.trans (Finset.erase_subset 5 S1) (Finset.erase_subset 3 N.primeFactors)
      have h_ge7 : ∀ p ∈ S1.erase 5, p ≥ 7 := fun p hp =>
        prime_ge7_of_not_3_not_5 h_qpn (h_sub hp)
          (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1 (Finset.mem_erase.mp hp).1
      have h_rest := correction_factor_ge7_subset_bound_div3 h_qpn h3 (S1.erase 5) h_sub h_ge7
      have h_rest_pos :
          (0 : ℚ) < ∏ p ∈ S1.erase 5,
            ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) := by
        apply Finset.prod_pos
        intro p hp
        exact correction_factor_pos (Nat.mem_primeFactors.mp (h_sub hp)).1
      rw [h_split5]
      exact mul_lt_mul' h5_le h_rest (le_of_lt h_rest_pos) (by positivity)
    · have h_ge7 : ∀ p ∈ S1, p ≥ 7 := fun p hp =>
        prime_ge7_of_not_3_not_5 h_qpn (Finset.mem_erase.mp hp).2
          (Finset.mem_erase.mp hp).1 (by rintro rfl; exact h5_mem hp)
      have h_rest := correction_factor_ge7_subset_bound_div3 h_qpn h3 S1
        (Finset.erase_subset 3 N.primeFactors) h_ge7
      have h_one_le : (1 : ℚ) ≤ (5 : ℚ) ^ 7 / ((5 : ℚ) ^ 7 - 1) := by norm_num
      calc ∏ p ∈ S1,
            ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1))
          = 1 * ∏ p ∈ S1,
              ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) := by ring
        _ < ((5 : ℚ) ^ 7 / ((5 : ℚ) ^ 7 - 1)) *
              ((100038 / 100000 : ℚ) * (21600 / 21599)) :=
            mul_lt_mul' h_one_le h_rest (le_of_lt hS1_pos) (by positivity)
  rw [h_split3]
  have h_mul := mul_lt_mul' h3_le hS1_bound (le_of_lt hS1_pos) (by positivity)
  exact lt_trans h_mul (by norm_num)

/-- Sub-partition Euler ceiling for `33 ∣ N` at `T = 61`: `N / φ(N) < 20018 / 10000`. -/
@[ualbf_core_theorem]
theorem qpn_totient_bound_div_33_t61 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h33 : 33 ∣ N) :
    (N : ℚ) / (N.totient : ℚ) < 20018 / 10000 := by
  have h_decomp := totient_ratio_decomp (qpn_gt_one h_qpn)
  have h_abund := qpn_abundancy_lt_two_plus_inv_million h_qpn
  have h_corr := correction_factor_bound_div_33_t61 h_qpn h33
  rw [h_decomp]
  calc abundancy_index N * ∏ p ∈ N.primeFactors,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1))
      < ((4000001 : ℚ) / 2000000) * (1000898 / (10 : ℚ) ^ 6) :=
        mul_lt_mul h_abund (le_of_lt h_corr) full_correction_factor_pos (by norm_num)
    _ < 20018 / 10000 := by
        exact_mod_cast nat_mul_div_lt_nat_div
          (a := 4000001) (b := 2000000) (c := 1000898) (d := 10 ^ 6)
          (e := 20018) (f := 10000)
          (by decide) (by decide) (by decide) (by decide)

/-- Correction factor bound for `33 ∣ N` at `T = 251`:
    uses `val_3_ge_6_of_div_33` (`v_3(N) ≥ 6`), and splits on `5 ∣ N`:
    when `5 ∣ N`, `val_11_ge_6_of_div_5` upgrades `v_11(N) ≥ 6`, yielding `C < 1000850 / 10^6`. -/
lemma correction_factor_bound_div_33 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h33 : 33 ∣ N) :
    ∏ p ∈ N.primeFactors,
      ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) <
    1000850 / (10 : ℚ) ^ 6 := by
  have h3 : 3 ∣ N := dvd_trans (by decide : 3 ∣ 33) h33
  have h11 : 11 ∣ N := dvd_trans (by decide : 11 ∣ 33) h33
  have h3_mem : 3 ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide, h3, Nat.ne_of_gt h_qpn.1⟩
  have h_split3 :
      ∏ p ∈ N.primeFactors,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) =
      ((3 ^ (N.factorization 3 + 1) : ℚ) / (3 ^ (N.factorization 3 + 1) - 1)) *
      ∏ p ∈ N.primeFactors.erase 3,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) :=
    (Finset.mul_prod_erase N.primeFactors _ h3_mem).symm
  have h3_le :
      ((3 ^ (N.factorization 3 + 1) : ℚ) / (3 ^ (N.factorization 3 + 1) - 1)) ≤
        (3 : ℚ) ^ 7 / ((3 : ℚ) ^ 7 - 1) :=
    correction_factor_le_pow_factor (by decide) (val_3_ge_6_of_div_33 h_qpn h33)
  set S1 := N.primeFactors.erase 3
  have hS1_pos :
      (0 : ℚ) < ∏ p ∈ S1,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) := by
    apply Finset.prod_pos
    intro p hp
    exact correction_factor_pos (Nat.mem_primeFactors.mp (Finset.mem_erase.mp hp).2).1
  have h_t251_eq :
      (6 * (6 * (((251 - 1) / 6 : ℕ) : ℚ)) ^ 2) /
        (6 * (6 * (((251 - 1) / 6 : ℕ) : ℚ)) ^ 2 - 1) =
        (363096 / 363095 : ℚ) := by norm_num
  have hS1_bound :
      ∏ p ∈ S1,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) <
      1000392 / (10 : ℚ) ^ 6 := by
    by_cases h5_mem : 5 ∈ S1
    · have h5_pf : 5 ∈ N.primeFactors := (Finset.mem_erase.mp h5_mem).2
      have h5 : 5 ∣ N := (Nat.mem_primeFactors.mp h5_pf).2.1
      have h_split5 :
          ∏ p ∈ S1,
            ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) =
          ((5 ^ (N.factorization 5 + 1) : ℚ) / (5 ^ (N.factorization 5 + 1) - 1)) *
          ∏ p ∈ S1.erase 5,
            ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) :=
        (Finset.mul_prod_erase S1 _ h5_mem).symm
      have h5_le :
          ((5 ^ (N.factorization 5 + 1) : ℚ) / (5 ^ (N.factorization 5 + 1) - 1)) ≤
            (5 : ℚ) ^ 7 / ((5 : ℚ) ^ 7 - 1) :=
        correction_factor_le_pow_factor (by decide) (val_5_ge_6 h_qpn h5_pf)
      have h11_mem : 11 ∈ S1.erase 5 := by
        rw [Finset.mem_erase, Finset.mem_erase]
        exact ⟨by decide, by decide, Nat.mem_primeFactors.mpr ⟨by decide, h11, Nat.ne_of_gt h_qpn.1⟩⟩
      have h_split11 :
          ∏ p ∈ S1.erase 5,
            ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) =
          ((11 ^ (N.factorization 11 + 1) : ℚ) / (11 ^ (N.factorization 11 + 1) - 1)) *
          ∏ p ∈ (S1.erase 5).erase 11,
            ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) :=
        (Finset.mul_prod_erase (S1.erase 5) _ h11_mem).symm
      have h11_le :
          ((11 ^ (N.factorization 11 + 1) : ℚ) / (11 ^ (N.factorization 11 + 1) - 1)) ≤
            (11 : ℚ) ^ 7 / ((11 : ℚ) ^ 7 - 1) :=
        correction_factor_le_pow_factor (by decide) (val_11_ge_6_of_div_5 h_qpn h5 h11)
      set S2 := (S1.erase 5).erase 11
      have hS2_sub : S2 ⊆ N.primeFactors :=
        Finset.Subset.trans (Finset.erase_subset 11 _)
          (Finset.Subset.trans (Finset.erase_subset 5 _) (Finset.erase_subset 3 _))
      have hS2_ge7 : ∀ p ∈ S2, p ≥ 7 := fun p hp =>
        prime_ge7_of_not_3_not_5 h_qpn (hS2_sub hp)
          (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).1
          (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
      -- Bound S2 by splitting at T = 251; since 11 ∉ S2, head ⊆ fullSet.erase 11.
      have h_head_no11 :
          ∏ p ∈ S2.filter (fun p => p ≤ 251),
            ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) <
          (10003824 / (10 : ℚ) ^ 7) / headFactor true 11 := by
        have h_prime : ∀ p ∈ S2, Nat.Prime p := fun p hp => (Nat.mem_primeFactors.mp (hS2_sub hp)).1
        have h_le_hf :
            ∏ p ∈ S2.filter (fun p => p ≤ 251),
              ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) ≤
            ∏ p ∈ S2.filter (fun p => p ≤ 251), headFactor true p := by
          apply Finset.prod_le_prod
          · intro p hp; exact le_of_lt (correction_factor_pos (h_prime p (Finset.mem_filter.mp hp).1))
          · intro p hp
            have hpS := (Finset.mem_filter.mp hp).1
            exact correction_factor_le_pow_factor (h_prime p hpS)
              (qpn_head_exp_floor_div3 h_qpn h3 (hS2_sub hpS))
        set fullSet := Finset.filter (fun p => Nat.Prime p) (Finset.Icc 7 251)
        have h11_full : 11 ∈ fullSet := by
          rw [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨by decide, by decide⟩
        have h_sub_no11 : S2.filter (fun p => p ≤ 251) ⊆ fullSet.erase 11 := by
          intro p hp
          rw [Finset.mem_filter] at hp
          rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc]
          exact ⟨(Finset.mem_erase.mp hp.1).1, ⟨hS2_ge7 p hp.1, hp.2⟩, h_prime p hp.1⟩
        have h_le_no11 :
            ∏ p ∈ S2.filter (fun p => p ≤ 251), headFactor true p ≤
            ∏ p ∈ fullSet.erase 11, headFactor true p := by
          have h_eq : ∏ p ∈ fullSet.erase 11, headFactor true p =
              (∏ p ∈ fullSet.erase 11 \ S2.filter (fun p => p ≤ 251), headFactor true p) *
              (∏ p ∈ S2.filter (fun p => p ≤ 251), headFactor true p) :=
            (Finset.prod_sdiff h_sub_no11).symm
          have h_sdiff_ge1 : (1 : ℚ) ≤ ∏ p ∈ fullSet.erase 11 \ S2.filter (fun p => p ≤ 251),
              headFactor true p := by
            have h1 : (1 : ℚ) = ∏ _p ∈ fullSet.erase 11 \ S2.filter (fun p => p ≤ 251), (1 : ℚ) :=
              (Finset.prod_const_one).symm
            rw [h1]
            apply Finset.prod_le_prod
            · intro _ _; norm_num
            · intro p hp
              exact headFactor_ge_one true
                (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp hp).1).2).2
          have h_pos : (0 : ℚ) < ∏ p ∈ S2.filter (fun p => p ≤ 251), headFactor true p :=
            Finset.prod_pos (fun p hp => headFactor_pos true (h_prime p (Finset.mem_filter.mp hp).1))
          calc ∏ p ∈ S2.filter (fun p => p ≤ 251), headFactor true p
              = 1 * ∏ p ∈ S2.filter (fun p => p ≤ 251), headFactor true p := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right h_sdiff_ge1 (le_of_lt h_pos)
            _ = ∏ p ∈ fullSet.erase 11, headFactor true p := h_eq.symm
        have h_full_split :
            ∏ p ∈ fullSet, headFactor true p =
              headFactor true 11 * ∏ p ∈ fullSet.erase 11, headFactor true p :=
          (Finset.mul_prod_erase fullSet _ h11_full).symm
        have h11_hf_pos : (0 : ℚ) < headFactor true 11 := headFactor_pos true (by decide)
        have h_no11_lt :
            ∏ p ∈ fullSet.erase 11, headFactor true p <
              (10003824 / (10 : ℚ) ^ 7) / headFactor true 11 := by
          rw [lt_div_iff₀ h11_hf_pos, mul_comm, ← h_full_split]
          exact head_product_bound_div3_7_251
        exact lt_of_le_of_lt (le_trans h_le_hf h_le_no11) h_no11_lt
      have h_tail_S2 :
          ∏ p ∈ S2.filter (fun p => ¬ p ≤ 251),
            ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) ≤
          363096 / 363095 := by
        have h_prime : ∀ p ∈ S2, Nat.Prime p := fun p hp => (Nat.mem_primeFactors.mp (hS2_sub hp)).1
        have h_le_cube :
            ∏ p ∈ S2.filter (fun p => ¬ p ≤ 251),
              ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) ≤
            ∏ p ∈ S2.filter (fun p => ¬ p ≤ 251), ((p : ℚ) ^ 3 / ((p : ℚ) ^ 3 - 1)) := by
          apply Finset.prod_le_prod
          · intro p hp; exact le_of_lt (correction_factor_pos (h_prime p (Finset.mem_filter.mp hp).1))
          · intro p hp
            have hpS := (Finset.mem_filter.mp hp).1
            exact correction_factor_le_cube_factor (hS2_ge7 p hpS)
              (qpn_factorization_ge_two h_qpn (hS2_sub hpS))
        have h_tb := tail_correction_bound_generic 251 (by decide)
          (S2.filter (fun p => ¬ p ≤ 251))
          (fun p hp => by have := (Finset.mem_filter.mp hp).2; omega)
          (fun p hp => h_prime p (Finset.mem_filter.mp hp).1)
        rw [h_t251_eq] at h_tb
        exact le_trans h_le_cube h_tb
      have hS2_split :
          ∏ p ∈ S2, ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) =
          (∏ p ∈ S2.filter (fun p => p ≤ 251),
            ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1))) *
          (∏ p ∈ S2.filter (fun p => ¬ p ≤ 251),
            ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1))) := by
        rw [← Finset.prod_filter_mul_prod_filter_not S2 (fun p => p ≤ 251)]
      have hS2_tail_pos :
          (0 : ℚ) < ∏ p ∈ S2.filter (fun p => ¬ p ≤ 251),
            ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) :=
        Finset.prod_pos (fun p hp =>
          correction_factor_pos (Nat.mem_primeFactors.mp (hS2_sub (Finset.mem_filter.mp hp).1)).1)
      have hS2_pos :
          (0 : ℚ) < ∏ p ∈ S2,
            ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) :=
        Finset.prod_pos (fun p hp => correction_factor_pos (Nat.mem_primeFactors.mp (hS2_sub hp)).1)
      have hS2_bound :
          ∏ p ∈ S2, ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) <
            ((10003824 / (10 : ℚ) ^ 7) / headFactor true 11) * (363096 / 363095) := by
        rw [hS2_split]
        exact mul_lt_mul h_head_no11 h_tail_S2 hS2_tail_pos
          (div_nonneg (by norm_num) (le_of_lt (headFactor_pos true (by decide))))
      have h_rest5_pos :
          (0 : ℚ) < ∏ p ∈ S1.erase 5,
            ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) :=
        Finset.prod_pos (fun p hp =>
          correction_factor_pos (Nat.mem_primeFactors.mp
            (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).2).1)
      have h_rest5_bound :
          ∏ p ∈ S1.erase 5,
            ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) <
          ((11 : ℚ) ^ 7 / ((11 : ℚ) ^ 7 - 1)) *
            (((10003824 / (10 : ℚ) ^ 7) / headFactor true 11) * (363096 / 363095)) := by
        rw [h_split11]
        exact mul_lt_mul' h11_le hS2_bound (le_of_lt hS2_pos) (by positivity)
      rw [h_split5]
      have h_mul5 := mul_lt_mul' h5_le h_rest5_bound (le_of_lt h_rest5_pos) (by positivity)
      exact lt_trans h_mul5 (by norm_num [headFactor, headExpFloor])
    · have h_ge7 : ∀ p ∈ S1, p ≥ 7 := fun p hp =>
        prime_ge7_of_not_3_not_5 h_qpn (Finset.mem_erase.mp hp).2
          (Finset.mem_erase.mp hp).1 (by rintro rfl; exact h5_mem hp)
      have h_rest := correction_factor_subset_bound_gen h_qpn S1
        (Finset.erase_subset 3 N.primeFactors) 7 251 (by decide) (by decide) h_ge7 true
        (10003824 / (10 : ℚ) ^ 7) (by norm_num)
        (fun _p hp => qpn_head_exp_floor_div3 h_qpn h3 (Finset.mem_erase.mp hp).2)
        head_product_bound_div3_7_251
      rw [h_t251_eq] at h_rest
      exact lt_trans h_rest (by norm_num)
  rw [h_split3]
  have h_mul := mul_lt_mul' h3_le hS1_bound (le_of_lt hS1_pos) (by positivity)
  exact lt_trans h_mul (by norm_num)

/-- Sub-partition Euler ceiling for `33 ∣ N` at `T = 251`:
    `N / φ(N) < EULER_CEILING_DIV_33_NUM / EULER_CEILING_DIV_33_DEN (= 200171 / 100000)`. -/
@[ualbf_core_theorem]
theorem qpn_totient_bound_div_33 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h33 : 33 ∣ N) :
    (N : ℚ) / (N.totient : ℚ) <
      ((UALBF.Manifest.EULER_CEILING_DIV_33_NUM : ℚ) /
        (UALBF.Manifest.EULER_CEILING_DIV_33_DEN : ℚ)) := by
  have h_decomp := totient_ratio_decomp (qpn_gt_one h_qpn)
  have h_abund := qpn_abundancy_lt_two_plus_inv_million h_qpn
  have h_corr := correction_factor_bound_div_33 h_qpn h33
  rw [h_decomp]
  calc abundancy_index N * ∏ p ∈ N.primeFactors,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1))
      < ((4000001 : ℚ) / 2000000) * (1000850 / (10 : ℚ) ^ 6) :=
        mul_lt_mul h_abund (le_of_lt h_corr) full_correction_factor_pos (by norm_num)
    _ < ((UALBF.Manifest.EULER_CEILING_DIV_33_NUM : ℚ) /
          (UALBF.Manifest.EULER_CEILING_DIV_33_DEN : ℚ)) := by
        exact_mod_cast nat_mul_div_lt_nat_div
          (a := 4000001) (b := 2000000) (c := 1000850) (d := 10 ^ 6)
          (e := UALBF.Manifest.EULER_CEILING_DIV_33_NUM)
          (f := UALBF.Manifest.EULER_CEILING_DIV_33_DEN)
          (by decide) (by decide) (by decide) (by decide)

/-- Sub-partition Euler ceiling for `gcd(N, 105) = 1` at `T = 61`: `N / φ(N) < 200080 / 100000`. -/
@[ualbf_core_theorem]
theorem qpn_totient_bound_coprime_105_t61 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h105 : N.gcd 105 = 1) :
    (N : ℚ) / (N.totient : ℚ) < 200080 / 100000 := by
  have h_ge11 := UALBF.QPN.PrasadSunitha.qpn_coprime_105_primes_ge_11 h_qpn h105
  have h_sub := correction_factor_subset_bound_gen h_qpn N.primeFactors (Finset.Subset.refl _)
    11 (60 + 1) (by decide) (by decide) h_ge11 false (100035017 / 100000000) (by norm_num)
    (fun _p hp => qpn_head_exp_floor_coprime3 h_qpn hp) head_product_bound_coprime3_ge11_61
  have h_eq :
      (6 * (6 * ((((60 + 1) - 1) / 6 : ℕ) : ℚ)) ^ 2) /
        (6 * (6 * ((((60 + 1) - 1) / 6 : ℕ) : ℚ)) ^ 2 - 1) =
        (21600 / 21599 : ℚ) := by norm_num
  rw [h_eq] at h_sub
  have h_corr :
      ∏ p ∈ N.primeFactors,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) <
      1000397 / (10 : ℚ) ^ 6 := lt_trans h_sub (by norm_num)
  have h_decomp := totient_ratio_decomp (qpn_gt_one h_qpn)
  have h_abund := qpn_abundancy_lt_two_plus_inv_million h_qpn
  rw [h_decomp]
  calc abundancy_index N * ∏ p ∈ N.primeFactors,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1))
      < ((4000001 : ℚ) / 2000000) * (1000397 / (10 : ℚ) ^ 6) :=
        mul_lt_mul h_abund (le_of_lt h_corr) full_correction_factor_pos (by norm_num)
    _ < 200080 / 100000 := by
        exact_mod_cast nat_mul_div_lt_nat_div
          (a := 4000001) (b := 2000000) (c := 1000397) (d := 10 ^ 6)
          (e := 200080) (f := 100000)
          (by decide) (by decide) (by decide) (by decide)

/-- Sub-partition Euler ceiling for `gcd(N, 105) = 1` at `T = 251`:
    `N / φ(N) < EULER_CEILING_COPRIME_105_NUM / EULER_CEILING_COPRIME_105_DEN (= 200074 / 100000)`. -/
@[ualbf_core_theorem]
theorem qpn_totient_bound_coprime_105 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h105 : N.gcd 105 = 1) :
    (N : ℚ) / (N.totient : ℚ) <
      ((UALBF.Manifest.EULER_CEILING_COPRIME_105_NUM : ℚ) /
        (UALBF.Manifest.EULER_CEILING_COPRIME_105_DEN : ℚ)) := by
  have h_ge11 := UALBF.QPN.PrasadSunitha.qpn_coprime_105_primes_ge_11 h_qpn h105
  have h_sub := correction_factor_subset_bound_gen h_qpn N.primeFactors (Finset.Subset.refl _)
    11 251 (by decide) (by decide) h_ge11 false (100036385 / 100000000) (by norm_num)
    (fun _p hp => qpn_head_exp_floor_coprime3 h_qpn hp) head_product_bound_coprime3_11_251
  have h_eq :
      (6 * (6 * (((251 - 1) / 6 : ℕ) : ℚ)) ^ 2) /
        (6 * (6 * (((251 - 1) / 6 : ℕ) : ℚ)) ^ 2 - 1) =
        (363096 / 363095 : ℚ) := by norm_num
  rw [h_eq] at h_sub
  have h_corr :
      ∏ p ∈ N.primeFactors,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) <
      1000367 / (10 : ℚ) ^ 6 := lt_trans h_sub (by norm_num)
  have h_decomp := totient_ratio_decomp (qpn_gt_one h_qpn)
  have h_abund := qpn_abundancy_lt_two_plus_inv_million h_qpn
  rw [h_decomp]
  calc abundancy_index N * ∏ p ∈ N.primeFactors,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1))
      < ((4000001 : ℚ) / 2000000) * (1000367 / (10 : ℚ) ^ 6) :=
        mul_lt_mul h_abund (le_of_lt h_corr) full_correction_factor_pos (by norm_num)
    _ < ((UALBF.Manifest.EULER_CEILING_COPRIME_105_NUM : ℚ) /
          (UALBF.Manifest.EULER_CEILING_COPRIME_105_DEN : ℚ)) := by
        exact_mod_cast nat_mul_div_lt_nat_div
          (a := 4000001) (b := 2000000) (c := 1000367) (d := 10 ^ 6)
          (e := UALBF.Manifest.EULER_CEILING_COPRIME_105_NUM)
          (f := UALBF.Manifest.EULER_CEILING_COPRIME_105_DEN)
          (by decide) (by decide) (by decide) (by decide)

/-- Shared correction-factor helper for `3 ∤ N ∧ 19 ∣ N`: peels optional `p = 5` (`v_5 ≥ 6`)
    and optional `p = 7` (`v_7 ≥ 4` via `val_7_ge_4_of_div_19`), leaving `p ≥ 11`. -/
private lemma correction_factor_bound_coprime_3_div_19_gen {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime_3 : N.gcd 3 = 1) (h19 : 19 ∣ N)
    (T : ℕ) (hT : T ≥ 60 + 1) (headBound : ℚ) (h_hb : 0 ≤ headBound)
    (h_head_cap :
      ∏ p ∈ Finset.filter (fun p => Nat.Prime p) (Finset.Icc 11 T),
        headFactor false p < headBound) :
    ∏ p ∈ N.primeFactors,
      ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) <
    ((5 : ℚ) ^ 7 / ((5 : ℚ) ^ 7 - 1)) *
      (((7 : ℚ) ^ 5 / ((7 : ℚ) ^ 5 - 1)) *
        (headBound *
          ((6 * (6 * (((T - 1) / 6 : ℕ) : ℚ)) ^ 2) /
            (6 * (6 * (((T - 1) / 6 : ℕ) : ℚ)) ^ 2 - 1)))) := by
  have hnot3 : ∀ p ∈ N.primeFactors, p ≠ 3 := by
    intro p hp hpeq
    subst hpeq
    have h3_gcd : 3 ∣ N.gcd 3 := Nat.dvd_gcd (Nat.mem_primeFactors.mp hp).2.1 (dvd_refl 3)
    rw [h_coprime_3] at h3_gcd
    omega
  have h_peel7 : ∀ (S : Finset ℕ), S ⊆ N.primeFactors → (∀ p ∈ S, p ≠ 5) →
      ∏ p ∈ S, ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) <
      ((7 : ℚ) ^ 5 / ((7 : ℚ) ^ 5 - 1)) *
        (headBound *
          ((6 * (6 * (((T - 1) / 6 : ℕ) : ℚ)) ^ 2) /
            (6 * (6 * (((T - 1) / 6 : ℕ) : ℚ)) ^ 2 - 1))) := by
    intro S hS_sub hS_ne5
    by_cases h7_mem : 7 ∈ S
    · have h7_pf : 7 ∈ N.primeFactors := hS_sub h7_mem
      have h7_dvd : 7 ∣ N := (Nat.mem_primeFactors.mp h7_pf).2.1
      have h_split7 :
          ∏ p ∈ S, ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) =
          ((7 ^ (N.factorization 7 + 1) : ℚ) / (7 ^ (N.factorization 7 + 1) - 1)) *
          ∏ p ∈ S.erase 7,
            ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) :=
        (Finset.mul_prod_erase S _ h7_mem).symm
      have h7_le :
          ((7 ^ (N.factorization 7 + 1) : ℚ) / (7 ^ (N.factorization 7 + 1) - 1)) ≤
            (7 : ℚ) ^ 5 / ((7 : ℚ) ^ 5 - 1) :=
        correction_factor_le_pow_factor (by decide) (val_7_ge_4_of_div_19 h_qpn h7_dvd h19)
      have h_sub7 : S.erase 7 ⊆ N.primeFactors := Finset.Subset.trans (Finset.erase_subset 7 S) hS_sub
      have h_ge11 : ∀ p ∈ S.erase 7, p ≥ 11 := fun p hp =>
        prime_ge11_of_not_3_5_7 h_qpn (h_sub7 hp)
          (hnot3 p (h_sub7 hp)) (hS_ne5 p (Finset.mem_erase.mp hp).2) (Finset.mem_erase.mp hp).1
      have h_rest := correction_factor_subset_bound_gen h_qpn (S.erase 7) h_sub7
        11 T (by decide) hT h_ge11 false headBound h_hb
        (fun _p hp => qpn_head_exp_floor_coprime3 h_qpn (h_sub7 hp)) h_head_cap
      have h_rest_pos :
          (0 : ℚ) < ∏ p ∈ S.erase 7,
            ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) :=
        Finset.prod_pos (fun p hp => correction_factor_pos (Nat.mem_primeFactors.mp (h_sub7 hp)).1)
      rw [h_split7]
      exact mul_lt_mul' h7_le h_rest (le_of_lt h_rest_pos) (by positivity)
    · have h_ge11 : ∀ p ∈ S, p ≥ 11 := fun p hp =>
        prime_ge11_of_not_3_5_7 h_qpn (hS_sub hp)
          (hnot3 p (hS_sub hp)) (hS_ne5 p hp) (by rintro rfl; exact h7_mem hp)
      have h_rest := correction_factor_subset_bound_gen h_qpn S hS_sub
        11 T (by decide) hT h_ge11 false headBound h_hb
        (fun _p hp => qpn_head_exp_floor_coprime3 h_qpn (hS_sub hp)) h_head_cap
      have hS_pos :
          (0 : ℚ) < ∏ p ∈ S,
            ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) :=
        Finset.prod_pos (fun p hp => correction_factor_pos (Nat.mem_primeFactors.mp (hS_sub hp)).1)
      have h_one_le : (1 : ℚ) ≤ (7 : ℚ) ^ 5 / ((7 : ℚ) ^ 5 - 1) := by norm_num
      calc ∏ p ∈ S, ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1))
          = 1 * ∏ p ∈ S, ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) := by ring
        _ < _ := mul_lt_mul' h_one_le h_rest (le_of_lt hS_pos) (by positivity)
  by_cases h5_mem : 5 ∈ N.primeFactors
  · have h_split5 :
        ∏ p ∈ N.primeFactors,
          ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) =
        ((5 ^ (N.factorization 5 + 1) : ℚ) / (5 ^ (N.factorization 5 + 1) - 1)) *
        ∏ p ∈ N.primeFactors.erase 5,
          ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) :=
      (Finset.mul_prod_erase N.primeFactors _ h5_mem).symm
    have h5_le :
        ((5 ^ (N.factorization 5 + 1) : ℚ) / (5 ^ (N.factorization 5 + 1) - 1)) ≤
          (5 : ℚ) ^ 7 / ((5 : ℚ) ^ 7 - 1) :=
      correction_factor_le_pow_factor (by decide) (val_5_ge_6 h_qpn h5_mem)
    have h_rest := h_peel7 (N.primeFactors.erase 5) (Finset.erase_subset 5 N.primeFactors)
      (fun _p hp => (Finset.mem_erase.mp hp).1)
    have h_rest_pos :
        (0 : ℚ) < ∏ p ∈ N.primeFactors.erase 5,
          ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) :=
      Finset.prod_pos (fun p hp =>
        correction_factor_pos (Nat.mem_primeFactors.mp (Finset.mem_erase.mp hp).2).1)
    rw [h_split5]
    exact mul_lt_mul' h5_le h_rest (le_of_lt h_rest_pos) (by positivity)
  · have h_rest := h_peel7 N.primeFactors (Finset.Subset.refl _) (fun p hp h5 => h5_mem (h5 ▸ hp))
    have h_one_le : (1 : ℚ) ≤ (5 : ℚ) ^ 7 / ((5 : ℚ) ^ 7 - 1) := by norm_num
    calc ∏ p ∈ N.primeFactors,
          ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1))
        = 1 * ∏ p ∈ N.primeFactors,
            ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) := by ring
      _ < _ := mul_lt_mul' h_one_le h_rest (le_of_lt full_correction_factor_pos) (by positivity)

/-- Sub-partition Euler ceiling for `3 ∤ N ∧ 19 ∣ N` at `T = 61`: `N / φ(N) < 200094 / 100000`. -/
@[ualbf_core_theorem]
theorem qpn_totient_bound_coprime_3_div_19_t61 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime_3 : N.gcd 3 = 1) (h19 : 19 ∣ N) :
    (N : ℚ) / (N.totient : ℚ) < 200094 / 100000 := by
  have h_sub := correction_factor_bound_coprime_3_div_19_gen h_qpn h_coprime_3 h19
    (60 + 1) (by decide) (100035017 / 100000000) (by norm_num) head_product_bound_coprime3_ge11_61
  have h_eq :
      (6 * (6 * ((((60 + 1) - 1) / 6 : ℕ) : ℚ)) ^ 2) /
        (6 * (6 * ((((60 + 1) - 1) / 6 : ℕ) : ℚ)) ^ 2 - 1) =
        (21600 / 21599 : ℚ) := by norm_num
  rw [h_eq] at h_sub
  have h_corr :
      ∏ p ∈ N.primeFactors,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) <
      1000469 / (10 : ℚ) ^ 6 := lt_trans h_sub (by norm_num)
  have h_decomp := totient_ratio_decomp (qpn_gt_one h_qpn)
  have h_abund := qpn_abundancy_lt_two_plus_inv_million h_qpn
  rw [h_decomp]
  calc abundancy_index N * ∏ p ∈ N.primeFactors,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1))
      < ((4000001 : ℚ) / 2000000) * (1000469 / (10 : ℚ) ^ 6) :=
        mul_lt_mul h_abund (le_of_lt h_corr) full_correction_factor_pos (by norm_num)
    _ < 200094 / 100000 := by
        exact_mod_cast nat_mul_div_lt_nat_div
          (a := 4000001) (b := 2000000) (c := 1000469) (d := 10 ^ 6)
          (e := 200094) (f := 100000)
          (by decide) (by decide) (by decide) (by decide)

/-- Sub-partition Euler ceiling for `3 ∤ N ∧ 19 ∣ N` at `T = 251`:
    `N / φ(N) < EULER_CEILING_COPRIME_3_DIV_19_NUM / EULER_CEILING_COPRIME_3_DIV_19_DEN (= 200088 / 100000)`. -/
@[ualbf_core_theorem]
theorem qpn_totient_bound_coprime_3_div_19 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_coprime_3 : N.gcd 3 = 1) (h19 : 19 ∣ N) :
    (N : ℚ) / (N.totient : ℚ) <
      ((UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_NUM : ℚ) /
        (UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_DEN : ℚ)) := by
  have h_sub := correction_factor_bound_coprime_3_div_19_gen h_qpn h_coprime_3 h19
    251 (by decide) (100036385 / 100000000) (by norm_num) head_product_bound_coprime3_11_251
  have h_eq :
      (6 * (6 * (((251 - 1) / 6 : ℕ) : ℚ)) ^ 2) /
        (6 * (6 * (((251 - 1) / 6 : ℕ) : ℚ)) ^ 2 - 1) =
        (363096 / 363095 : ℚ) := by norm_num
  rw [h_eq] at h_sub
  have h_corr :
      ∏ p ∈ N.primeFactors,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) <
      10004390 / (10 : ℚ) ^ 7 := lt_trans h_sub (by norm_num)
  have h_decomp := totient_ratio_decomp (qpn_gt_one h_qpn)
  have h_abund := qpn_abundancy_lt_two_plus_inv_million h_qpn
  rw [h_decomp]
  calc abundancy_index N * ∏ p ∈ N.primeFactors,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1))
      < ((4000001 : ℚ) / 2000000) * (10004390 / (10 : ℚ) ^ 7) :=
        mul_lt_mul h_abund (le_of_lt h_corr) full_correction_factor_pos (by norm_num)
    _ < ((UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_NUM : ℚ) /
          (UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_DEN : ℚ)) := by
        exact_mod_cast nat_mul_div_lt_nat_div
          (a := 4000001) (b := 2000000) (c := 10004390) (d := 10 ^ 7)
          (e := UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_NUM)
          (f := UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_DEN)
          (by decide) (by decide) (by decide) (by decide)

/-- Monotonicity of partial Euler products: for any subset `S ⊆ N.primeFactors`
    of `N > 1`, `∏ p ∈ S, p / (p - 1) ≤ N / φ(N)`. -/
@[ualbf_core_theorem]
theorem prefix_euler_prod_le_totient_ratio {N : ℕ} (hN : N > 1)
    {S : Finset ℕ} (hS : S ⊆ N.primeFactors) :
    (∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1))) ≤ (N : ℚ) / (N.totient : ℚ) := by
  have hT_pos : (0 : ℚ) < (N.totient : ℚ) :=
    Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have hT_ne_zero : (N.totient : ℚ) ≠ 0 := ne_of_gt hT_pos
  have h_full : (N : ℚ) / (N.totient : ℚ) =
      ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := by
    have h_id := Nat.totient_mul_prod_primeFactors N
    have h_cast_pred : (↑(∏ p ∈ N.primeFactors, (p - 1)) : ℚ) =
        (∏ p ∈ N.primeFactors, ((p : ℚ) - 1)) := by
      rw [Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro p hp
      have hp_ge : 1 ≤ p := by have := (Nat.mem_primeFactors.mp hp).1.two_le; omega
      rw [Nat.cast_sub hp_ge, Nat.cast_one]
    have h_cast_id : (↑(N.totient * ∏ p ∈ N.primeFactors, p) : ℚ) =
        (↑(N * ∏ p ∈ N.primeFactors, (p - 1)) : ℚ) := by exact_mod_cast h_id
    rw [Nat.cast_mul, Nat.cast_prod] at h_cast_id
    rw [Nat.cast_mul, h_cast_pred] at h_cast_id
    have h_prod_pred_ne : (∏ p ∈ N.primeFactors, ((p : ℚ) - 1)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro p hp
      have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
      linarith
    rw [Finset.prod_div_distrib, div_eq_div_iff hT_ne_zero h_prod_pred_ne]
    linarith [h_cast_id]
  rw [h_full, ← Finset.prod_sdiff hS]
  have h_sdiff_ge1 : (1 : ℚ) ≤ ∏ p ∈ N.primeFactors \ S, ((p : ℚ) / ((p : ℚ) - 1)) := by
    have h1 : (1 : ℚ) = ∏ _p ∈ N.primeFactors \ S, (1 : ℚ) := (Finset.prod_const_one).symm
    rw [h1]
    apply Finset.prod_le_prod
    · intro _ _; norm_num
    · intro p hp
      have hp_pf := (Finset.mem_sdiff.mp hp).1
      have hp_ge2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Nat.mem_primeFactors.mp hp_pf).1.two_le
      rw [le_div_iff₀ (by linarith)]
      linarith
  have hS_pos : (0 : ℚ) < ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) := by
    apply Finset.prod_pos
    intro p hp
    have hp_ge2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Nat.mem_primeFactors.mp (hS hp)).1.two_le
    exact div_pos (by linarith) (by linarith)
  calc ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1))
      = 1 * ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) := by ring
    _ ≤ (∏ p ∈ N.primeFactors \ S, ((p : ℚ) / ((p : ℚ) - 1))) *
        ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) :=
      mul_le_mul_of_nonneg_right h_sdiff_ge1 (le_of_lt hS_pos)

/-! ### Starvation Pruning -/

/-- The i-th odd prime (0-indexed: 3, 5, 7, 11, ...), defined as `Nat.nth Nat.Prime (i + 1)`. -/
noncomputable def oddPrime (i : ℕ) : ℕ :=
  Nat.nth Nat.Prime (i + 1)

/-- Exact mathematical static upper bound for the abundancy index of any odd integer
    with at most `k` distinct odd prime factors: `∏_{i < k} p_i / (p_i - 1)`,
    where `p_0 < p_1 < ...` are the odd primes `3, 5, 7, 11, ...`. -/
noncomputable def static_suffix_bound (k : ℕ) : ℚ :=
  ∏ i ∈ Finset.range k, ((oddPrime i : ℚ) / ((oddPrime i : ℚ) - 1))

/-- Offset-indexed static upper bound for the abundancy index of any odd integer
    whose prime factors are all at least `oddPrime offset` and has at most `k`
    distinct prime factors: `∏_{i < k} p_{offset + i} / (p_{offset + i} - 1)`. -/
noncomputable def static_suffix_bound_from (offset k : ℕ) : ℚ :=
  ∏ i ∈ Finset.range k, ((oddPrime (offset + i) : ℚ) / ((oddPrime (offset + i) : ℚ) - 1))

private lemma oddPrime_prime (i : ℕ) : (oddPrime i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOf_prime (i + 1)

private lemma oddPrime_strictMono : StrictMono oddPrime := by
  intro a b hab
  exact Nat.nth_strictMono Nat.infinite_setOf_prime (Nat.add_lt_add_right hab 1)

private lemma nth_prime_zero : Nat.nth Nat.Prime 0 = 2 := by
  have h0 : Nat.Prime (Nat.nth Nat.Prime 0) :=
    Nat.nth_mem_of_infinite Nat.infinite_setOf_prime 0
  have hle : Nat.nth Nat.Prime 0 ≤ 2 := by
    have hc : Nat.nth Nat.Prime (Nat.count Nat.Prime 2) = 2 := Nat.nth_count Nat.prime_two
    have hcount : Nat.count Nat.Prime 2 = 0 := by decide
    rw [hcount] at hc
    exact le_of_eq hc
  exact le_antisymm hle h0.two_le

private lemma oddPrime_ge_three (i : ℕ) : 3 ≤ oddPrime i := by
  have hgt : Nat.nth Nat.Prime 0 < oddPrime i :=
    Nat.nth_strictMono Nat.infinite_setOf_prime (Nat.succ_pos i)
  rw [nth_prime_zero] at hgt
  omega

private lemma euler_factor_ge_one {p : ℕ} (hp : p.Prime) :
    (1 : ℚ) ≤ (p : ℚ) / ((p : ℚ) - 1) := by
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.two_le
  rw [le_div_iff₀ (by linarith)]
  linarith

private lemma euler_factor_pos {p : ℕ} (hp : p.Prime) :
    (0 : ℚ) < (p : ℚ) / ((p : ℚ) - 1) := by
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.two_le
  exact div_pos (by linarith) (by linarith)

/-- For any positive integer `N`, `abundancy_index N ≤ ∏ p ∈ N.primeFactors, p / (p - 1)`. -/
theorem abundancy_index_le_euler_prod {N : ℕ} (hN : N > 0) :
    abundancy_index N ≤ ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := by
  by_cases h1 : N = 1
  · subst h1
    simp [abundancy_index, sigma]
  · have hN_gt1 : N > 1 := by omega
    have h_decomp := totient_ratio_decomp hN_gt1
    have h_tot_eq : (N : ℚ) / (N.totient : ℚ) =
        ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := by
      have hT_pos : (0 : ℚ) < (N.totient : ℚ) :=
        Nat.cast_pos.mpr (Nat.totient_pos.mpr hN)
      have hT_ne : (N.totient : ℚ) ≠ 0 := ne_of_gt hT_pos
      have h_id := Nat.totient_mul_prod_primeFactors N
      have h_cast_pred : (↑(∏ p ∈ N.primeFactors, (p - 1)) : ℚ) =
          ∏ p ∈ N.primeFactors, ((p : ℚ) - 1) := by
        rw [Nat.cast_prod]
        apply Finset.prod_congr rfl
        intro p hp
        have hp_ge : 1 ≤ p := (Nat.mem_primeFactors.mp hp).1.one_le
        rw [Nat.cast_sub hp_ge, Nat.cast_one]
      have h_id_q : (N.totient : ℚ) * (∏ p ∈ N.primeFactors, (p : ℚ)) =
          (N : ℚ) * (∏ p ∈ N.primeFactors, ((p : ℚ) - 1)) := by
        have h_cast : (↑(N.totient * ∏ p ∈ N.primeFactors, p) : ℚ) =
            (↑(N * ∏ p ∈ N.primeFactors, (p - 1)) : ℚ) := by exact_mod_cast h_id
        rw [Nat.cast_mul, Nat.cast_prod, Nat.cast_mul, h_cast_pred] at h_cast
        exact h_cast
      have h_prod_pred_ne : (∏ p ∈ N.primeFactors, ((p : ℚ) - 1)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro p hp
        have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.two_le
        linarith
      rw [Finset.prod_div_distrib, div_eq_div_iff hT_ne h_prod_pred_ne]
      linarith [h_id_q]
    have h_corr_ge1 : (1 : ℚ) ≤ ∏ p ∈ N.primeFactors,
        ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) := by
      have h_one : (1 : ℚ) = ∏ _p ∈ N.primeFactors, (1 : ℚ) := Finset.prod_const_one.symm
      rw [h_one]
      apply Finset.prod_le_prod
      · intro _ _; norm_num
      · intro p hp
        have hp_prime := (Nat.mem_primeFactors.mp hp).1
        have hp_ge2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_prime.two_le
        have h_pow_gt1 : (1 : ℚ) < (p : ℚ) ^ (N.factorization p + 1) := by
          calc (1 : ℚ) < (p : ℚ) := by linarith
            _ = (p : ℚ) ^ 1 := (pow_one _).symm
            _ ≤ (p : ℚ) ^ (N.factorization p + 1) :=
              pow_le_pow_right₀ (by linarith) (by omega)
        rw [le_div_iff₀ (by linarith)]
        linarith
    have h_abund_nonneg : (0 : ℚ) ≤ abundancy_index N := by
      unfold abundancy_index
      positivity
    calc abundancy_index N
        = abundancy_index N * 1 := (mul_one _).symm
      _ ≤ abundancy_index N * ∏ p ∈ N.primeFactors,
            ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) :=
          mul_le_mul_of_nonneg_left h_corr_ge1 h_abund_nonneg
      _ = (N : ℚ) / (N.totient : ℚ) := h_decomp.symm
      _ = ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := h_tot_eq

/-- Every quasiperfect number `N` satisfies strict Euler-product abundancy:
    `2 < ∏ p ∈ N.primeFactors, p / (p - 1)`. -/
theorem qpn_two_lt_euler_prod {N : ℕ} (h_qpn : IsQuasiperfect N) :
    (2 : ℚ) < ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := by
  have hN_pos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr h_qpn.1
  have h_inv_pos : (0 : ℚ) < 1 / (N : ℚ) := div_pos one_pos hN_pos
  calc (2 : ℚ)
      < 2 + 1 / (N : ℚ) := by linarith
    _ = abundancy_index N := (qpn_abundancy_target h_qpn).symm
    _ ≤ ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) :=
        abundancy_index_le_euler_prod h_qpn.1

/-- For any strictly increasing list `ps` of odd primes, the `i`-th element is at least
    the `i`-th odd prime `oddPrime i`. -/
private lemma oddPrime_le_getElem_of_strictly_sorted (ps : List ℕ)
    (h_sorted : ps.Pairwise (· < ·))
    (h_prime : ∀ p ∈ ps, p.Prime)
    (h_ge3 : ∀ p ∈ ps, 3 ≤ p) :
    ∀ i (hi : i < ps.length), oddPrime i ≤ ps[i] := by
  intro i
  induction i with
  | zero =>
    intro hi
    have h_mem : ps[0] ∈ ps := List.getElem_mem hi
    have h3 : 3 ≤ ps[0] := h_ge3 _ h_mem
    have h_odd0 : oddPrime 0 = 3 := by
      unfold oddPrime
      have hcount : Nat.count Nat.Prime 3 = 1 := by
        decide
      have hc := Nat.nth_count (show Nat.Prime 3 by decide)
      rw [hcount] at hc
      exact hc
    omega
  | succ j ih =>
    intro hi
    have hj : j < ps.length := Nat.lt_of_succ_lt hi
    have h_prev : oddPrime j ≤ ps[j] := ih hj
    have h_lt : ps[j] < ps[j + 1] := List.pairwise_iff_getElem.mp h_sorted j (j + 1) hj hi (Nat.lt_succ_self j)
    have h_gt : Nat.nth Nat.Prime (j + 1) < ps[j + 1] := lt_of_le_of_lt h_prev h_lt
    have h_p : (ps[j + 1]).Prime := h_prime _ (List.getElem_mem hi)
    have h_eq : Nat.nth Nat.Prime (Nat.count Nat.Prime ps[j + 1]) = ps[j + 1] :=
      Nat.nth_count h_p
    rw [← h_eq] at h_gt
    have h_idx_lt : j + 1 < Nat.count Nat.Prime ps[j + 1] :=
      (Nat.nth_strictMono Nat.infinite_setOf_prime).lt_iff_lt.mp h_gt
    have h_idx_le : j + 2 ≤ Nat.count Nat.Prime ps[j + 1] := h_idx_lt
    unfold oddPrime
    calc Nat.nth Nat.Prime (j + 1 + 1)
        ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime ps[j + 1]) :=
          (Nat.nth_strictMono Nat.infinite_setOf_prime).monotone h_idx_le
      _ = ps[j + 1] := h_eq

/-- Soundness of the static suffix abundancy bound:
    for every positive odd integer `N_R` with at most `k` distinct odd prime factors,
    `abundancy_index N_R ≤ static_suffix_bound k`. -/
theorem static_suffix_bound_sound (N_R : ℕ) (k : ℕ)
    (h_pos : N_R > 0)
    (h_odd : Odd N_R)
    (h_card : N_R.primeFactors.card ≤ k) :
    abundancy_index N_R ≤ static_suffix_bound k := by
  let ps := N_R.primeFactors.sort (· ≤ ·)
  have h_len : ps.length = N_R.primeFactors.card := Finset.length_sort (· ≤ ·)
  have h_nodup : ps.Nodup := Finset.sort_nodup N_R.primeFactors (· ≤ ·)
  have h_le_sorted : ps.Pairwise (· ≤ ·) := Finset.pairwise_sort N_R.primeFactors (· ≤ ·)
  have h_lt_sorted : ps.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at h_le_sorted ⊢
    intro i j hi hj hij
    have hle := h_le_sorted i j hi hj hij
    have hne : ps[i] ≠ ps[j] := by
      intro heq
      have hfin : (⟨i, hi⟩ : Fin ps.length) = ⟨j, hj⟩ :=
        List.nodup_iff_injective_getElem.mp h_nodup heq
      have : i = j := congrArg Fin.val hfin
      omega
    omega
  have h_prime_ps : ∀ p ∈ ps, p.Prime := by
    intro p hp
    have hp_mem : p ∈ N_R.primeFactors := (Finset.mem_sort (· ≤ ·)).mp hp
    exact (Nat.mem_primeFactors.mp hp_mem).1
  have h_ge3_ps : ∀ p ∈ ps, 3 ≤ p := by
    intro p hp
    have hp_mem : p ∈ N_R.primeFactors := (Finset.mem_sort (· ≤ ·)).mp hp
    have hp_prime := (Nat.mem_primeFactors.mp hp_mem).1
    have hp_dvd := (Nat.mem_primeFactors.mp hp_mem).2.1
    have hp_ne2 : p ≠ 2 := by
      intro h2
      subst h2
      rcases h_odd with ⟨m, hm⟩
      rcases hp_dvd with ⟨q, hq⟩
      omega
    have := hp_prime.two_le
    omega
  have h_dom := oddPrime_le_getElem_of_strictly_sorted ps h_lt_sorted h_prime_ps h_ge3_ps
  -- Rewrite Finset product as product over Finset.range ps.length via bijection i ↦ ps[i]
  have h_prod_eq : ∏ p ∈ N_R.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) =
      ∏ i ∈ Finset.range ps.length,
        ((ps.getD i 3 : ℚ) / ((ps.getD i 3 : ℚ) - 1)) := by
    symm
    refine Finset.prod_bij (fun i hi => ps[i]'(Finset.mem_range.mp hi)) ?_ ?_ ?_ ?_
    · intro i hi
      exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (Finset.mem_range.mp hi))
    · intro i hi j hj hij
      have hfin : (⟨i, Finset.mem_range.mp hi⟩ : Fin ps.length) =
          ⟨j, Finset.mem_range.mp hj⟩ :=
        List.nodup_iff_injective_getElem.mp h_nodup hij
      exact congrArg Fin.val hfin
    · intro p hp
      have hp_ps : p ∈ ps := (Finset.mem_sort (· ≤ ·)).mpr hp
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp_ps
      exact ⟨i, Finset.mem_range.mpr hi, rfl⟩
    · intro i hi
      have hi' : i < ps.length := Finset.mem_range.mp hi
      rw [List.getD_eq_getElem _ _ hi']
  -- Each factor ps[i] / (ps[i] - 1) ≤ oddPrime i / (oddPrime i - 1)
  have h_le_len : ∏ i ∈ Finset.range ps.length,
        ((ps.getD i 3 : ℚ) / ((ps.getD i 3 : ℚ) - 1)) ≤
      ∏ i ∈ Finset.range ps.length,
        ((oddPrime i : ℚ) / ((oddPrime i : ℚ) - 1)) := by
    apply Finset.prod_le_prod
    · intro i hi
      have hi' : i < ps.length := Finset.mem_range.mp hi
      rw [List.getD_eq_getElem _ _ hi']
      exact le_of_lt (euler_factor_pos (h_prime_ps _ (List.getElem_mem hi')))
    · intro i hi
      have hi' : i < ps.length := Finset.mem_range.mp hi
      rw [List.getD_eq_getElem _ _ hi']
      have h_op3 : (1 : ℚ) < (oddPrime i : ℚ) := by
        have := oddPrime_ge_three i
        exact_mod_cast (show 1 < oddPrime i by omega)
      have h_le : (oddPrime i : ℚ) ≤ (ps[i] : ℚ) := by exact_mod_cast h_dom i hi'
      exact div_pred_antitone h_op3 h_le
  -- Extend product from Finset.range ps.length to Finset.range k since extra factors ≥ 1
  have h_sub : Finset.range ps.length ⊆ Finset.range k := by
    intro i hi
    rw [Finset.mem_range] at hi ⊢
    omega
  have h_ext : ∏ i ∈ Finset.range ps.length, ((oddPrime i : ℚ) / ((oddPrime i : ℚ) - 1)) ≤
      ∏ i ∈ Finset.range k, ((oddPrime i : ℚ) / ((oddPrime i : ℚ) - 1)) := by
    have h_split := (Finset.prod_sdiff h_sub
      (f := fun i => (oddPrime i : ℚ) / ((oddPrime i : ℚ) - 1))).symm
    have h_sdiff_ge1 : (1 : ℚ) ≤ ∏ i ∈ Finset.range k \ Finset.range ps.length,
        ((oddPrime i : ℚ) / ((oddPrime i : ℚ) - 1)) := by
      have h1 : (1 : ℚ) = ∏ _i ∈ Finset.range k \ Finset.range ps.length, (1 : ℚ) :=
        Finset.prod_const_one.symm
      conv_lhs => rw [h1]
      apply Finset.prod_le_prod
      · intro _ _; norm_num
      · intro i _; exact euler_factor_ge_one (oddPrime_prime i)
    have h_pos_prod : (0 : ℚ) ≤ ∏ i ∈ Finset.range ps.length,
        ((oddPrime i : ℚ) / ((oddPrime i : ℚ) - 1)) := by
      apply Finset.prod_nonneg
      intro i _
      exact le_of_lt (euler_factor_pos (oddPrime_prime i))
    calc ∏ i ∈ Finset.range ps.length, ((oddPrime i : ℚ) / ((oddPrime i : ℚ) - 1))
        = 1 * ∏ i ∈ Finset.range ps.length, ((oddPrime i : ℚ) / ((oddPrime i : ℚ) - 1)) := by ring
      _ ≤ (∏ i ∈ Finset.range k \ Finset.range ps.length,
            ((oddPrime i : ℚ) / ((oddPrime i : ℚ) - 1))) *
          ∏ i ∈ Finset.range ps.length, ((oddPrime i : ℚ) / ((oddPrime i : ℚ) - 1)) :=
          mul_le_mul_of_nonneg_right h_sdiff_ge1 h_pos_prod
      _ = ∏ i ∈ Finset.range k, ((oddPrime i : ℚ) / ((oddPrime i : ℚ) - 1)) := h_split.symm
  unfold static_suffix_bound
  calc abundancy_index N_R
      ≤ ∏ p ∈ N_R.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := abundancy_index_le_euler_prod h_pos
    _ = ∏ i ∈ Finset.range ps.length,
          ((ps.getD i 3 : ℚ) / ((ps.getD i 3 : ℚ) - 1)) := h_prod_eq
    _ ≤ ∏ i ∈ Finset.range ps.length,
          ((oddPrime i : ℚ) / ((oddPrime i : ℚ) - 1)) := h_le_len
    _ ≤ ∏ i ∈ Finset.range k, ((oddPrime i : ℚ) / ((oddPrime i : ℚ) - 1)) := h_ext

/-- For any strictly increasing list `ps` of primes all at least `oddPrime offset`,
    the `i`-th element is at least `oddPrime (offset + i)`. -/
private lemma oddPrime_from_le_getElem_of_strictly_sorted (offset : ℕ) (ps : List ℕ)
    (h_sorted : ps.Pairwise (· < ·))
    (h_prime : ∀ p ∈ ps, p.Prime)
    (h_ge_offset : ∀ p ∈ ps, oddPrime offset ≤ p) :
    ∀ i (hi : i < ps.length), oddPrime (offset + i) ≤ ps[i] := by
  intro i
  induction i with
  | zero =>
    intro hi
    have h_mem : ps[0] ∈ ps := List.getElem_mem hi
    simpa using h_ge_offset _ h_mem
  | succ j ih =>
    intro hi
    have hj : j < ps.length := Nat.lt_of_succ_lt hi
    have h_prev : oddPrime (offset + j) ≤ ps[j] := ih hj
    have h_lt : ps[j] < ps[j + 1] :=
      List.pairwise_iff_getElem.mp h_sorted j (j + 1) hj hi (Nat.lt_succ_self j)
    have h_gt : Nat.nth Nat.Prime (offset + j + 1) < ps[j + 1] := lt_of_le_of_lt h_prev h_lt
    have h_p : (ps[j + 1]).Prime := h_prime _ (List.getElem_mem hi)
    have h_eq : Nat.nth Nat.Prime (Nat.count Nat.Prime ps[j + 1]) = ps[j + 1] :=
      Nat.nth_count h_p
    rw [← h_eq] at h_gt
    have h_idx_lt : offset + j + 1 < Nat.count Nat.Prime ps[j + 1] :=
      (Nat.nth_strictMono Nat.infinite_setOf_prime).lt_iff_lt.mp h_gt
    have h_idx_le : offset + (j + 1) + 1 ≤ Nat.count Nat.Prime ps[j + 1] := by omega
    unfold oddPrime
    calc Nat.nth Nat.Prime (offset + (j + 1) + 1)
        ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime ps[j + 1]) :=
          (Nat.nth_strictMono Nat.infinite_setOf_prime).monotone h_idx_le
      _ = ps[j + 1] := h_eq

/-- Soundness of the offset-indexed static suffix abundancy bound:
    for every positive odd integer `N_R` whose prime factors are all at least `oddPrime offset`
    and with at most `k` distinct prime factors, `abundancy_index N_R ≤ static_suffix_bound_from offset k`. -/
theorem static_suffix_bound_from_sound (N_R offset k : ℕ)
    (h_pos : N_R > 0)
    (_h_odd : Odd N_R)
    (h_ge : ∀ q ∈ N_R.primeFactors, oddPrime offset ≤ q)
    (h_card : N_R.primeFactors.card ≤ k) :
    abundancy_index N_R ≤ static_suffix_bound_from offset k := by
  let ps := N_R.primeFactors.sort (· ≤ ·)
  have h_len : ps.length = N_R.primeFactors.card := Finset.length_sort (· ≤ ·)
  have h_nodup : ps.Nodup := Finset.sort_nodup N_R.primeFactors (· ≤ ·)
  have h_le_sorted : ps.Pairwise (· ≤ ·) := Finset.pairwise_sort N_R.primeFactors (· ≤ ·)
  have h_lt_sorted : ps.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at h_le_sorted ⊢
    intro i j hi hj hij
    have hle := h_le_sorted i j hi hj hij
    have hne : ps[i] ≠ ps[j] := by
      intro heq
      have hfin : (⟨i, hi⟩ : Fin ps.length) = ⟨j, hj⟩ :=
        List.nodup_iff_injective_getElem.mp h_nodup heq
      have : i = j := congrArg Fin.val hfin
      omega
    omega
  have h_prime_ps : ∀ p ∈ ps, p.Prime := by
    intro p hp
    have hp_mem : p ∈ N_R.primeFactors := (Finset.mem_sort (· ≤ ·)).mp hp
    exact (Nat.mem_primeFactors.mp hp_mem).1
  have h_ge_ps : ∀ p ∈ ps, oddPrime offset ≤ p := by
    intro p hp
    have hp_mem : p ∈ N_R.primeFactors := (Finset.mem_sort (· ≤ ·)).mp hp
    exact h_ge p hp_mem
  have h_dom :=
    oddPrime_from_le_getElem_of_strictly_sorted offset ps h_lt_sorted h_prime_ps h_ge_ps
  have h_prod_eq : ∏ p ∈ N_R.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) =
      ∏ i ∈ Finset.range ps.length,
        ((ps.getD i 3 : ℚ) / ((ps.getD i 3 : ℚ) - 1)) := by
    symm
    refine Finset.prod_bij (fun i hi => ps[i]'(Finset.mem_range.mp hi)) ?_ ?_ ?_ ?_
    · intro i hi
      exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem (Finset.mem_range.mp hi))
    · intro i hi j hj hij
      have hfin : (⟨i, Finset.mem_range.mp hi⟩ : Fin ps.length) =
          ⟨j, Finset.mem_range.mp hj⟩ :=
        List.nodup_iff_injective_getElem.mp h_nodup hij
      exact congrArg Fin.val hfin
    · intro p hp
      have hp_ps : p ∈ ps := (Finset.mem_sort (· ≤ ·)).mpr hp
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp_ps
      exact ⟨i, Finset.mem_range.mpr hi, rfl⟩
    · intro i hi
      have hi' : i < ps.length := Finset.mem_range.mp hi
      rw [List.getD_eq_getElem _ _ hi']
  have h_le_len : ∏ i ∈ Finset.range ps.length,
        ((ps.getD i 3 : ℚ) / ((ps.getD i 3 : ℚ) - 1)) ≤
      ∏ i ∈ Finset.range ps.length,
        ((oddPrime (offset + i) : ℚ) / ((oddPrime (offset + i) : ℚ) - 1)) := by
    apply Finset.prod_le_prod
    · intro i hi
      have hi' : i < ps.length := Finset.mem_range.mp hi
      rw [List.getD_eq_getElem _ _ hi']
      exact le_of_lt (euler_factor_pos (h_prime_ps _ (List.getElem_mem hi')))
    · intro i hi
      have hi' : i < ps.length := Finset.mem_range.mp hi
      rw [List.getD_eq_getElem _ _ hi']
      have h_op3 : (1 : ℚ) < (oddPrime (offset + i) : ℚ) := by
        have := oddPrime_ge_three (offset + i)
        exact_mod_cast (show 1 < oddPrime (offset + i) by omega)
      have h_le : (oddPrime (offset + i) : ℚ) ≤ (ps[i] : ℚ) := by exact_mod_cast h_dom i hi'
      exact div_pred_antitone h_op3 h_le
  have h_sub : Finset.range ps.length ⊆ Finset.range k := by
    intro i hi
    rw [Finset.mem_range] at hi ⊢
    omega
  have h_ext : ∏ i ∈ Finset.range ps.length,
        ((oddPrime (offset + i) : ℚ) / ((oddPrime (offset + i) : ℚ) - 1)) ≤
      ∏ i ∈ Finset.range k,
        ((oddPrime (offset + i) : ℚ) / ((oddPrime (offset + i) : ℚ) - 1)) := by
    have h_split := (Finset.prod_sdiff h_sub
      (f := fun i => (oddPrime (offset + i) : ℚ) / ((oddPrime (offset + i) : ℚ) - 1))).symm
    have h_sdiff_ge1 : (1 : ℚ) ≤ ∏ i ∈ Finset.range k \ Finset.range ps.length,
        ((oddPrime (offset + i) : ℚ) / ((oddPrime (offset + i) : ℚ) - 1)) := by
      have h1 : (1 : ℚ) = ∏ _i ∈ Finset.range k \ Finset.range ps.length, (1 : ℚ) :=
        Finset.prod_const_one.symm
      conv_lhs => rw [h1]
      apply Finset.prod_le_prod
      · intro _ _; norm_num
      · intro i _; exact euler_factor_ge_one (oddPrime_prime (offset + i))
    have h_pos_prod : (0 : ℚ) ≤ ∏ i ∈ Finset.range ps.length,
        ((oddPrime (offset + i) : ℚ) / ((oddPrime (offset + i) : ℚ) - 1)) := by
      apply Finset.prod_nonneg
      intro i _
      exact le_of_lt (euler_factor_pos (oddPrime_prime (offset + i)))
    calc ∏ i ∈ Finset.range ps.length,
            ((oddPrime (offset + i) : ℚ) / ((oddPrime (offset + i) : ℚ) - 1))
        = 1 * ∏ i ∈ Finset.range ps.length,
            ((oddPrime (offset + i) : ℚ) / ((oddPrime (offset + i) : ℚ) - 1)) := by ring
      _ ≤ (∏ i ∈ Finset.range k \ Finset.range ps.length,
            ((oddPrime (offset + i) : ℚ) / ((oddPrime (offset + i) : ℚ) - 1))) *
          ∏ i ∈ Finset.range ps.length,
            ((oddPrime (offset + i) : ℚ) / ((oddPrime (offset + i) : ℚ) - 1)) :=
          mul_le_mul_of_nonneg_right h_sdiff_ge1 h_pos_prod
      _ = ∏ i ∈ Finset.range k,
            ((oddPrime (offset + i) : ℚ) / ((oddPrime (offset + i) : ℚ) - 1)) := h_split.symm
  unfold static_suffix_bound_from
  calc abundancy_index N_R
      ≤ ∏ p ∈ N_R.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := abundancy_index_le_euler_prod h_pos
    _ = ∏ i ∈ Finset.range ps.length,
          ((ps.getD i 3 : ℚ) / ((ps.getD i 3 : ℚ) - 1)) := h_prod_eq
    _ ≤ ∏ i ∈ Finset.range ps.length,
          ((oddPrime (offset + i) : ℚ) / ((oddPrime (offset + i) : ℚ) - 1)) := h_le_len
    _ ≤ ∏ i ∈ Finset.range k,
          ((oddPrime (offset + i) : ℚ) / ((oddPrime (offset + i) : ℚ) - 1)) := h_ext

/-! ### Fixed-Point Ceiling Soundness for `getStaticSuffixBound` -/

/-- Fast composite witness check for numbers ≤ 727 using the primes ≤ 23 (29^2 = 841 > 727). -/
private def smallPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23]

private def hasSmallDivisor (n : ℕ) : Bool :=
  smallPrimes.any (fun d => decide (d < n) && decide (n % d = 0))

private lemma not_prime_of_hasSmallDivisor {n : ℕ} (h : hasSmallDivisor n = true) :
    ¬ n.Prime := by
  unfold hasSmallDivisor at h
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨d, hd_mem, hdn, hmod⟩ := h
  have hd2 : 2 ≤ d := by
    simp only [smallPrimes, List.mem_cons, List.not_mem_nil, or_false] at hd_mem
    rcases hd_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  intro hp
  have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
  rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega

/-- Check that every integer in `[lo, lo + count)` has a small divisor. -/
private def allCompositeFrom : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, count + 1 => hasSmallDivisor lo && allCompositeFrom (lo + 1) count

private lemma not_prime_of_allCompositeFrom {lo count n : ℕ}
    (h : allCompositeFrom lo count = true) (hlo : lo ≤ n) (hhi : n < lo + count) :
    ¬ n.Prime := by
  induction count generalizing lo with
  | zero => omega
  | succ c ih =>
    unfold allCompositeFrom at h
    rw [Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hlo with rfl | hlt
    · exact not_prime_of_hasSmallDivisor h.1
    · exact ih h.2 (by omega) (by omega)

/-- Linear-time check that a list of integers is strictly increasing starting at `lo`,
    and every integer strictly between consecutive entries is composite. -/
private def checkOddPrimeListFrom : ℕ → List ℕ → Bool
  | _, [] => true
  | lo, p :: rest =>
    decide (lo ≤ p) &&
    allCompositeFrom lo (p - lo) &&
    checkOddPrimeListFrom (p + 1) rest

private lemma checkOddPrimeListFrom_sound {lo : ℕ} {l : List ℕ}
    (h : checkOddPrimeListFrom lo l = true) :
    (∀ i (hi : i < l.length), lo ≤ l[i]) ∧
    (∀ i j (hi : i < l.length) (hj : j < l.length), i < j → l[i] < l[j]) ∧
    (∀ p, lo ≤ p → p.Prime → (∀ x ∈ l, p ≤ x ∨ ∃ y ∈ l, p ≤ y) →
      (∃ x ∈ l, p ≤ x) → p ∈ l) := by
  induction l generalizing lo with
  | nil =>
    refine ⟨by intro i hi; simp at hi, by intro i j hi; simp at hi, ?_⟩
    intro p _ _ _ ⟨x, hx, _⟩
    simp at hx
  | cons a rest ih =>
    unfold checkOddPrimeListFrom at h
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h_lo_a, h_comp⟩, h_rest⟩ := h
    obtain ⟨h_ge, h_mono, h_mem⟩ := ih h_rest
    refine ⟨?_, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero => exact h_lo_a
      | succ i' =>
        have := h_ge i' (Nat.lt_of_succ_lt_succ hi)
        simp only [List.getElem_cons_succ]
        omega
    · intro i j hi hj hij
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j' =>
          have := h_ge j' (Nat.lt_of_succ_lt_succ hj)
          simp only [List.getElem_cons_zero, List.getElem_cons_succ]
          omega
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          exact h_mono i' j' (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
            (Nat.lt_of_succ_lt_succ hij)
    · intro p hp_lo hp_prime _ ⟨x, hx_mem, hpx⟩
      by_cases hpa : p < a
      · exact False.elim (not_prime_of_allCompositeFrom h_comp hp_lo (by omega) hp_prime)
      · by_cases hpeq : p = a
        · subst hpeq; exact List.mem_cons_self
        · have hp_gt : a + 1 ≤ p := by omega
          have h_ex : ∃ y ∈ rest, p ≤ y := by
            rcases List.mem_cons.mp hx_mem with rfl | hx_rest
            · omega
            · exact ⟨x, hx_rest, hpx⟩
          have h_in_rest := h_mem p hp_gt hp_prime (fun _ _ => Or.inr h_ex) h_ex
          exact List.mem_cons_of_mem a h_in_rest

private lemma primeFactorList_check_true :
    checkOddPrimeListFrom 3 UALBF.Manifest.PRIME_FACTOR_LIST.toList = true := by
  decide +kernel

/-- Linear-time check that `bounds` satisfies the `scaleBoundCeil` recurrence over `primes`. -/
private def checkBoundsRecurrence : ℕ → List ℕ → List ℕ → Bool
  | _, [], [] => true
  | prev, b :: bs, p :: ps =>
    decide (b = UALBF.Fixed64.scaleBoundCeil prev p) && checkBoundsRecurrence b bs ps
  | _, _, _ => false

private def checkStaticBoundsFull : Bool :=
  match UALBF.Manifest.STATIC_SUFFIX_BOUNDS.toList with
  | [] => false
  | b0 :: bs =>
    decide (b0 = 2 ^ 64) && checkBoundsRecurrence b0 bs UALBF.Manifest.PRIME_FACTOR_LIST.toList

private lemma checkStaticBoundsFull_true : checkStaticBoundsFull = true := by
  decide +kernel

/-- Every entry `PRIME_FACTOR_LIST.toList[i]` is at most `oddPrime i`. -/
private lemma primeFactorList_le_oddPrime (i : ℕ)
    (hi : i < UALBF.Manifest.PRIME_FACTOR_LIST.toList.length) :
    UALBF.Manifest.PRIME_FACTOR_LIST.toList[i] ≤ oddPrime i := by
  obtain ⟨_, h_mono, h_complete⟩ := checkOddPrimeListFrom_sound primeFactorList_check_true
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_contra h_not_le
    have h_lt : oddPrime i < UALBF.Manifest.PRIME_FACTOR_LIST.toList[i] := Nat.lt_of_not_le h_not_le
    have h_ex : ∃ x ∈ UALBF.Manifest.PRIME_FACTOR_LIST.toList, oddPrime i ≤ x :=
      ⟨UALBF.Manifest.PRIME_FACTOR_LIST.toList[i], List.getElem_mem hi, le_of_lt h_lt⟩
    have h_mem : oddPrime i ∈ UALBF.Manifest.PRIME_FACTOR_LIST.toList :=
      h_complete (oddPrime i) (oddPrime_ge_three i) (oddPrime_prime i) (fun _ _ => Or.inr h_ex) h_ex
    rw [List.mem_iff_getElem] at h_mem
    obtain ⟨j, hj, hj_eq⟩ := h_mem
    have hj_lt_i : j < i := by
      by_contra h_not_lt
      have hi_le_j : i ≤ j := Nat.le_of_not_lt h_not_lt
      rcases eq_or_lt_of_le hi_le_j with rfl | h_i_lt_j
      · omega
      · have := h_mono i j hi hj h_i_lt_j
        omega
    have h_j_le : UALBF.Manifest.PRIME_FACTOR_LIST.toList[j] ≤ oddPrime j := ih j hj_lt_i hj
    have h_op_lt : oddPrime j < oddPrime i := oddPrime_strictMono hj_lt_i
    omega

private lemma checkBoundsRecurrence_step {prev : ℕ} {bs ps : List ℕ}
    (h : checkBoundsRecurrence prev bs ps = true) :
    bs.length = ps.length ∧
    ∀ m (hm : m < bs.length),
      bs[m] = UALBF.Fixed64.scaleBoundCeil
        (if _ : m = 0 then prev else bs[m - 1]'(by omega))
        (ps[m]'(by
          have : bs.length = ps.length := by
            clear hm
            induction bs generalizing prev ps with
            | nil => cases ps <;> simp [checkBoundsRecurrence] at h ⊢
            | cons b bs' ih =>
              cases ps with
              | nil => simp [checkBoundsRecurrence] at h
              | cons p ps' =>
                simp only [checkBoundsRecurrence, Bool.and_eq_true] at h
                simp [ih h.2]
          omega)) := by
  induction bs generalizing prev ps with
  | nil =>
    cases ps with
    | nil => exact ⟨rfl, by intro m hm; simp at hm⟩
    | cons _ _ => simp [checkBoundsRecurrence] at h
  | cons b bs' ih =>
    cases ps with
    | nil => simp [checkBoundsRecurrence] at h
    | cons p ps' =>
      simp only [checkBoundsRecurrence, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨h_len, h_rec⟩ := ih h.2
      refine ⟨by simp [h_len], ?_⟩
      intro m hm
      cases m with
      | zero =>
        simp [h.1]
      | succ m' =>
        have hm' : m' < bs'.length := Nat.lt_of_succ_lt_succ hm
        have hstep := h_rec m' hm'
        cases m' with
        | zero => simpa using hstep
        | succ m'' => simpa using hstep

/-- Fixed-point ceiling soundness for `UALBF.Fixed64.getStaticSuffixBound`:
    for every `k` within the manifest table, the 64.64 fixed-point value divided by `2^64`
    is a conservative upper bound on `static_suffix_bound k.toNat`. -/
theorem getStaticSuffixBound_sound (k : UInt32)
    (hk : k.toNat < UALBF.Manifest.STATIC_SUFFIX_BOUNDS.size) :
    static_suffix_bound k.toNat ≤
      (UALBF.Fixed64.getStaticSuffixBound k : ℚ) / (2 ^ 64 : ℚ) := by
  have hfull := checkStaticBoundsFull_true
  unfold checkStaticBoundsFull at hfull
  cases h_list : UALBF.Manifest.STATIC_SUFFIX_BOUNDS.toList with
  | nil => rw [h_list] at hfull; simp at hfull
  | cons b0 bs =>
    rw [h_list] at hfull
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfull
    obtain ⟨hb0, hrec⟩ := hfull
    obtain ⟨h_len_eq, h_steps⟩ := checkBoundsRecurrence_step hrec
    obtain ⟨h_ge3, _, _⟩ := checkOddPrimeListFrom_sound primeFactorList_check_true
    unfold UALBF.Fixed64.getStaticSuffixBound
    rw [dif_pos hk]
    have h_elem_eq : ∀ n (hn : n < UALBF.Manifest.STATIC_SUFFIX_BOUNDS.size),
        UALBF.Manifest.STATIC_SUFFIX_BOUNDS[n] = (b0 :: bs)[n]'(by
          have : (b0 :: bs).length = UALBF.Manifest.STATIC_SUFFIX_BOUNDS.size := by
            rw [← h_list]; exact Array.length_toList
          omega) := by
      intro n hn
      have h1 : UALBF.Manifest.STATIC_SUFFIX_BOUNDS[n] =
          UALBF.Manifest.STATIC_SUFFIX_BOUNDS.toList[n]'(by simpa using hn) := rfl
      rw [h1]
      congr 1
    rw [h_elem_eq k.toNat hk]
    have hk_len : k.toNat < (b0 :: bs).length := by
      have : (b0 :: bs).length = UALBF.Manifest.STATIC_SUFFIX_BOUNDS.size := by
        rw [← h_list]; exact Array.length_toList
      omega
    suffices h_nat : ∀ n (hn : n < (b0 :: bs).length),
        static_suffix_bound n ≤ ((b0 :: bs)[n] : ℚ) / (2 ^ 64 : ℚ) by
      exact h_nat k.toNat hk_len
    intro n
    induction n with
    | zero =>
      intro _
      unfold static_suffix_bound
      rw [Finset.range_zero, Finset.prod_empty]
      simp [hb0]
      norm_num
    | succ m ih =>
      intro hn
      have hm_bs : m < bs.length := Nat.lt_of_succ_lt_succ hn
      have hm_ps : m < UALBF.Manifest.PRIME_FACTOR_LIST.toList.length := by omega
      have h_ih := ih (Nat.lt_of_succ_lt hn)
      let pm := UALBF.Manifest.PRIME_FACTOR_LIST.toList[m]
      let prev_b := (b0 :: bs)[m]'(Nat.lt_of_succ_lt hn)
      have h_pm_ge3 : 3 ≤ pm := h_ge3 m hm_ps
      have h_pm_le : pm ≤ oddPrime m := primeFactorList_le_oddPrime m hm_ps
      have h_pm_gt1 : pm > 1 := by omega
      have h_next_eq : (b0 :: bs)[m + 1] = UALBF.Fixed64.scaleBoundCeil prev_b pm := by
        have hs := h_steps m hm_bs
        cases m with
        | zero => simpa [prev_b, pm] using hs
        | succ m' => simpa [prev_b, pm] using hs
      rw [h_next_eq]
      have h_cons := UALBF.Fixed64.scaleBoundCeil_conservative prev_b pm h_pm_gt1
      have h_pm_q_gt1 : (1 : ℚ) < (pm : ℚ) := by exact_mod_cast (show 1 < pm by omega)
      have h_pm_q_sub : (0 : ℚ) < (pm : ℚ) - 1 := by linarith
      have h_anti : (oddPrime m : ℚ) / ((oddPrime m : ℚ) - 1) ≤ (pm : ℚ) / ((pm : ℚ) - 1) :=
        div_pred_antitone h_pm_q_gt1 (by exact_mod_cast h_pm_le)
      have h_cons_q : (prev_b : ℚ) * (pm : ℚ) ≤
          ((pm : ℚ) - 1) * (UALBF.Fixed64.scaleBoundCeil prev_b pm : ℚ) := by
        have h_cast : ((prev_b * pm : ℕ) : ℚ) ≤
            (((pm - 1) * UALBF.Fixed64.scaleBoundCeil prev_b pm : ℕ) : ℚ) := by
          exact_mod_cast h_cons
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ pm), Nat.cast_one] at h_cast
        exact h_cast
      have h_scale_q : (prev_b : ℚ) / (2 ^ 64 : ℚ) * ((pm : ℚ) / ((pm : ℚ) - 1)) ≤
          (UALBF.Fixed64.scaleBoundCeil prev_b pm : ℚ) / (2 ^ 64 : ℚ) := by
        have h_264 : (0 : ℚ) < (2 ^ 64 : ℚ) := by norm_num
        rw [_root_.div_mul_div_comm, div_le_div_iff₀ (mul_pos h_264 h_pm_q_sub) h_264]
        have h_mul := mul_le_mul_of_nonneg_right h_cons_q (le_of_lt h_264)
        linarith
      unfold static_suffix_bound at h_ih ⊢
      rw [Finset.prod_range_succ]
      have h_fac_pos : (0 : ℚ) ≤ (oddPrime m : ℚ) / ((oddPrime m : ℚ) - 1) :=
        le_of_lt (euler_factor_pos (oddPrime_prime m))
      have h_bound_nonneg : (0 : ℚ) ≤ (prev_b : ℚ) / (2 ^ 64 : ℚ) := by positivity
      calc (∏ i ∈ Finset.range m, ((oddPrime i : ℚ) / ((oddPrime i : ℚ) - 1))) *
              ((oddPrime m : ℚ) / ((oddPrime m : ℚ) - 1))
          ≤ (prev_b : ℚ) / (2 ^ 64 : ℚ) * ((oddPrime m : ℚ) / ((oddPrime m : ℚ) - 1)) :=
            mul_le_mul_of_nonneg_right h_ih h_fac_pos
        _ ≤ (prev_b : ℚ) / (2 ^ 64 : ℚ) * ((pm : ℚ) / ((pm : ℚ) - 1)) :=
            mul_le_mul_of_nonneg_left h_anti h_bound_nonneg
        _ ≤ (UALBF.Fixed64.scaleBoundCeil prev_b pm : ℚ) / (2 ^ 64 : ℚ) := h_scale_q

/-- Linear-time check that a single offset row `row` in `STATIC_SUFFIX_BOUNDS_OFFSET`
    starts at `2^64` and follows the `scaleBoundCeil` recurrence over
    `PRIME_FACTOR_LIST[offset .. offset + row.length - 1]`. -/
private def checkStaticBoundsOffsetRow (offset : ℕ) (row : List ℕ) : Bool :=
  match row with
  | [] => false
  | b0 :: bs =>
    decide (b0 = 2 ^ 64) &&
    decide (offset + bs.length ≤ UALBF.Manifest.PRIME_FACTOR_LIST.toList.length) &&
    checkBoundsRecurrence b0 bs
      ((UALBF.Manifest.PRIME_FACTOR_LIST.toList.drop offset).take bs.length)

private def checkStaticBoundsOffsetRows : ℕ → List (Array ℕ) → Bool
  | _, [] => true
  | offset, row :: rest =>
    checkStaticBoundsOffsetRow offset row.toList &&
    checkStaticBoundsOffsetRows (offset + 1) rest

private def checkStaticBoundsOffsetFull : Bool :=
  checkStaticBoundsOffsetRows 0 UALBF.Manifest.STATIC_SUFFIX_BOUNDS_OFFSET.toList

private lemma checkStaticBoundsOffsetFull_true : checkStaticBoundsOffsetFull = true := by
  decide +kernel

private lemma checkStaticBoundsOffsetRows_getElem {start : ℕ} {rows : List (Array ℕ)}
    (h : checkStaticBoundsOffsetRows start rows = true) :
    ∀ i (hi : i < rows.length),
      checkStaticBoundsOffsetRow (start + i) rows[i].toList = true := by
  induction rows generalizing start with
  | nil => intro i hi; simp at hi
  | cons r rest ih =>
    unfold checkStaticBoundsOffsetRows at h
    rw [Bool.and_eq_true] at h
    intro i hi
    cases i with
    | zero => simpa using h.1
    | succ i' =>
      have hi' : i' < rest.length := Nat.lt_of_succ_lt_succ hi
      have h_ih := ih h.2 i' hi'
      have h_add : start + 1 + i' = start + (i' + 1) := by omega
      rw [h_add] at h_ih
      simpa using h_ih

/-- Fixed-point ceiling soundness for `UALBF.Fixed64.getStaticSuffixBoundFrom`:
    for every `(offset, k)` within `STATIC_SUFFIX_BOUNDS_OFFSET`, the Q64.64 fixed-point
    value divided by `2^64` is a conservative upper bound on `static_suffix_bound_from offset k`. -/
theorem getStaticSuffixBoundFrom_sound (offset k : UInt32)
    (hoff : offset.toNat < UALBF.Manifest.STATIC_SUFFIX_BOUNDS_OFFSET.size)
    (hk : k.toNat < (UALBF.Manifest.STATIC_SUFFIX_BOUNDS_OFFSET[offset.toNat]'hoff).size) :
    static_suffix_bound_from offset.toNat k.toNat ≤
      (UALBF.Fixed64.getStaticSuffixBoundFrom offset k : ℚ) / (2 ^ 64 : ℚ) := by
  have hfull := checkStaticBoundsOffsetFull_true
  unfold checkStaticBoundsOffsetFull at hfull
  have hoff_list : offset.toNat < UALBF.Manifest.STATIC_SUFFIX_BOUNDS_OFFSET.toList.length := by
    simpa using hoff
  have hrow_check := checkStaticBoundsOffsetRows_getElem hfull offset.toNat hoff_list
  simp only [Nat.zero_add] at hrow_check
  unfold UALBF.Fixed64.getStaticSuffixBoundFrom
  rw [dif_pos hoff]
  dsimp only
  rw [dif_pos hk]
  set row := UALBF.Manifest.STATIC_SUFFIX_BOUNDS_OFFSET[offset.toNat]'hoff
  have hrow_eq : UALBF.Manifest.STATIC_SUFFIX_BOUNDS_OFFSET.toList[offset.toNat]'hoff_list = row :=
    rfl
  rw [hrow_eq] at hrow_check
  unfold checkStaticBoundsOffsetRow at hrow_check
  cases h_list : row.toList with
  | nil => rw [h_list] at hrow_check; simp at hrow_check
  | cons b0 bs =>
    rw [h_list] at hrow_check
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow_check
    obtain ⟨⟨hb0, h_off_len⟩, hrec⟩ := hrow_check
    obtain ⟨_, h_steps⟩ := checkBoundsRecurrence_step hrec
    obtain ⟨h_ge3, _, _⟩ := checkOddPrimeListFrom_sound primeFactorList_check_true
    have h_elem_eq : ∀ n (hn : n < row.size),
        row[n] = (b0 :: bs)[n]'(by
          have : (b0 :: bs).length = row.size := by
            rw [← h_list]; exact Array.length_toList
          omega) := by
      intro n hn
      have h1 : row[n] = row.toList[n]'(by simpa using hn) := rfl
      rw [h1]
      congr 1
    rw [h_elem_eq k.toNat hk]
    have hk_len : k.toNat < (b0 :: bs).length := by
      have : (b0 :: bs).length = row.size := by
        rw [← h_list]; exact Array.length_toList
      omega
    suffices h_nat : ∀ n (hn : n < (b0 :: bs).length),
        static_suffix_bound_from offset.toNat n ≤ ((b0 :: bs)[n] : ℚ) / (2 ^ 64 : ℚ) by
      exact h_nat k.toNat hk_len
    intro n
    induction n with
    | zero =>
      intro _
      unfold static_suffix_bound_from
      rw [Finset.range_zero, Finset.prod_empty]
      simp [hb0]
      norm_num
    | succ m ih =>
      intro hn
      have hm_bs : m < bs.length := Nat.lt_of_succ_lt_succ hn
      have hm_ps : offset.toNat + m < UALBF.Manifest.PRIME_FACTOR_LIST.toList.length := by omega
      have h_ih := ih (Nat.lt_of_succ_lt hn)
      let pm := UALBF.Manifest.PRIME_FACTOR_LIST.toList[offset.toNat + m]
      let prev_b := (b0 :: bs)[m]'(Nat.lt_of_succ_lt hn)
      have h_pm_ge3 : 3 ≤ pm := h_ge3 (offset.toNat + m) hm_ps
      have h_pm_le : pm ≤ oddPrime (offset.toNat + m) :=
        primeFactorList_le_oddPrime (offset.toNat + m) hm_ps
      have h_pm_gt1 : pm > 1 := by omega
      have h_slice_elem :
          ((UALBF.Manifest.PRIME_FACTOR_LIST.toList.drop offset.toNat).take bs.length)[m]'(by
            have hlen_p : UALBF.Manifest.PRIME_FACTOR_LIST.toList.length =
                UALBF.Manifest.PRIME_FACTOR_LIST.size := Array.length_toList
            simp only [List.length_take, List.length_drop]
            omega) = pm := by
        simp [pm, List.getElem_take, List.getElem_drop]
      have h_next_eq : (b0 :: bs)[m + 1] = UALBF.Fixed64.scaleBoundCeil prev_b pm := by
        have hs := h_steps m hm_bs
        rw [h_slice_elem] at hs
        cases m with
        | zero => simpa [prev_b, pm] using hs
        | succ m' => simpa [prev_b, pm] using hs
      rw [h_next_eq]
      have h_cons := UALBF.Fixed64.scaleBoundCeil_conservative prev_b pm h_pm_gt1
      have h_pm_q_gt1 : (1 : ℚ) < (pm : ℚ) := by exact_mod_cast (show 1 < pm by omega)
      have h_pm_q_sub : (0 : ℚ) < (pm : ℚ) - 1 := by linarith
      have h_anti : (oddPrime (offset.toNat + m) : ℚ) / ((oddPrime (offset.toNat + m) : ℚ) - 1) ≤
          (pm : ℚ) / ((pm : ℚ) - 1) :=
        div_pred_antitone h_pm_q_gt1 (by exact_mod_cast h_pm_le)
      have h_cons_q : (prev_b : ℚ) * (pm : ℚ) ≤
          ((pm : ℚ) - 1) * (UALBF.Fixed64.scaleBoundCeil prev_b pm : ℚ) := by
        have h_cast : ((prev_b * pm : ℕ) : ℚ) ≤
            (((pm - 1) * UALBF.Fixed64.scaleBoundCeil prev_b pm : ℕ) : ℚ) := by
          exact_mod_cast h_cons
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ pm), Nat.cast_one] at h_cast
        exact h_cast
      have h_scale_q : (prev_b : ℚ) / (2 ^ 64 : ℚ) * ((pm : ℚ) / ((pm : ℚ) - 1)) ≤
          (UALBF.Fixed64.scaleBoundCeil prev_b pm : ℚ) / (2 ^ 64 : ℚ) := by
        have h_264 : (0 : ℚ) < (2 ^ 64 : ℚ) := by norm_num
        rw [_root_.div_mul_div_comm, div_le_div_iff₀ (mul_pos h_264 h_pm_q_sub) h_264]
        have h_mul := mul_le_mul_of_nonneg_right h_cons_q (le_of_lt h_264)
        linarith
      unfold static_suffix_bound_from at h_ih ⊢
      rw [Finset.prod_range_succ]
      have h_fac_pos :
          (0 : ℚ) ≤ (oddPrime (offset.toNat + m) : ℚ) / ((oddPrime (offset.toNat + m) : ℚ) - 1) :=
        le_of_lt (euler_factor_pos (oddPrime_prime (offset.toNat + m)))
      have h_bound_nonneg : (0 : ℚ) ≤ (prev_b : ℚ) / (2 ^ 64 : ℚ) := by positivity
      calc (∏ i ∈ Finset.range m,
              ((oddPrime (offset.toNat + i) : ℚ) / ((oddPrime (offset.toNat + i) : ℚ) - 1))) *
              ((oddPrime (offset.toNat + m) : ℚ) / ((oddPrime (offset.toNat + m) : ℚ) - 1))
          ≤ (prev_b : ℚ) / (2 ^ 64 : ℚ) *
              ((oddPrime (offset.toNat + m) : ℚ) / ((oddPrime (offset.toNat + m) : ℚ) - 1)) :=
            mul_le_mul_of_nonneg_right h_ih h_fac_pos
        _ ≤ (prev_b : ℚ) / (2 ^ 64 : ℚ) * ((pm : ℚ) / ((pm : ℚ) - 1)) :=
            mul_le_mul_of_nonneg_left h_anti h_bound_nonneg
        _ ≤ (UALBF.Fixed64.scaleBoundCeil prev_b pm : ℚ) / (2 ^ 64 : ℚ) := h_scale_q

/-- A quasiperfect number must have an abundancy index strictly greater than 2.
    Consequently, any candidate whose abundancy cannot exceed 2.0 (or is ≤ 2.0)
    cannot satisfy the quasiperfect condition. -/
theorem qpn_abundancy_gt_two {N : ℕ} (h : IsQuasiperfect N) :
    abundancy_index N > 2 := by
  have h_abund := qpn_abundancy_target h
  rw [h_abund]
  have _h_pos : (0 : ℚ) < 1 / (N : ℚ) := by
    apply one_div_pos.mpr
    exact Nat.cast_pos.mpr h.1
  linarith

/-- The formal 2.0 soundness bound: if a candidate's abundancy index is ≤ 2.0,
    it cannot be a quasiperfect number. This justifies starvation and
    overflow pruning rules. -/
theorem abundancy_le_two_not_qpn {N : ℕ} (h : abundancy_index N ≤ 2) :
    ¬ IsQuasiperfect N := by
  intro h_qpn
  have _h_gt := qpn_abundancy_gt_two h_qpn
  linarith

/-- General multiplicative starvation contradiction for any rational suffix upper bound `B`. -/
private theorem abundancy_starvation_of_bound (b : UALBF.Bipartition) (B : ℚ)
    (h_bound : abundancy_index b.N_L * B ≤ 2)
    (h_target : abundancy_index b.N > 2)
    (h_suffix_bound : abundancy_index b.N_R ≤ B) : False := by
  have _h_idx_mul : abundancy_index b.N = abundancy_index b.N_L * abundancy_index b.N_R := by
    have h_mul_idx := abundancy_index_mul b.h_coprime
    rw [←b.h_mul] at h_mul_idx
    exact h_mul_idx
  have _h_pos_L : abundancy_index b.N_L ≥ 0 := by
    unfold abundancy_index
    positivity
  nlinarith

/--
Conditional pruning lemma. If `static_suffix_bound k` bounds the abundancy of the
suffix `N_R` (`h_suffix_bound`) and the prefix abundancy times that bound is at most 2,
then `N` cannot reach abundancy above 2.

Note: this lemma takes `h_suffix_bound` as an explicit hypothesis; see
`abundancy_starvation_unconditional` for the unconditional version discharging it via
`static_suffix_bound_sound`.
-/
@[ualbf_core_theorem]
theorem abundancy_starvation (b : UALBF.Bipartition) (k : ℕ)
  (h_bound : abundancy_index b.N_L * static_suffix_bound k ≤ 2)
  (h_target : abundancy_index b.N > 2)
  (h_suffix_bound : abundancy_index b.N_R ≤ static_suffix_bound k) : False :=
  abundancy_starvation_of_bound b (static_suffix_bound k) h_bound h_target h_suffix_bound

/-- Unconditional static starvation pruning theorem.
    Discharges `h_suffix_bound` via `static_suffix_bound_sound` for every odd suffix `b.N_R`
    with at most `k` distinct odd prime factors. -/
@[ualbf_core_theorem]
theorem abundancy_starvation_unconditional (b : UALBF.Bipartition) (k : ℕ)
    (h_odd : Odd b.N_R)
    (h_card : b.N_R.primeFactors.card ≤ k)
    (h_bound : abundancy_index b.N_L * static_suffix_bound k ≤ 2)
    (h_target : abundancy_index b.N > 2) : False :=
  abundancy_starvation b k h_bound h_target
    (static_suffix_bound_sound b.N_R k b.h_pos.2 h_odd h_card)

/-- Unconditional fixed-point static starvation theorem directly justifying the 64.64
    fixed-point bound returned by `UALBF.Fixed64.getStaticSuffixBound`. -/
theorem abundancy_starvation_fixed64_unconditional (b : UALBF.Bipartition) (k : UInt32)
    (hk : k.toNat < UALBF.Manifest.STATIC_SUFFIX_BOUNDS.size)
    (h_odd : Odd b.N_R)
    (h_card : b.N_R.primeFactors.card ≤ k.toNat)
    (h_bound : abundancy_index b.N_L *
      ((UALBF.Fixed64.getStaticSuffixBound k : ℚ) / (2 ^ 64 : ℚ)) ≤ 2)
    (h_target : abundancy_index b.N > 2) : False := by
  have h_fp := getStaticSuffixBound_sound k hk
  have h_pos_L : (0 : ℚ) ≤ abundancy_index b.N_L := by
    unfold abundancy_index
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h_rat : abundancy_index b.N_L * static_suffix_bound k.toNat ≤ 2 := by
    calc abundancy_index b.N_L * static_suffix_bound k.toNat
        ≤ abundancy_index b.N_L *
          ((UALBF.Fixed64.getStaticSuffixBound k : ℚ) / (2 ^ 64 : ℚ)) :=
          mul_le_mul_of_nonneg_left h_fp h_pos_L
      _ ≤ 2 := h_bound
  exact abundancy_starvation_unconditional b k.toNat h_odd h_card h_rat h_target

/-- Unconditional offset-indexed fixed-point static starvation theorem directly justifying
    the Q64.64 fixed-point bound returned by `UALBF.Fixed64.getStaticSuffixBoundFrom`
    for odd suffixes whose prime factors are all at least `oddPrime offset`. -/
@[ualbf_core_theorem]
theorem abundancy_starvation_offset_fixed64_unconditional (b : UALBF.Bipartition)
    (offset k : UInt32)
    (hoff : offset.toNat < UALBF.Manifest.STATIC_SUFFIX_BOUNDS_OFFSET.size)
    (hk : k.toNat < (UALBF.Manifest.STATIC_SUFFIX_BOUNDS_OFFSET[offset.toNat]'hoff).size)
    (h_odd : Odd b.N_R)
    (h_ge : ∀ q ∈ b.N_R.primeFactors, oddPrime offset.toNat ≤ q)
    (h_card : b.N_R.primeFactors.card ≤ k.toNat)
    (h_bound : abundancy_index b.N_L *
      ((UALBF.Fixed64.getStaticSuffixBoundFrom offset k : ℚ) / (2 ^ 64 : ℚ)) ≤ 2)
    (h_target : abundancy_index b.N > 2) : False := by
  have h_fp := getStaticSuffixBoundFrom_sound offset k hoff hk
  have h_pos_L : (0 : ℚ) ≤ abundancy_index b.N_L := by
    unfold abundancy_index
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h_rat : abundancy_index b.N_L * static_suffix_bound_from offset.toNat k.toNat ≤ 2 := by
    calc abundancy_index b.N_L * static_suffix_bound_from offset.toNat k.toNat
        ≤ abundancy_index b.N_L *
          ((UALBF.Fixed64.getStaticSuffixBoundFrom offset k : ℚ) / (2 ^ 64 : ℚ)) :=
          mul_le_mul_of_nonneg_left h_fp h_pos_L
      _ ≤ 2 := h_bound
  exact abundancy_starvation_of_bound b (static_suffix_bound_from offset.toNat k.toNat)
    h_rat h_target (static_suffix_bound_from_sound b.N_R offset.toNat k.toNat b.h_pos.2 h_odd h_ge h_card)

/-! ### Omitted-Tail Starvation Pruning -/

/-- Exact rational upper bound for the abundancy index of any odd suffix `N_R`
    whose prime factors all exceed `max_p` and satisfy `N_R.primeFactors.card ≤ k`:
    `(1 + 1 / max(max_p, 2))^k`. -/
def omitted_tail_suffix_bound (max_p k : ℕ) : ℚ :=
  (1 + 1 / (max max_p 2 : ℚ)) ^ k

/-- Soundness of the omitted-tail suffix abundancy bound:
    for every positive odd integer `N_R` whose prime factors all satisfy `q > max_p`
    and `N_R.primeFactors.card ≤ k`, `abundancy_index N_R ≤ omitted_tail_suffix_bound max_p k`. -/
theorem omitted_tail_suffix_bound_sound (N_R max_p k : ℕ)
    (h_pos : N_R > 0)
    (h_odd : Odd N_R)
    (h_gt : ∀ q ∈ N_R.primeFactors, max_p < q)
    (h_card : N_R.primeFactors.card ≤ k) :
    abundancy_index N_R ≤ omitted_tail_suffix_bound max_p k := by
  set p_sieve : ℕ := max max_p 2
  have hp_ge2 : 2 ≤ p_sieve := Nat.le_max_right max_p 2
  have hp_pos_q : (0 : ℚ) < (p_sieve : ℚ) := by exact_mod_cast (show 0 < p_sieve by omega)
  have h_base_ge1 : (1 : ℚ) ≤ 1 + 1 / (p_sieve : ℚ) := by
    have : (0 : ℚ) < 1 / (p_sieve : ℚ) := one_div_pos.mpr hp_pos_q
    linarith
  have h_prod_le : ∏ q ∈ N_R.primeFactors, ((q : ℚ) / ((q : ℚ) - 1)) ≤
      ∏ _q ∈ N_R.primeFactors, (1 + 1 / (p_sieve : ℚ)) := by
    apply Finset.prod_le_prod
    · intro q hq
      exact le_of_lt (euler_factor_pos (Nat.mem_primeFactors.mp hq).1)
    · intro q hq
      have hq_prime := (Nat.mem_primeFactors.mp hq).1
      have hq_dvd := (Nat.mem_primeFactors.mp hq).2.1
      have hq_ne2 : q ≠ 2 := by
        intro h2
        subst h2
        rcases h_odd with ⟨m, hm⟩
        rcases hq_dvd with ⟨r, hr⟩
        omega
      have hq_ge3 : 3 ≤ q := by
        have := hq_prime.two_le
        omega
      have hq_gt_max : max_p < q := h_gt q hq
      have hp_le_pred : p_sieve ≤ q - 1 := by
        have : max_p ≤ q - 1 := by omega
        have : 2 ≤ q - 1 := by omega
        exact Nat.max_le.mpr ⟨by omega, by omega⟩
      have hq_sub_pos : (0 : ℚ) < (q : ℚ) - 1 := by
        have : (3 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq_ge3
        linarith
      have hp_le_pred_q : (p_sieve : ℚ) ≤ (q : ℚ) - 1 := by
        have h_cast : (p_sieve : ℚ) ≤ ((q - 1 : ℕ) : ℚ) := by exact_mod_cast hp_le_pred
        rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one] at h_cast
        exact h_cast
      have h_eq : (q : ℚ) / ((q : ℚ) - 1) = 1 + 1 / ((q : ℚ) - 1) := by
        field_simp
        ring
      rw [h_eq]
      have h_inv : 1 / ((q : ℚ) - 1) ≤ 1 / (p_sieve : ℚ) :=
        one_div_le_one_div_of_le hp_pos_q hp_le_pred_q
      linarith
  have h_const : ∏ _q ∈ N_R.primeFactors, (1 + 1 / (p_sieve : ℚ)) =
      (1 + 1 / (p_sieve : ℚ)) ^ N_R.primeFactors.card :=
    Finset.prod_const _
  have h_pow : (1 + 1 / (p_sieve : ℚ)) ^ N_R.primeFactors.card ≤
      (1 + 1 / (p_sieve : ℚ)) ^ k :=
    pow_le_pow_right₀ h_base_ge1 h_card
  unfold omitted_tail_suffix_bound
  have h_cast_max : (max max_p 2 : ℚ) = (p_sieve : ℚ) := by
    simp only [p_sieve, Nat.cast_max, Nat.cast_ofNat]
  rw [h_cast_max]
  calc abundancy_index N_R
      ≤ ∏ q ∈ N_R.primeFactors, ((q : ℚ) / ((q : ℚ) - 1)) := abundancy_index_le_euler_prod h_pos
    _ ≤ ∏ _q ∈ N_R.primeFactors, (1 + 1 / (p_sieve : ℚ)) := h_prod_le
    _ = (1 + 1 / (p_sieve : ℚ)) ^ N_R.primeFactors.card := h_const
    _ ≤ (1 + 1 / (p_sieve : ℚ)) ^ k := h_pow

/-- Q64.64 fixed-point ceiling soundness for `UALBF.Fixed64.omittedTailMultiplierFP`. -/
theorem omittedTailMultiplierFP_sound (max_p : ℕ) :
    1 + 1 / (max max_p 2 : ℚ) ≤
      (UALBF.Fixed64.omittedTailMultiplierFP max_p : ℚ) / (2 ^ 64 : ℚ) := by
  set p_sieve : ℕ := max max_p 2
  have hp_pos_q : (0 : ℚ) < (p_sieve : ℚ) := by
    have : 2 ≤ p_sieve := Nat.le_max_right max_p 2
    exact_mod_cast (show 0 < p_sieve by omega)
  have h_264 : (0 : ℚ) < (2 ^ 64 : ℚ) := by norm_num
  have h_cons := UALBF.Fixed64.omittedTailMultiplierFP_conservative max_p
  have h_cons_q : (2 ^ 64 : ℚ) * ((p_sieve : ℚ) + 1) ≤
      (p_sieve : ℚ) * (UALBF.Fixed64.omittedTailMultiplierFP max_p : ℚ) := by
    have h_cast : ((2 ^ 64 * (p_sieve + 1) : ℕ) : ℚ) ≤
        ((p_sieve * UALBF.Fixed64.omittedTailMultiplierFP max_p : ℕ) : ℚ) := by
      exact_mod_cast h_cons
    push_cast at h_cast
    exact h_cast
  have h_cast_max : (max max_p 2 : ℚ) = (p_sieve : ℚ) := by
    simp only [p_sieve, Nat.cast_max, Nat.cast_ofNat]
  rw [h_cast_max]
  have h_lhs_eq : 1 + 1 / (p_sieve : ℚ) = ((p_sieve : ℚ) + 1) / (p_sieve : ℚ) := by
    field_simp
  rw [h_lhs_eq, div_le_div_iff₀ hp_pos_q h_264]
  linarith

/-- Q64.64 fixed-point ceiling soundness for the `k`-step omitted-tail ceiling loop
    `UALBF.Fixed64.omittedTailBoundFP`. -/
theorem omittedTailBoundFP_sound (max_p k : ℕ) :
    omitted_tail_suffix_bound max_p k ≤
      (UALBF.Fixed64.omittedTailBoundFP max_p k : ℚ) / (2 ^ 64 : ℚ) := by
  have h_264 : (0 : ℚ) < (2 ^ 64 : ℚ) := by norm_num
  induction k with
  | zero =>
    unfold omitted_tail_suffix_bound UALBF.Fixed64.omittedTailBoundFP
    norm_num
  | succ m ih =>
    unfold omitted_tail_suffix_bound at ih ⊢
    rw [pow_succ]
    unfold UALBF.Fixed64.omittedTailBoundFP
    have h_mult := omittedTailMultiplierFP_sound max_p
    have h_base_nonneg : (0 : ℚ) ≤ 1 + 1 / (max max_p 2 : ℚ) := by
      have : (0 : ℚ) < (max max_p 2 : ℚ) := by
        have h2 : (2 : ℚ) ≤ max (max_p : ℚ) 2 := le_max_right _ _
        linarith
      positivity
    have h_prev_nonneg : (0 : ℚ) ≤ (UALBF.Fixed64.omittedTailBoundFP max_p m : ℚ) / (2 ^ 64 : ℚ) := by
      positivity
    have h_cons := UALBF.Fixed64.mulFP64Ceil_conservative
      (UALBF.Fixed64.omittedTailBoundFP max_p m) (UALBF.Fixed64.omittedTailMultiplierFP max_p)
    have h_cons_q : (UALBF.Fixed64.omittedTailBoundFP max_p m : ℚ) *
        (UALBF.Fixed64.omittedTailMultiplierFP max_p : ℚ) ≤
        (2 ^ 64 : ℚ) * (UALBF.Fixed64.mulFP64Ceil
          (UALBF.Fixed64.omittedTailBoundFP max_p m)
          (UALBF.Fixed64.omittedTailMultiplierFP max_p) : ℚ) := by
      have h_cast : ((UALBF.Fixed64.omittedTailBoundFP max_p m *
          UALBF.Fixed64.omittedTailMultiplierFP max_p : ℕ) : ℚ) ≤
          ((2 ^ 64 * UALBF.Fixed64.mulFP64Ceil
            (UALBF.Fixed64.omittedTailBoundFP max_p m)
            (UALBF.Fixed64.omittedTailMultiplierFP max_p) : ℕ) : ℚ) := by
        exact_mod_cast h_cons
      push_cast at h_cast
      exact h_cast
    have h_step : ((UALBF.Fixed64.omittedTailBoundFP max_p m : ℚ) / (2 ^ 64 : ℚ)) *
        ((UALBF.Fixed64.omittedTailMultiplierFP max_p : ℚ) / (2 ^ 64 : ℚ)) ≤
        (UALBF.Fixed64.mulFP64Ceil
          (UALBF.Fixed64.omittedTailBoundFP max_p m)
          (UALBF.Fixed64.omittedTailMultiplierFP max_p) : ℚ) / (2 ^ 64 : ℚ) := by
      rw [_root_.div_mul_div_comm, div_le_div_iff₀ (mul_pos h_264 h_264) h_264]
      have h_mul := mul_le_mul_of_nonneg_right h_cons_q (le_of_lt h_264)
      linarith
    calc (1 + 1 / (max max_p 2 : ℚ)) ^ m * (1 + 1 / (max max_p 2 : ℚ))
        ≤ ((UALBF.Fixed64.omittedTailBoundFP max_p m : ℚ) / (2 ^ 64 : ℚ)) *
            (1 + 1 / (max max_p 2 : ℚ)) :=
          mul_le_mul_of_nonneg_right ih h_base_nonneg
      _ ≤ ((UALBF.Fixed64.omittedTailBoundFP max_p m : ℚ) / (2 ^ 64 : ℚ)) *
            ((UALBF.Fixed64.omittedTailMultiplierFP max_p : ℚ) / (2 ^ 64 : ℚ)) :=
          mul_le_mul_of_nonneg_left h_mult h_prev_nonneg
      _ ≤ (UALBF.Fixed64.mulFP64Ceil
            (UALBF.Fixed64.omittedTailBoundFP max_p m)
            (UALBF.Fixed64.omittedTailMultiplierFP max_p) : ℚ) / (2 ^ 64 : ℚ) := h_step

/-- For any positive integer `N`, `abundancy_index N ≥ 1`. -/
private lemma abundancy_index_ge_one {N : ℕ} (hN : N > 0) :
    (1 : ℚ) ≤ abundancy_index N := by
  unfold abundancy_index
  have hN_pos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr hN
  rw [le_div_iff₀ hN_pos, one_mul]
  have h_mem : N ∈ N.divisors := Nat.mem_divisors.mpr ⟨dvd_refl N, Nat.ne_of_gt hN⟩
  have h_le : N ≤ sigma N := by
    unfold sigma
    exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) h_mem
  exact_mod_cast h_le

/-- Unconditional omitted-tail starvation pruning theorem directly justifying the
    saturated Q64.64 fixed-point bound `UALBF.Fixed64.omittedTailBoundFPSat`
    (including the `2^128 - 1` saturation path). -/
@[ualbf_core_theorem]
theorem abundancy_starvation_omitted_tail_unconditional (b : UALBF.Bipartition)
    (max_p k : ℕ)
    (h_odd : Odd b.N_R)
    (h_gt : ∀ q ∈ b.N_R.primeFactors, max_p < q)
    (h_card : b.N_R.primeFactors.card ≤ k)
    (h_bound : abundancy_index b.N_L *
      ((UALBF.Fixed64.omittedTailBoundFPSat max_p k : ℚ) / (2 ^ 64 : ℚ)) ≤ 2)
    (h_target : abundancy_index b.N > 2) : False := by
  by_cases h_sat : UALBF.Fixed64.omittedTailBoundFP max_p k ≤ 2 ^ 128 - 1
  · have h_eq : UALBF.Fixed64.omittedTailBoundFPSat max_p k =
        UALBF.Fixed64.omittedTailBoundFP max_p k :=
      Nat.min_eq_left h_sat
    rw [h_eq] at h_bound
    have h_fp := omittedTailBoundFP_sound max_p k
    have h_pos_L : (0 : ℚ) ≤ abundancy_index b.N_L := by
      unfold abundancy_index
      exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have h_rat : abundancy_index b.N_L * omitted_tail_suffix_bound max_p k ≤ 2 := by
      calc abundancy_index b.N_L * omitted_tail_suffix_bound max_p k
          ≤ abundancy_index b.N_L *
            ((UALBF.Fixed64.omittedTailBoundFP max_p k : ℚ) / (2 ^ 64 : ℚ)) :=
            mul_le_mul_of_nonneg_left h_fp h_pos_L
        _ ≤ 2 := h_bound
    exact abundancy_starvation_of_bound b (omitted_tail_suffix_bound max_p k) h_rat h_target
      (omitted_tail_suffix_bound_sound b.N_R max_p k b.h_pos.2 h_odd h_gt h_card)
  · have h_ge : 2 ^ 128 - 1 ≤ UALBF.Fixed64.omittedTailBoundFP max_p k := by omega
    have h_eq : UALBF.Fixed64.omittedTailBoundFPSat max_p k = 2 ^ 128 - 1 :=
      Nat.min_eq_right h_ge
    rw [h_eq] at h_bound
    have h_L_ge1 : (1 : ℚ) ≤ abundancy_index b.N_L := abundancy_index_ge_one b.h_pos.1
    have h_sat_gt2 : (2 : ℚ) < (((2 ^ 128 - 1 : ℕ) : ℚ) / (2 ^ 64 : ℚ)) := by norm_num
    nlinarith

@[ualbf_core_theorem]
theorem lean_abundancy_starvation_theorem (b : UALBF.Bipartition) (k : ℕ)
    (h_bound : abundancy_index b.N_L * static_suffix_bound k ≤ 2)
    (h_target : abundancy_index b.N > 2)
    (h_suffix_bound : abundancy_index b.N_R ≤ static_suffix_bound k) : False :=
  abundancy_starvation b k h_bound h_target h_suffix_bound

@[ualbf_core_theorem]
theorem verify_starvation_pruning (b : UALBF.Bipartition) (k : ℕ)
    (h_bound : abundancy_index b.N_L * static_suffix_bound k ≤ 2)
    (h_target : abundancy_index b.N > 2)
    (h_suffix_bound : abundancy_index b.N_R ≤ static_suffix_bound k) : False :=
  abundancy_starvation b k h_bound h_target h_suffix_bound

@[ualbf_core_theorem]
theorem is_starved_bound (sl nl best_num best_den : ℕ) (hnl : 0 < nl) (hbd : 0 < best_den)
    (h_starved : sl * best_num < 2 * nl * best_den) :
    (sl : ℚ) / (nl : ℚ) * ((best_num : ℚ) / (best_den : ℚ)) < 2 := by
  have h1 : (sl : ℚ) * (best_num : ℚ) < 2 * (nl : ℚ) * (best_den : ℚ) := by exact_mod_cast h_starved
  have h2 : (sl : ℚ) / (nl : ℚ) * ((best_num : ℚ) / (best_den : ℚ)) = ((sl : ℚ) * (best_num : ℚ)) / ((nl : ℚ) * (best_den : ℚ)) := by ring
  rw [h2]
  rw [div_lt_iff₀ (by positivity)]
  linarith

/--
Soundness of abundancy overflow kill:
If a prefix `b.N_L` satisfies `sigma b.N_L * target_den > b.N_L * target_num + target_den`
for the quasiperfect target ratio `target_num = 2 * target_den` (`target_den > 0`),
then no bipartition `b.N = b.N_L * b.N_R` can be a quasiperfect number.
-/
@[ualbf_core_theorem]
theorem abundancy_overflow_kill_sound (b : UALBF.Bipartition) (target_num target_den : ℕ)
    (h_den_pos : 0 < target_den)
    (h_target : target_num = 2 * target_den)
    (h_overflow : sigma b.N_L * target_den > b.N_L * target_num + target_den) :
    ¬ IsQuasiperfect b.N := by
  intro h_qpn
  have _h_den_ge1 : 1 ≤ target_den := h_den_pos
  have h_sigma_NL_gt : 2 * b.N_L + 1 < sigma b.N_L := by
    rw [h_target] at h_overflow
    have h_eq : b.N_L * (2 * target_den) + target_den = (2 * b.N_L + 1) * target_den := by ring
    rw [h_eq] at h_overflow
    by_contra h_le
    have h_le' : sigma b.N_L ≤ 2 * b.N_L + 1 := Nat.le_of_not_lt h_le
    have h_mul_le : sigma b.N_L * target_den ≤ (2 * b.N_L + 1) * target_den :=
      Nat.mul_le_mul_right target_den h_le'
    omega
  have h_sigma_NR : b.N_R ≤ sigma b.N_R := by
    unfold sigma
    have h_mem : b.N_R ∈ b.N_R.divisors := Nat.mem_divisors_self b.N_R (Nat.ne_of_gt b.h_pos.2)
    exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _) h_mem
  have h_sigma_mul : sigma b.N = sigma b.N_L * sigma b.N_R := by
    unfold sigma
    rw [b.h_mul]
    exact Nat.Coprime.sum_divisors_mul b.h_coprime
  have h_NR_ge1 : 1 ≤ b.N_R := b.h_pos.2
  have h_ge : (2 * b.N_L + 2) * b.N_R ≤ sigma b.N_L * sigma b.N_R :=
    Nat.mul_le_mul (Nat.succ_le_of_lt h_sigma_NL_gt) h_sigma_NR
  have h_expand : (2 * b.N_L + 2) * b.N_R = 2 * (b.N_L * b.N_R) + 2 * b.N_R := by ring
  rw [h_expand] at h_ge
  have h_qpn_eq : sigma b.N = 2 * b.N + 1 := h_qpn.2
  rw [h_sigma_mul, b.h_mul] at h_qpn_eq
  omega

/--
Companion lemma for exact QPN prefixes:
If a prefix `b.N_L` already satisfies `sigma b.N_L > 2 * b.N_L` (for example, an exact
quasiperfect prefix with `sigma b.N_L = 2 * b.N_L + 1`), then no proper extension
`b.N = b.N_L * b.N_R` with `b.N_R > 1` can be a quasiperfect number.
-/
theorem abundancy_overflow_proper_extension_not_qpn (b : UALBF.Bipartition)
    (h_NR_gt1 : b.N_R > 1)
    (h_sigma_NL : sigma b.N_L > 2 * b.N_L) :
    ¬ IsQuasiperfect b.N := by
  intro h_qpn
  have h_sub : ({1, b.N_R} : Finset ℕ) ⊆ b.N_R.divisors := by
    intro d hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨Nat.one_dvd _, Nat.ne_of_gt b.h_pos.2⟩
    · exact Nat.mem_divisors_self b.N_R (Nat.ne_of_gt b.h_pos.2)
  have h_not_mem : (1 : ℕ) ∉ ({b.N_R} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    omega
  have h_pair_sum : ∑ d ∈ ({1, b.N_R} : Finset ℕ), d = 1 + b.N_R := by
    rw [Finset.sum_insert h_not_mem, Finset.sum_singleton]
  have h_sigma_NR : 1 + b.N_R ≤ sigma b.N_R := by
    unfold sigma
    rw [← h_pair_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg h_sub (fun _ _ _ => Nat.zero_le _)
  have h_sigma_mul : sigma b.N = sigma b.N_L * sigma b.N_R := by
    unfold sigma
    rw [b.h_mul]
    exact Nat.Coprime.sum_divisors_mul b.h_coprime
  have h_NL_ge1 : 1 ≤ b.N_L := b.h_pos.1
  have h_ge : (2 * b.N_L + 1) * (1 + b.N_R) ≤ sigma b.N_L * sigma b.N_R :=
    Nat.mul_le_mul (Nat.succ_le_of_lt h_sigma_NL) h_sigma_NR
  have h_expand :
      (2 * b.N_L + 1) * (1 + b.N_R) = 2 * (b.N_L * b.N_R) + 2 * b.N_L + b.N_R + 1 := by ring
  rw [h_expand] at h_ge
  have h_qpn_eq : sigma b.N = 2 * b.N + 1 := h_qpn.2
  rw [h_sigma_mul, b.h_mul] at h_qpn_eq
  omega

/-! ### Mod-9 (`N % 9 ∈ {1, 7}`) 1-Exempt-Prime Head-Product Ceilings (`7 ≤ p ≤ 251`) -/

/-- Pure-kernel helper: numerator product `∏_{p ∈ L} p^(expFn p + 1)`. -/
private def headProdNum (expFn : ℕ → ℕ) : List ℕ → ℕ
  | [] => 1
  | p :: ps => p ^ (expFn p + 1) * headProdNum expFn ps

/-- Pure-kernel helper: denominator product `∏_{p ∈ L} (p^(expFn p + 1) - 1)`. -/
private def headProdDen (expFn : ℕ → ℕ) : List ℕ → ℕ
  | [] => 1
  | p :: ps => (p ^ (expFn p + 1) - 1) * headProdDen expFn ps

private lemma headProd_eq_div (expFn : ℕ → ℕ) :
    ∀ L : List ℕ, L.Nodup → (∀ p ∈ L, 2 ≤ p) →
      ∏ p ∈ L.toFinset, ((p : ℚ) ^ (expFn p + 1) / ((p : ℚ) ^ (expFn p + 1) - 1)) =
        (headProdNum expFn L : ℚ) / (headProdDen expFn L : ℚ)
  | [], _, _ => by simp [headProdNum, headProdDen]
  | p :: ps, hnodup, hge2 => by
    rw [List.nodup_cons] at hnodup
    have hp_not_mem : p ∉ ps.toFinset := by
      simpa [List.mem_toFinset] using hnodup.1
    have hps_ge2 : ∀ q ∈ ps, 2 ≤ q := fun q hq => hge2 q (List.mem_cons_of_mem p hq)
    have hp_ge2 : 2 ≤ p := hge2 p (List.mem_cons_self ..)
    have hpow_ge1 : 1 ≤ p ^ (expFn p + 1) := Nat.one_le_pow _ _ (by omega)
    have hcast_sub : ((p ^ (expFn p + 1) - 1 : ℕ) : ℚ) = (p : ℚ) ^ (expFn p + 1) - 1 := by
      rw [Nat.cast_sub hpow_ge1, Nat.cast_pow, Nat.cast_one]
    rw [List.toFinset_cons, Finset.prod_insert hp_not_mem,
      headProd_eq_div expFn ps hnodup.2 hps_ge2]
    change (p : ℚ) ^ (expFn p + 1) / ((p : ℚ) ^ (expFn p + 1) - 1) *
        ((headProdNum expFn ps : ℚ) / (headProdDen expFn ps : ℚ)) =
      ((p ^ (expFn p + 1) * headProdNum expFn ps : ℕ) : ℚ) /
        (((p ^ (expFn p + 1) - 1) * headProdDen expFn ps : ℕ) : ℚ)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, hcast_sub]
    simp only [div_eq_mul_inv, mul_inv]
    ring

private lemma headProdDen_pos (expFn : ℕ → ℕ) :
    ∀ L : List ℕ, (∀ p ∈ L, 2 ≤ p) → 0 < headProdDen expFn L
  | [], _ => by simp [headProdDen]
  | p :: ps, hge2 => by
    unfold headProdDen
    have hp_ge2 : 2 ≤ p := hge2 p (List.mem_cons_self ..)
    have hpow_gt1 : 1 < p ^ (expFn p + 1) :=
      one_lt_pow₀ (by omega : 1 < p) (Nat.succ_ne_zero _)
    have hsub_pos : 0 < p ^ (expFn p + 1) - 1 := by omega
    exact Nat.mul_pos hsub_pos (headProdDen_pos expFn ps (fun q hq => hge2 q (List.mem_cons_of_mem p hq)))

private lemma headProd_lt_of_nat (expFn : ℕ → ℕ) {L : List ℕ} {num den : ℕ}
    (hnodup : L.Nodup) (hge2 : ∀ p ∈ L, 2 ≤ p) (hden : 0 < den)
    (hnat : den * headProdNum expFn L < num * headProdDen expFn L) :
    ∏ p ∈ L.toFinset, ((p : ℚ) ^ (expFn p + 1) / ((p : ℚ) ^ (expFn p + 1) - 1)) <
      (num : ℚ) / (den : ℚ) := by
  rw [headProd_eq_div expFn L hnodup hge2]
  have hden_q : (0 : ℚ) < (den : ℚ) := by exact_mod_cast hden
  have hpd_q : (0 : ℚ) < (headProdDen expFn L : ℚ) := by
    exact_mod_cast headProdDen_pos expFn L hge2
  rw [div_lt_div_iff₀ hpd_q hden_q]
  have hq : ((den * headProdNum expFn L : ℕ) : ℚ) < ((num * headProdDen expFn L : ℕ) : ℚ) := by
    exact_mod_cast hnat
  push_cast at hq
  linarith

/-- Lookup a certified unconditional valuation floor in `improvedPrimeFloorTable`, defaulting to `2`. -/
private def headCertFloorAux (p : ℕ) : List UALBF.QPN.ValuationOrder.PrimeFloorEntry → ℕ
  | [] => 2
  | e :: rest => if e.p == p then e.floor else headCertFloorAux p rest

/-- Certified valuation floor `max (headExpFloor div3 p) (certifiedFloor p)` using the
    70-prime kernel-certified table `improvedPrimeFloorTable`. -/
private def headExpFloorCert (div3 : Bool) (p : ℕ) : ℕ :=
  Nat.max (headExpFloor div3 p)
    (headCertFloorAux p UALBF.QPN.ValuationOrder.improvedPrimeFloorTable)

/-- Certified upper-bound factor `p^(k(p)+1) / (p^(k(p)+1) - 1)` for a head prime `p`. -/
private def headFactorCert (div3 : Bool) (p : ℕ) : ℚ :=
  (p : ℚ) ^ (headExpFloorCert div3 p + 1) / ((p : ℚ) ^ (headExpFloorCert div3 p + 1) - 1)

private lemma headCertFloorAux_le_factorization {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) :
    ∀ table : List UALBF.QPN.ValuationOrder.PrimeFloorEntry,
      (∀ e ∈ table, e.p ∈ N.primeFactors → e.floor ≤ N.factorization e.p) →
      headCertFloorAux p table ≤ N.factorization p
  | [], _ => qpn_factorization_ge_two h_qpn hp
  | e :: rest, hsound => by
    unfold headCertFloorAux
    by_cases heq : (e.p == p) = true
    · rw [if_pos heq]
      have hep : e.p = p := beq_iff_eq.mp heq
      rw [← hep]
      exact hsound e (by simp) (hep.symm ▸ hp)
    · rw [if_neg heq]
      exact headCertFloorAux_le_factorization h_qpn hp rest
        (fun e' he' => hsound e' (by simp [he']))

private lemma headFactor_ge_one_of_exp (expFn : ℕ → ℕ) {p : ℕ} (hp : 2 ≤ p) :
    (1 : ℚ) ≤ (p : ℚ) ^ (expFn p + 1) / ((p : ℚ) ^ (expFn p + 1) - 1) := by
  have hp_ge2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
  have h_gt1 : (1 : ℚ) < (p : ℚ) ^ (expFn p + 1) := by
    calc (1 : ℚ) < (p : ℚ) := by linarith
      _ = (p : ℚ) ^ 1 := (pow_one _).symm
      _ ≤ (p : ℚ) ^ (expFn p + 1) := pow_le_pow_right₀ (by linarith) (by omega)
  rw [le_div_iff₀ (by linarith)]
  linarith

private lemma headProd_mono_subset (expFn : ℕ → ℕ) {S T : Finset ℕ}
    (hsub : S ⊆ T) (hT : ∀ p ∈ T, 2 ≤ p) :
    ∏ p ∈ S, ((p : ℚ) ^ (expFn p + 1) / ((p : ℚ) ^ (expFn p + 1) - 1)) ≤
      ∏ p ∈ T, ((p : ℚ) ^ (expFn p + 1) / ((p : ℚ) ^ (expFn p + 1) - 1)) := by
  have h_eq :
      ∏ p ∈ T, ((p : ℚ) ^ (expFn p + 1) / ((p : ℚ) ^ (expFn p + 1) - 1)) =
      (∏ p ∈ T \ S, ((p : ℚ) ^ (expFn p + 1) / ((p : ℚ) ^ (expFn p + 1) - 1))) *
      (∏ p ∈ S, ((p : ℚ) ^ (expFn p + 1) / ((p : ℚ) ^ (expFn p + 1) - 1))) :=
    (Finset.prod_sdiff hsub).symm
  have h_sdiff_ge1 :
      (1 : ℚ) ≤ ∏ p ∈ T \ S, ((p : ℚ) ^ (expFn p + 1) / ((p : ℚ) ^ (expFn p + 1) - 1)) := by
    calc (1 : ℚ) = ∏ _p ∈ T \ S, (1 : ℚ) := Finset.prod_const_one.symm
      _ ≤ ∏ p ∈ T \ S, ((p : ℚ) ^ (expFn p + 1) / ((p : ℚ) ^ (expFn p + 1) - 1)) :=
          Finset.prod_le_prod (fun _ _ => zero_le_one)
            (fun p hp => headFactor_ge_one_of_exp expFn (hT p (Finset.mem_sdiff.mp hp).1))
  have hS_pos :
      (0 : ℚ) < ∏ p ∈ S, ((p : ℚ) ^ (expFn p + 1) / ((p : ℚ) ^ (expFn p + 1) - 1)) :=
    Finset.prod_pos fun p hp =>
      lt_of_lt_of_le zero_lt_one (headFactor_ge_one_of_exp expFn (hT p (hsub hp)))
  calc ∏ p ∈ S, ((p : ℚ) ^ (expFn p + 1) / ((p : ℚ) ^ (expFn p + 1) - 1))
      = 1 * ∏ p ∈ S, ((p : ℚ) ^ (expFn p + 1) / ((p : ℚ) ^ (expFn p + 1) - 1)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h_sdiff_ge1 (le_of_lt hS_pos)
    _ = _ := h_eq.symm

/-- Explicit list of all 51 primes in `[7, 251]`. -/
private def primes_7_251_list : List ℕ :=
  [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, (42 + 1), 47, 53, 59, (60 + 1),
   67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131,
   137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199,
   211, 223, 227, 229, 233, 239, 241, 251]

private def checkPrimes7_251 : ℕ → Bool
  | 0 => true
  | n + 1 =>
    (if decide (7 ≤ n) &&
        (n == 7 || n == 11 || n == 13 ||
          (n % 2 != 0 && n % 3 != 0 && n % 5 != 0 && n % 7 != 0 && n % 11 != 0 && n % 13 != 0))
     then primes_7_251_list.contains n
     else true) && checkPrimes7_251 n

private lemma checkPrimes7_251_sound :
    ∀ bound : ℕ, checkPrimes7_251 bound = true →
      ∀ p < bound, 7 ≤ p →
        (p = 7 ∨ p = 11 ∨ p = 13 ∨
          (p % 2 ≠ 0 ∧ p % 3 ≠ 0 ∧ p % 5 ≠ 0 ∧ p % 7 ≠ 0 ∧ p % 11 ≠ 0 ∧ p % 13 ≠ 0)) →
        p ∈ primes_7_251_list
  | 0, _, p, hp, _, _ => by omega
  | n + 1, hcheck, p, hp, hp7, hcond => by
    unfold checkPrimes7_251 at hcheck
    simp only [Bool.and_eq_true] at hcheck
    rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hlt | rfl
    · exact checkPrimes7_251_sound n hcheck.2 p hlt hp7 hcond
    · have h1 := hcheck.1
      have hcond_b :
          (p == 7 || p == 11 || p == 13 ||
            (p % 2 != 0 && p % 3 != 0 && p % 5 != 0 && p % 7 != 0 && p % 11 != 0 && p % 13 != 0)) = true := by
        rcases hcond with rfl | rfl | rfl | ⟨h2, h3, h5, h7, h11, h13⟩
        · decide
        · decide
        · decide
        · simp [h3, h5, h7, h11, h13]; omega
      simp only [hp7, decide_true, hcond_b, and_self, ↓reduceIte] at h1
      exact List.contains_iff_mem.mp h1

set_option maxRecDepth 2048 in
private lemma checkPrimes7_251_ok : checkPrimes7_251 252 = true := by decide

private lemma primes_7_251_sub :
    Finset.filter (fun p => Nat.Prime p) (Finset.Icc 7 251) ⊆ primes_7_251_list.toFinset := by
  intro p hp
  rw [Finset.mem_filter] at hp
  have hlo := (Finset.mem_Icc.mp hp.1).1
  have hhi := (Finset.mem_Icc.mp hp.1).2
  apply List.mem_toFinset.mpr
  apply checkPrimes7_251_sound 252 checkPrimes7_251_ok p (by omega) hlo
  by_cases h7 : p = 7
  · exact Or.inl h7
  by_cases h11 : p = 11
  · exact Or.inr (Or.inl h11)
  by_cases h13 : p = 13
  · exact Or.inr (Or.inr (Or.inl h13))
  have hge17 : 17 ≤ p := by
    have hp_prime := hp.2
    have hnot : p ≠ 8 ∧ p ≠ 9 ∧ p ≠ 10 ∧ p ≠ 12 ∧ p ≠ 14 ∧ p ≠ 15 ∧ p ≠ 16 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (rintro rfl; exact absurd hp_prime (by decide))
    omega
  exact Or.inr (Or.inr (Or.inr (prime_ge17_not_dvd_small hp.2 hge17)))

private lemma head_product_bound_div3_7_251_tight :
    ∏ p ∈ primes_7_251_list.toFinset, headFactor true p < 1000381952 / 1000000000 := by
  have h := headProd_lt_of_nat (headExpFloor true) (L := primes_7_251_list)
    (num := 1000381952) (den := 1000000000) (by decide) (by decide) (by decide) (by decide)
  exact h

private lemma head_product_bound_div3_cert_7_251 :
    ∏ p ∈ primes_7_251_list.toFinset, headFactorCert true p < 10002823281 / 10000000000 := by
  have h := headProd_lt_of_nat (headExpFloorCert true) (L := primes_7_251_list)
    (num := 10002823281) (den := 10000000000) (by decide) (by decide) (by decide) (by decide)
  exact h

/-- Worst-case 1-exempt-prime correction-factor ratio for `p ∈ [11, 251]` (excluding `p = 7`):
    achieved at `p₀ = 31`, where `headFactor false 31 / headFactor true 31 = 954305 / 954273`. -/
private lemma headFactor_exempt_ratio_le_31 {p : ℕ} (hp : p ∈ primes_7_251_list) (hp7 : p ≠ 7) :
    headFactor false p ≤ (954305 / 954273 : ℚ) * headFactor true p := by
  have hcheck :
      ∀ q ∈ primes_7_251_list, q ≠ 7 →
        954273 * q ^ (headExpFloor false q + 1) * (q ^ (headExpFloor true q + 1) - 1) ≤
          954305 * q ^ (headExpFloor true q + 1) * (q ^ (headExpFloor false q + 1) - 1) := by
    decide
  have hnat := hcheck p hp hp7
  have hp_ge2 : 2 ≤ p := (by decide : ∀ q ∈ primes_7_251_list, 2 ≤ q) p hp
  have h1 : 1 < p ^ (headExpFloor false p + 1) :=
    one_lt_pow₀ (by omega : 1 < p) (Nat.succ_ne_zero _)
  have h2 : 1 < p ^ (headExpFloor true p + 1) :=
    one_lt_pow₀ (by omega : 1 < p) (Nat.succ_ne_zero _)
  have hden1 : (0 : ℚ) < (p : ℚ) ^ (headExpFloor false p + 1) - 1 := by
    have : (1 : ℚ) < (p : ℚ) ^ (headExpFloor false p + 1) := by exact_mod_cast h1
    linarith
  have hden2 : (0 : ℚ) < (p : ℚ) ^ (headExpFloor true p + 1) - 1 := by
    have : (1 : ℚ) < (p : ℚ) ^ (headExpFloor true p + 1) := by exact_mod_cast h2
    linarith
  have hq :
      (954273 : ℚ) * (p : ℚ) ^ (headExpFloor false p + 1) *
        ((p : ℚ) ^ (headExpFloor true p + 1) - 1) ≤
      (954305 : ℚ) * (p : ℚ) ^ (headExpFloor true p + 1) *
        ((p : ℚ) ^ (headExpFloor false p + 1) - 1) := by
    have h' :
        ((954273 * p ^ (headExpFloor false p + 1) * (p ^ (headExpFloor true p + 1) - 1) : ℕ) : ℚ) ≤
        ((954305 * p ^ (headExpFloor true p + 1) * (p ^ (headExpFloor false p + 1) - 1) : ℕ) : ℚ) := by
      exact_mod_cast hnat
    have hsub1 : ((p ^ (headExpFloor false p + 1) - 1 : ℕ) : ℚ) =
        (p : ℚ) ^ (headExpFloor false p + 1) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_one]
    have hsub2 : ((p ^ (headExpFloor true p + 1) - 1 : ℕ) : ℚ) =
        (p : ℚ) ^ (headExpFloor true p + 1) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_one]
    simpa [Nat.cast_mul, Nat.cast_pow, hsub1, hsub2] using h'
  unfold headFactor
  rw [div_le_iff₀ hden1]
  have hmul :
      (954305 / 954273 : ℚ) *
          ((p : ℚ) ^ (headExpFloor true p + 1) / ((p : ℚ) ^ (headExpFloor true p + 1) - 1)) *
          ((p : ℚ) ^ (headExpFloor false p + 1) - 1) =
        ((954305 : ℚ) * (p : ℚ) ^ (headExpFloor true p + 1) *
            ((p : ℚ) ^ (headExpFloor false p + 1) - 1)) /
          ((954273 : ℚ) * ((p : ℚ) ^ (headExpFloor true p + 1) - 1)) := by
    field_simp [hden2.ne']
  rw [hmul, le_div_iff₀ (mul_pos (by norm_num) hden2)]
  linarith

/-- Certified-floor worst-case 1-exempt-prime correction-factor ratio for `p ∈ [11, 251]`
    (excluding `p = 7`): also achieved at `p₀ = 31` (`954305 / 954273`). -/
private lemma headFactorCert_exempt_ratio_le_31 {p : ℕ} (hp : p ∈ primes_7_251_list) (hp7 : p ≠ 7) :
    headFactorCert false p ≤ (954305 / 954273 : ℚ) * headFactorCert true p := by
  have hcheck :
      ∀ q ∈ primes_7_251_list, q ≠ 7 →
        954273 * q ^ (headExpFloorCert false q + 1) * (q ^ (headExpFloorCert true q + 1) - 1) ≤
          954305 * q ^ (headExpFloorCert true q + 1) * (q ^ (headExpFloorCert false q + 1) - 1) := by
    decide
  have hnat := hcheck p hp hp7
  have hp_ge2 : 2 ≤ p := (by decide : ∀ q ∈ primes_7_251_list, 2 ≤ q) p hp
  have h1 : 1 < p ^ (headExpFloorCert false p + 1) :=
    one_lt_pow₀ (by omega : 1 < p) (Nat.succ_ne_zero _)
  have h2 : 1 < p ^ (headExpFloorCert true p + 1) :=
    one_lt_pow₀ (by omega : 1 < p) (Nat.succ_ne_zero _)
  have hden1 : (0 : ℚ) < (p : ℚ) ^ (headExpFloorCert false p + 1) - 1 := by
    have : (1 : ℚ) < (p : ℚ) ^ (headExpFloorCert false p + 1) := by exact_mod_cast h1
    linarith
  have hden2 : (0 : ℚ) < (p : ℚ) ^ (headExpFloorCert true p + 1) - 1 := by
    have : (1 : ℚ) < (p : ℚ) ^ (headExpFloorCert true p + 1) := by exact_mod_cast h2
    linarith
  have hq :
      (954273 : ℚ) * (p : ℚ) ^ (headExpFloorCert false p + 1) *
        ((p : ℚ) ^ (headExpFloorCert true p + 1) - 1) ≤
      (954305 : ℚ) * (p : ℚ) ^ (headExpFloorCert true p + 1) *
        ((p : ℚ) ^ (headExpFloorCert false p + 1) - 1) := by
    have h' :
        ((954273 * p ^ (headExpFloorCert false p + 1) * (p ^ (headExpFloorCert true p + 1) - 1) : ℕ) : ℚ) ≤
        ((954305 * p ^ (headExpFloorCert true p + 1) * (p ^ (headExpFloorCert false p + 1) - 1) : ℕ) : ℚ) := by
      exact_mod_cast hnat
    have hsub1 : ((p ^ (headExpFloorCert false p + 1) - 1 : ℕ) : ℚ) =
        (p : ℚ) ^ (headExpFloorCert false p + 1) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_one]
    have hsub2 : ((p ^ (headExpFloorCert true p + 1) - 1 : ℕ) : ℚ) =
        (p : ℚ) ^ (headExpFloorCert true p + 1) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_pow, Nat.cast_one]
    simpa [Nat.cast_mul, Nat.cast_pow, hsub1, hsub2] using h'
  unfold headFactorCert
  rw [div_le_iff₀ hden1]
  have hmul :
      (954305 / 954273 : ℚ) *
          ((p : ℚ) ^ (headExpFloorCert true p + 1) / ((p : ℚ) ^ (headExpFloorCert true p + 1) - 1)) *
          ((p : ℚ) ^ (headExpFloorCert false p + 1) - 1) =
        ((954305 : ℚ) * (p : ℚ) ^ (headExpFloorCert true p + 1) *
            ((p : ℚ) ^ (headExpFloorCert false p + 1) - 1)) /
          ((954273 : ℚ) * ((p : ℚ) ^ (headExpFloorCert true p + 1) - 1)) := by
    field_simp [hden2.ne']
  rw [hmul, le_div_iff₀ (mul_pos (by norm_num) hden2)]
  linarith

/-- Generic 1-exempt-prime head-product inequality: if every `p ∈ S \ {p₀}` has
    `f p ≤ g p` and `p₀` (when in `S`) has `f p₀ ≤ R * g p₀` with `1 ≤ R`, then
    `∏ p ∈ S, f p ≤ R * ∏ p ∈ S, g p`. -/
private lemma prod_le_one_exempt {S : Finset ℕ} {f g : ℕ → ℚ} {p₀ : ℕ} {R : ℚ}
    (hR : 1 ≤ R)
    (hf_nonneg : ∀ p ∈ S, 0 ≤ f p)
    (hg_nonneg : ∀ p ∈ S, 0 ≤ g p)
    (hnormal : ∀ p ∈ S, p ≠ p₀ → f p ≤ g p)
    (hexempt : p₀ ∈ S → f p₀ ≤ R * g p₀) :
    ∏ p ∈ S, f p ≤ R * ∏ p ∈ S, g p := by
  by_cases hp₀ : p₀ ∈ S
  · have hsplit_f : ∏ p ∈ S, f p = f p₀ * ∏ p ∈ S.erase p₀, f p :=
      (Finset.mul_prod_erase S f hp₀).symm
    have hsplit_g : ∏ p ∈ S, g p = g p₀ * ∏ p ∈ S.erase p₀, g p :=
      (Finset.mul_prod_erase S g hp₀).symm
    have hrest : ∏ p ∈ S.erase p₀, f p ≤ ∏ p ∈ S.erase p₀, g p :=
      Finset.prod_le_prod
        (fun p hp => hf_nonneg p (Finset.mem_erase.mp hp).2)
        (fun p hp => hnormal p (Finset.mem_erase.mp hp).2 (Finset.mem_erase.mp hp).1)
    have hrest_nonneg : 0 ≤ ∏ p ∈ S.erase p₀, f p :=
      Finset.prod_nonneg (fun p hp => hf_nonneg p (Finset.mem_erase.mp hp).2)
    have hRg_nonneg : 0 ≤ R * g p₀ :=
      mul_nonneg (le_trans zero_le_one hR) (hg_nonneg p₀ hp₀)
    rw [hsplit_f, hsplit_g, ← mul_assoc]
    exact mul_le_mul (hexempt hp₀) hrest hrest_nonneg hRg_nonneg
  · have hall : ∏ p ∈ S, f p ≤ ∏ p ∈ S, g p :=
      Finset.prod_le_prod hf_nonneg (fun p hp => hnormal p hp (fun h => hp₀ (h ▸ hp)))
    have hg_prod_nonneg : 0 ≤ ∏ p ∈ S, g p := Finset.prod_nonneg hg_nonneg
    calc ∏ p ∈ S, f p
        ≤ 1 * ∏ p ∈ S, g p := by simpa only [one_mul] using hall
      _ ≤ R * ∏ p ∈ S, g p := mul_le_mul_of_nonneg_right hR hg_prod_nonneg

private lemma qpn_head_exp_floor_true_of_mod3 {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) (hmod3 : p % 3 = 1 → 4 ≤ N.factorization p) :
    headExpFloor true p ≤ N.factorization p := by
  unfold headExpFloor
  split_ifs with h85 h83 h31
  · exact val_ge_6_of_mod8_5 h_qpn hp h85
  · have hge2 := qpn_factorization_ge_two h_qpn hp
    have h4 := qpn_exp_mod8_3 h_qpn hp h83
    omega
  · simp only [Bool.true_and, decide_eq_true_eq] at h31
    exact hmod3 h31
  · exact qpn_factorization_ge_two h_qpn hp

/-- **Mod-9 (`N % 9 ∈ {1, 7}`) 1-exempt-prime head-product ceiling (`7 ≤ p ≤ 251`, base floors)**:
    wires `qpn_mod_nine_one_or_seven_unique_prime` into the `7 ≤ p ≤ 251` correction-factor
    product. Whenever `7 ∈ S → 4 ≤ v_7(N)` (covering `p₀ ≠ 7`, `7 ∤ N`, and `19 ∣ N` via
    `val_7_ge_4_of_div_19`), the head-product excess drops from `3,288.83 ppm` to at most
    `415.50 ppm` (`< 100041550 / 100000000`). -/
@[ualbf_core_theorem, ualbf_manifest_bound]
theorem head_product_bound_mod_nine_one_or_seven_ge7_251 {N : ℕ}
    (h_qpn : IsQuasiperfect N) (hmod : N % 9 = 1 ∨ N % 9 = 7)
    (S : Finset ℕ) (hS_sub : S ⊆ N.primeFactors)
    (hS_range : ∀ p ∈ S, 7 ≤ p ∧ p ≤ 251)
    (h7 : 7 ∈ S → 4 ≤ N.factorization 7) :
    ∏ p ∈ S, ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) <
      100041550 / 100000000 := by
  obtain ⟨p₀, _, _, _, hother, _⟩ :=
    UALBF.QPN.ValuationConservation.qpn_mod_nine_one_or_seven_unique_prime h_qpn hmod
  have hS_primes : S ⊆ primes_7_251_list.toFinset := by
    intro p hp
    apply primes_7_251_sub
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_Icc.mpr (hS_range p hp), (Nat.mem_primeFactors.mp (hS_sub hp)).1⟩
  have h1 :
      ∏ p ∈ S, ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) ≤
        (954305 / 954273 : ℚ) * ∏ p ∈ S, headFactor true p := by
    apply prod_le_one_exempt (p₀ := p₀) (by norm_num)
    · intro p hp
      exact le_of_lt (correction_factor_pos (Nat.mem_primeFactors.mp (hS_sub hp)).1)
    · intro p hp
      exact le_of_lt (headFactor_pos true (Nat.mem_primeFactors.mp (hS_sub hp)).1)
    · intro p hp hne
      exact correction_factor_le_pow_factor (Nat.mem_primeFactors.mp (hS_sub hp)).1
        (qpn_head_exp_floor_true_of_mod3 h_qpn (hS_sub hp) (fun h31 => hother p (hS_sub hp) hne h31))
    · intro hp₀S
      by_cases hp7 : p₀ = 7
      · subst hp7
        have hle := correction_factor_le_pow_factor (Nat.mem_primeFactors.mp (hS_sub hp₀S)).1
          (qpn_head_exp_floor_true_of_mod3 h_qpn (hS_sub hp₀S) (fun _ => h7 hp₀S))
        have hpos := le_of_lt (headFactor_pos true (Nat.mem_primeFactors.mp (hS_sub hp₀S)).1)
        calc ((7 ^ (N.factorization 7 + 1) : ℚ) / (7 ^ (N.factorization 7 + 1) - 1))
            ≤ headFactor true 7 := hle
          _ = 1 * headFactor true 7 := (one_mul _).symm
          _ ≤ (954305 / 954273 : ℚ) * headFactor true 7 :=
              mul_le_mul_of_nonneg_right (by norm_num) hpos
      · have hle_false := correction_factor_le_pow_factor (Nat.mem_primeFactors.mp (hS_sub hp₀S)).1
          (qpn_head_exp_floor_coprime3 h_qpn (hS_sub hp₀S))
        exact le_trans hle_false
          (headFactor_exempt_ratio_le_31 (List.mem_toFinset.mp (hS_primes hp₀S)) hp7)
  have h2 : ∏ p ∈ S, headFactor true p ≤ ∏ p ∈ primes_7_251_list.toFinset, headFactor true p :=
    headProd_mono_subset (headExpFloor true) hS_primes (by decide)
  have h3 := head_product_bound_div3_7_251_tight
  calc ∏ p ∈ S, ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1))
      ≤ (954305 / 954273 : ℚ) * ∏ p ∈ S, headFactor true p := h1
    _ ≤ (954305 / 954273 : ℚ) * ∏ p ∈ primes_7_251_list.toFinset, headFactor true p :=
        mul_le_mul_of_nonneg_left h2 (by norm_num)
    _ < (954305 / 954273 : ℚ) * (1000381952 / 1000000000) :=
        mul_lt_mul_of_pos_left h3 (by norm_num)
    _ < 100041550 / 100000000 := by norm_num

/-- Parameterized mod-9 (`N % 9 ∈ {1, 7}`) 1-exempt-prime head-product ceiling
    (`7 ≤ p ≤ 251`, certified floors), instantiated unconditionally in
    `QuasiperfectCerts/PrasadSunithaCert.lean`. -/
theorem head_product_bound_mod_nine_one_or_seven_cert_ge7_251_of_floor
    (h_floor : UALBF.QPN.ValuationOrder.checkFloorTable
      UALBF.QPN.ValuationOrder.improvedPrimeFloorTable = true)
    {N : ℕ}
    (h_qpn : IsQuasiperfect N) (hmod : N % 9 = 1 ∨ N % 9 = 7)
    (S : Finset ℕ) (hS_sub : S ⊆ N.primeFactors)
    (hS_range : ∀ p ∈ S, 7 ≤ p ∧ p ≤ 251)
    (h7 : 7 ∈ S → 4 ≤ N.factorization 7) :
    ∏ p ∈ S, ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) <
      1000315871 / 1000000000 := by
  obtain ⟨p₀, _, _, _, hother, _⟩ :=
    UALBF.QPN.ValuationConservation.qpn_mod_nine_one_or_seven_unique_prime h_qpn hmod
  have hS_primes : S ⊆ primes_7_251_list.toFinset := by
    intro p hp
    apply primes_7_251_sub
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_Icc.mpr (hS_range p hp), (Nat.mem_primeFactors.mp (hS_sub hp)).1⟩
  have hcert_le : ∀ p ∈ N.primeFactors,
      headCertFloorAux p UALBF.QPN.ValuationOrder.improvedPrimeFloorTable ≤ N.factorization p := by
    intro p hp
    exact headCertFloorAux_le_factorization h_qpn hp
      UALBF.QPN.ValuationOrder.improvedPrimeFloorTable
      (fun e he hmem =>
        UALBF.QPN.ValuationOrderCert.checkFloorTable_sound
          UALBF.QPN.ValuationOrder.improvedPrimeFloorTable h_floor e he h_qpn hmem)
  have h1 :
      ∏ p ∈ S, ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) ≤
        (954305 / 954273 : ℚ) * ∏ p ∈ S, headFactorCert true p := by
    apply prod_le_one_exempt (p₀ := p₀) (by norm_num)
    · intro p hp
      exact le_of_lt (correction_factor_pos (Nat.mem_primeFactors.mp (hS_sub hp)).1)
    · intro p hp
      have hp2 := (Nat.mem_primeFactors.mp (hS_sub hp)).1.two_le
      exact le_trans zero_le_one (headFactor_ge_one_of_exp (headExpFloorCert true) hp2)
    · intro p hp hne
      have hfloor : headExpFloorCert true p ≤ N.factorization p :=
        Nat.max_le.mpr
          ⟨qpn_head_exp_floor_true_of_mod3 h_qpn (hS_sub hp)
              (fun h31 => hother p (hS_sub hp) hne h31),
           hcert_le p (hS_sub hp)⟩
      exact correction_factor_le_pow_factor (Nat.mem_primeFactors.mp (hS_sub hp)).1 hfloor
    · intro hp₀S
      by_cases hp7 : p₀ = 7
      · subst hp7
        have hfloor : headExpFloorCert true 7 ≤ N.factorization 7 :=
          Nat.max_le.mpr
            ⟨qpn_head_exp_floor_true_of_mod3 h_qpn (hS_sub hp₀S) (fun _ => h7 hp₀S),
             hcert_le 7 (hS_sub hp₀S)⟩
        have hle := correction_factor_le_pow_factor (Nat.mem_primeFactors.mp (hS_sub hp₀S)).1 hfloor
        have hpos : (0 : ℚ) ≤ headFactorCert true 7 :=
          le_trans zero_le_one
            (headFactor_ge_one_of_exp (headExpFloorCert true) (by decide))
        calc ((7 ^ (N.factorization 7 + 1) : ℚ) / (7 ^ (N.factorization 7 + 1) - 1))
            ≤ headFactorCert true 7 := hle
          _ = 1 * headFactorCert true 7 := (one_mul _).symm
          _ ≤ (954305 / 954273 : ℚ) * headFactorCert true 7 :=
              mul_le_mul_of_nonneg_right (by norm_num) hpos
      · have hfloor_false : headExpFloorCert false p₀ ≤ N.factorization p₀ :=
          Nat.max_le.mpr
            ⟨qpn_head_exp_floor_coprime3 h_qpn (hS_sub hp₀S),
             hcert_le p₀ (hS_sub hp₀S)⟩
        have hle_false :=
          correction_factor_le_pow_factor (Nat.mem_primeFactors.mp (hS_sub hp₀S)).1 hfloor_false
        exact le_trans hle_false
          (headFactorCert_exempt_ratio_le_31 (List.mem_toFinset.mp (hS_primes hp₀S)) hp7)
  have h2 :
      ∏ p ∈ S, headFactorCert true p ≤ ∏ p ∈ primes_7_251_list.toFinset, headFactorCert true p :=
    headProd_mono_subset (headExpFloorCert true) hS_primes (by decide)
  have h3 := head_product_bound_div3_cert_7_251
  calc ∏ p ∈ S, ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1))
      ≤ (954305 / 954273 : ℚ) * ∏ p ∈ S, headFactorCert true p := h1
    _ ≤ (954305 / 954273 : ℚ) * ∏ p ∈ primes_7_251_list.toFinset, headFactorCert true p :=
        mul_le_mul_of_nonneg_left h2 (by norm_num)
    _ < (954305 / 954273 : ℚ) * (10002823281 / 10000000000) :=
        mul_lt_mul_of_pos_left h3 (by norm_num)
    _ < 1000315871 / 1000000000 := by norm_num

/-- Parameterized corollary for `N % 9 ∈ {1, 7}` and `7 ∤ N`. -/
theorem head_product_bound_mod_nine_not_div_7_ge7_251_of_floor
    (h_floor : UALBF.QPN.ValuationOrder.checkFloorTable
      UALBF.QPN.ValuationOrder.improvedPrimeFloorTable = true)
    {N : ℕ}
    (h_qpn : IsQuasiperfect N) (hmod : N % 9 = 1 ∨ N % 9 = 7) (h7 : ¬ (7 ∣ N))
    (S : Finset ℕ) (hS_sub : S ⊆ N.primeFactors)
    (hS_range : ∀ p ∈ S, 7 ≤ p ∧ p ≤ 251) :
    ∏ p ∈ S, ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) <
      1000315871 / 1000000000 :=
  head_product_bound_mod_nine_one_or_seven_cert_ge7_251_of_floor h_floor h_qpn hmod S hS_sub hS_range
    (fun h7S => False.elim (h7 (Nat.dvd_of_mem_primeFactors (hS_sub h7S))))

/-- Parameterized corollary for `N % 9 ∈ {1, 7}` and `19 ∣ N`. -/
theorem head_product_bound_mod_nine_div_19_ge7_251_of_floor
    (h_floor : UALBF.QPN.ValuationOrder.checkFloorTable
      UALBF.QPN.ValuationOrder.improvedPrimeFloorTable = true)
    {N : ℕ}
    (h_qpn : IsQuasiperfect N) (hmod : N % 9 = 1 ∨ N % 9 = 7) (h19 : 19 ∣ N)
    (S : Finset ℕ) (hS_sub : S ⊆ N.primeFactors)
    (hS_range : ∀ p ∈ S, 7 ≤ p ∧ p ≤ 251) :
    ∏ p ∈ S, ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) <
      1000315871 / 1000000000 :=
  head_product_bound_mod_nine_one_or_seven_cert_ge7_251_of_floor h_floor h_qpn hmod S hS_sub hS_range
    (fun h7S => val_7_ge_4_of_div_19 h_qpn (Nat.dvd_of_mem_primeFactors (hS_sub h7S)) h19)

end UALBF.QPN.AbundancyBound
