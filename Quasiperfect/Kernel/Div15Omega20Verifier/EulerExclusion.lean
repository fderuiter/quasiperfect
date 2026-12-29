import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import NumberTheory.EulerProduct
import Quasiperfect.Kernel.Div15Omega20Verifier.Sweeps
/-!
# Excluding `p_1 > 17` for `15 ∣ N, Ω(N) = 20` via Exact Euler Product Bound

Proves that any 7-prime quasiperfect number with `v_3(N) = 4`, `v_5(N) = 6`,
and `v_p(N) = 2` for all five remaining primes must have `17` among those five
primes (`div15_omega20_has_17`).

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.Div15Omega20

open Finset Nat
open UALBF
open NumberTheory.EulerProduct

/-- The 5 smallest admissible primes `> 17` with `p % 24 ∈ {17, 23}` not in
    `improvedPrimeFloorTable`. -/
private def gt17AdmissibleSet : Finset ℕ :=
  {41, 71, 89, 167, 239}

private lemma gt17AdmissibleSet_card : gt17AdmissibleSet.card = 5 := by decide

private lemma gt17AdmissibleSet_bounds :
    ∀ q ∈ gt17AdmissibleSet, 2 ≤ q ∧ q ≤ 239 := by decide

private lemma gt17_admissible_small {p : ℕ} (hp_lt : p < 240) (hp_gt17 : 17 < p)
    (hp_prime : p.Prime) (hmod : p % 24 = 17 ∨ p % 24 = 23)
    (htab : isTableExcluded p = false) :
    p ∈ gt17AdmissibleSet := by
  have hcases :
      p = 23 ∨ p = 41 ∨ p = 47 ∨ p = 65 ∨ p = 71 ∨ p = 89 ∨ p = 95 ∨
      p = 113 ∨ p = 119 ∨ p = 137 ∨ p = 143 ∨ p = 161 ∨ p = 167 ∨
      p = 185 ∨ p = 191 ∨ p = 209 ∨ p = 215 ∨ p = 233 ∨ p = 239 := by
    omega
  rcases hcases with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd htab (by decide)
  · decide
  · exact absurd htab (by decide)
  · exact absurd hp_prime (by norm_num)
  · decide
  · decide
  · exact absurd hp_prime (by norm_num)
  · exact absurd htab (by decide)
  · exact absurd hp_prime (by norm_num)
  · exact absurd htab (by decide)
  · exact absurd hp_prime (by norm_num)
  · exact absurd hp_prime (by norm_num)
  · decide
  · exact absurd hp_prime (by norm_num)
  · exact absurd htab (by decide)
  · exact absurd hp_prime (by norm_num)
  · exact absurd hp_prime (by norm_num)
  · exact absurd htab (by decide)
  · decide

private lemma gt17_euler_prod_le {S : Finset ℕ} (hcard : S.card ≤ 5)
    (hS : ∀ p ∈ S, p.Prime ∧ 17 < p ∧ (p % 24 = 17 ∨ p % 24 = 23) ∧
      isTableExcluded p = false) :
    ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) ≤
      ∏ p ∈ gt17AdmissibleSet, ((p : ℚ) / ((p : ℚ) - 1)) := by
  set T := gt17AdmissibleSet
  set I := S ∩ T
  set S_out := S \ I
  set T_rem := T \ I
  have hI_sub_S : I ⊆ S := Finset.inter_subset_left
  have hI_sub_T : I ⊆ T := Finset.inter_subset_right
  have h_prod_S :
      (∏ p ∈ S_out, ((p : ℚ) / ((p : ℚ) - 1))) * (∏ p ∈ I, ((p : ℚ) / ((p : ℚ) - 1))) =
        ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) :=
    Finset.prod_sdiff hI_sub_S
  have h_prod_T :
      (∏ p ∈ T_rem, ((p : ℚ) / ((p : ℚ) - 1))) * (∏ p ∈ I, ((p : ℚ) / ((p : ℚ) - 1))) =
        ∏ p ∈ T, ((p : ℚ) / ((p : ℚ) - 1)) :=
    Finset.prod_sdiff hI_sub_T
  have h_card_le : S_out.card ≤ T_rem.card := by
    have h1 : S_out.card + I.card = S.card := Finset.card_sdiff_add_card_eq_card hI_sub_S
    have h2 : T_rem.card + I.card = T.card := Finset.card_sdiff_add_card_eq_card hI_sub_T
    have hT5 : T.card = 5 := gt17AdmissibleSet_card
    omega
  have h_pivot_ge_1 : (1 : ℚ) ≤ (239 : ℚ) / ((239 : ℚ) - 1) := by norm_num
  have h_S_out_le :
      ∏ p ∈ S_out, ((p : ℚ) / ((p : ℚ) - 1)) ≤
        ((239 : ℚ) / ((239 : ℚ) - 1)) ^ S_out.card := by
    calc ∏ p ∈ S_out, ((p : ℚ) / ((p : ℚ) - 1))
        ≤ ∏ _p ∈ S_out, ((239 : ℚ) / ((239 : ℚ) - 1)) := by
          apply Finset.prod_le_prod
          · intro p hp
            have hpS : p ∈ S := (Finset.mem_sdiff.mp hp).1
            have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (hS p hpS).1.two_le
            exact div_nonneg (by linarith) (by linarith)
          · intro p hp
            have hpS : p ∈ S := (Finset.mem_sdiff.mp hp).1
            have hp_notI : p ∉ I := (Finset.mem_sdiff.mp hp).2
            have hp_notT : p ∉ T := fun hT => hp_notI (Finset.mem_inter.mpr ⟨hpS, hT⟩)
            obtain ⟨hp_prime, hgt17, hmod, htab⟩ := hS p hpS
            have hp_ge_240 : 240 ≤ p := by
              by_contra hlt
              exact hp_notT (gt17_admissible_small (by omega) hgt17 hp_prime hmod htab)
            exact euler_factor_le_of_le (b := 239) (by decide) (by omega)
      _ = ((239 : ℚ) / ((239 : ℚ) - 1)) ^ S_out.card := by rw [Finset.prod_const]
  have h_pow_le :
      ((239 : ℚ) / ((239 : ℚ) - 1)) ^ S_out.card ≤
        ((239 : ℚ) / ((239 : ℚ) - 1)) ^ T_rem.card :=
    pow_le_pow_right₀ h_pivot_ge_1 h_card_le
  have h_T_rem_ge :
      ((239 : ℚ) / ((239 : ℚ) - 1)) ^ T_rem.card ≤
        ∏ q ∈ T_rem, ((q : ℚ) / ((q : ℚ) - 1)) := by
    calc ((239 : ℚ) / ((239 : ℚ) - 1)) ^ T_rem.card
        = ∏ _q ∈ T_rem, ((239 : ℚ) / ((239 : ℚ) - 1)) := by rw [Finset.prod_const]
      _ ≤ ∏ q ∈ T_rem, ((q : ℚ) / ((q : ℚ) - 1)) := by
          apply Finset.prod_le_prod
          · intro _ _; linarith
          · intro q hq
            have hqT : q ∈ T := (Finset.mem_sdiff.mp hq).1
            obtain ⟨hq2, hq239⟩ := gt17AdmissibleSet_bounds q hqT
            exact euler_factor_le_of_le hq2 hq239
  have h_I_nonneg : (0 : ℚ) ≤ ∏ p ∈ I, ((p : ℚ) / ((p : ℚ) - 1)) := by
    apply Finset.prod_nonneg
    intro p hp
    have hpS : p ∈ S := hI_sub_S hp
    have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (hS p hpS).1.two_le
    exact div_nonneg (by linarith) (by linarith)
  rw [← h_prod_S, ← h_prod_T]
  exact mul_le_mul_of_nonneg_right (le_trans (le_trans h_S_out_le h_pow_le) h_T_rem_ge) h_I_nonneg

/-- Exact Euler product upper bound `31021860381 / 15575633920 < 2` over
    `{3, 5, 41, 71, 89, 167, 239}`. -/
private lemma gt17_euler_bound_lt_two :
    ((3 : ℚ) / ((3 : ℚ) - 1)) * ((5 : ℚ) / ((5 : ℚ) - 1)) *
      ∏ p ∈ gt17AdmissibleSet, ((p : ℚ) / ((p : ℚ) - 1)) < 2 := by
  unfold gt17AdmissibleSet
  norm_num

private lemma sigma_prime_pow_mul_pred_lt {p k : ℕ} (hp : p.Prime) :
    sigma (p ^ k) * (p - 1) < p * p ^ k := by
  rw [sigma_prime_pow_eq_sum hp]
  have hp1 : 1 ≤ p := hp.one_le
  have hgeom : (∑ i ∈ Finset.range (k + 1), p ^ i) * (p - 1) + 1 = p ^ (k + 1) := by
    induction k with
    | zero =>
      simp only [zero_add, Finset.sum_range_one, pow_zero, one_mul, pow_one]
      omega
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, add_assoc, add_comm (p ^ (k + 1) * (p - 1)) 1,
          ← add_assoc, ih]
      have h1 : p ^ (k + 1) + p ^ (k + 1) * (p - 1) = p ^ (k + 1) * p := by
        calc p ^ (k + 1) + p ^ (k + 1) * (p - 1)
            = p ^ (k + 1) * (1 + (p - 1)) := by ring
          _ = p ^ (k + 1) * p := by congr 1; omega
      rw [h1, ← pow_succ]
  rw [_root_.pow_succ'] at hgeom
  omega

private lemma prod_ratio_gt_two {N : ℕ} (h_qpn : IsQuasiperfect N) :
    (2 : ℚ) < ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := by
  have hN_ne : N ≠ 0 := h_qpn.1.ne'
  have hN_pos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast h_qpn.1
  have h_sig_prod :
      sigma N = ∏ p ∈ N.primeFactors, sigma (p ^ (N.factorization p)) := by
    classical
    have h_sub : ∀ T : Finset ℕ, T ⊆ N.primeFactors →
        sigma (∏ p ∈ T, p ^ (N.factorization p)) =
          ∏ p ∈ T, sigma (p ^ (N.factorization p)) := by
      intro T
      induction T using Finset.induction with
      | empty => intro _; simp [sigma]
      | @insert p s hps ih =>
        intro hs_sub
        have hp_mem : p ∈ N.primeFactors := hs_sub (Finset.mem_insert_self p s)
        have hs_mem : s ⊆ N.primeFactors := fun x hx => hs_sub (Finset.mem_insert_of_mem hx)
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
        have hcop : Nat.Coprime (p ^ (N.factorization p))
            (∏ q ∈ s, q ^ (N.factorization q)) := by
          apply Nat.Coprime.prod_right
          intro q hq
          apply Nat.Coprime.pow
          have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (hs_mem hq)
          exact (Nat.coprime_primes hp_prime hq_prime).mpr (fun heq => hps (heq ▸ hq))
        rw [Finset.prod_insert hps, Finset.prod_insert hps, ← ih hs_mem]
        exact Nat.Coprime.sum_divisors_mul hcop
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hN_ne]
    exact h_sub N.primeFactors (Subset.refl _)
  have h_le :
      (sigma N : ℚ) / (N : ℚ) ≤ ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := by
    have hN_prod_nat : N = ∏ p ∈ N.primeFactors, p ^ (N.factorization p) :=
      (Nat.prod_factorization_pow_eq_self hN_ne).symm
    have hN_prod_q : (N : ℚ) = ∏ p ∈ N.primeFactors, ((p : ℚ) ^ (N.factorization p)) := by
      conv_lhs => rw [hN_prod_nat]
      push_cast
      rfl
    rw [h_sig_prod, hN_prod_q, Nat.cast_prod, ← Finset.prod_div_distrib]
    apply Finset.prod_le_prod
    · intro p _
      positivity
    · intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_prime.two_le
      have hpk_pos : (0 : ℚ) < (p : ℚ) ^ (N.factorization p) := by positivity
      rw [div_le_div_iff₀ hpk_pos (by linarith)]
      have hlt := sigma_prime_pow_mul_pred_lt (k := N.factorization p) hp_prime
      have hlt_q : (sigma (p ^ N.factorization p) : ℚ) * ((p - 1 : ℕ) : ℚ) <
          (p : ℚ) * (p : ℚ) ^ N.factorization p := by exact_mod_cast hlt
      rw [Nat.cast_sub hp_prime.one_le, Nat.cast_one] at hlt_q
      linarith
  have h_gt : (2 : ℚ) < (sigma N : ℚ) / (N : ℚ) := by
    rw [h_qpn.2, lt_div_iff₀ hN_pos]
    push_cast
    linarith
  linarith

lemma div15_omega20_has_17
    (h_floor : UALBF.QPN.ValuationOrder.checkFloorTable UALBF.QPN.ValuationOrder.improvedPrimeFloorTable = true)
    {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∈ N.primeFactors) (h5 : 5 ∈ N.primeFactors)
    (hcard : N.primeFactors.card = 7)
    (hv_rest : ∀ p ∈ (N.primeFactors.erase 3).erase 5, N.factorization p = 2) :
    17 ∈ (N.primeFactors.erase 3).erase 5 := by
  by_contra h17_not
  have h3_dvd : 3 ∣ N := Nat.dvd_of_mem_primeFactors h3
  have h5_mem_erase : 5 ∈ N.primeFactors.erase 3 := Finset.mem_erase.mpr ⟨by decide, h5⟩
  set R := (N.primeFactors.erase 3).erase 5
  have hR_card : R.card = 5 := by
    rw [Finset.card_erase_of_mem h5_mem_erase, Finset.card_erase_of_mem h3]
    omega
  have hR_adm : ∀ p ∈ R, p.Prime ∧ 17 < p ∧ (p % 24 = 17 ∨ p % 24 = 23) ∧
      isTableExcluded p = false := by
    intro p hp
    have hp_e3 : p ∈ N.primeFactors.erase 3 := Finset.mem_of_mem_erase hp
    have hp_ne3 : p ≠ 3 := (Finset.mem_erase.mp hp_e3).1
    have hp_mem : p ∈ N.primeFactors := (Finset.mem_erase.mp hp_e3).2
    obtain ⟨hp_prime, hmod24, htab⟩ :=
      qpn_admissible_of_val_eq_2 h_floor h_qpn h3_dvd hp_mem hp_ne3 (hv_rest p hp)
    have hp_ne17 : p ≠ 17 := fun h => h17_not (h ▸ hp)
    have hgt17 : 17 < p := by omega
    exact ⟨hp_prime, hgt17, hmod24, htab⟩
  have h_prod_split :
      ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) =
        ((3 : ℚ) / ((3 : ℚ) - 1)) * ((5 : ℚ) / ((5 : ℚ) - 1)) *
          ∏ p ∈ R, ((p : ℚ) / ((p : ℚ) - 1)) := by
    rw [← Finset.mul_prod_erase N.primeFactors (fun p => ((p : ℚ) / ((p : ℚ) - 1))) h3,
        ← Finset.mul_prod_erase (N.primeFactors.erase 3)
            (fun p => ((p : ℚ) / ((p : ℚ) - 1))) h5_mem_erase,
        mul_assoc]
    simp only [Nat.cast_ofNat]
    rfl
  have h_le :
      ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) ≤
        ((3 : ℚ) / ((3 : ℚ) - 1)) * ((5 : ℚ) / ((5 : ℚ) - 1)) *
          ∏ p ∈ gt17AdmissibleSet, ((p : ℚ) / ((p : ℚ) - 1)) := by
    rw [h_prod_split]
    exact mul_le_mul_of_nonneg_left (gt17_euler_prod_le (by omega) hR_adm) (by norm_num)
  have h_gt2 := prod_ratio_gt_two h_qpn
  linarith [gt17_euler_bound_lt_two]

end UALBF.QPN.Div15Omega20
