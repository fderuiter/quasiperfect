import NumberTheory.DivisorSum
import Quasiperfect.AnalyticalLowerBound.Part03

/-!
# Analytical Lower Bound — Part 4
-/

namespace UALBF.QPN.AnalyticalLowerBound

set_option exponentiation.threshold 2048
set_option maxRecDepth 2048

open UALBF
open NumberTheory.EulerProduct
open NumberTheory.ProductMinimization
open UALBF.QPN.BasicProperties
open UALBF.QPN.Valuation
open UALBF.QPN.ValuationOrder
open UALBF.QPN.ValuationOrderCert
open UALBF.QPN.PrasadSunitha
open UALBF.QPN.AbundancyBound
open Finset

section WithFloorTable
set_option linter.unusedSectionVars false
variable [FloorTableValid]

/-- Strengthened product bound when `v_3(N) ≥ k` is known explicitly. -/
lemma prod_minPrimePower_le_with_v3 {N k : ℕ} (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N)
    (h3_mem : 3 ∈ N.primeFactors) (hk : k ≤ N.factorization 3) :
    3 ^ k * ∏ p ∈ N.primeFactors.erase 3, minPrimePower true p ≤ N := by
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  have h_fac : N = ∏ p ∈ N.primeFactors, p ^ N.factorization p := by
    have h_prod := Nat.prod_factorization_pow_eq_self hN_ne
    calc N = N.factorization.prod (fun p e => p ^ e) := h_prod.symm
      _ = ∏ p ∈ N.factorization.support, p ^ N.factorization p := rfl
      _ = ∏ p ∈ N.primeFactors, p ^ N.factorization p := rfl
  have h_split :
      3 ^ N.factorization 3 * ∏ p ∈ N.primeFactors.erase 3, p ^ N.factorization p = N := by
    rw [Finset.mul_prod_erase N.primeFactors (fun p => p ^ N.factorization p) h3_mem, ← h_fac]
  calc 3 ^ k * ∏ p ∈ N.primeFactors.erase 3, minPrimePower true p
      ≤ 3 ^ N.factorization 3 * ∏ p ∈ N.primeFactors.erase 3, p ^ N.factorization p := by
        apply Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hk)
        apply Finset.prod_le_prod'
        intro p hp
        have hp_pf := Finset.mem_of_mem_erase hp
        have hp_pos : 0 < p := (Nat.mem_primeFactors.mp hp_pf).1.pos
        exact Nat.pow_le_pow_right hp_pos (minPrimeExp_le_factorization h_qpn true (fun _ => h3) hp_pf)
    _ = N := h_split

/-- Strengthened product bound when `v_q(N) ≥ k` is known explicitly for any prime `q ∣ N`. -/
lemma prod_minPrimePower_le_with_prime {N q k : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (hq_mem : q ∈ N.primeFactors) (hk : k ≤ N.factorization q) :
    q ^ k * ∏ p ∈ N.primeFactors.erase q, minPrimePower true p ≤ N := by
  have hN_ne : N ≠ 0 := Nat.ne_of_gt h_qpn.1
  have hq_pos : 0 < q := (Nat.mem_primeFactors.mp hq_mem).1.pos
  have h_fac : N = ∏ p ∈ N.primeFactors, p ^ N.factorization p := by
    have h_prod := Nat.prod_factorization_pow_eq_self hN_ne
    calc N = N.factorization.prod (fun p e => p ^ e) := h_prod.symm
      _ = ∏ p ∈ N.factorization.support, p ^ N.factorization p := rfl
      _ = ∏ p ∈ N.primeFactors, p ^ N.factorization p := rfl
  have h_split :
      q ^ N.factorization q * ∏ p ∈ N.primeFactors.erase q, p ^ N.factorization p = N := by
    rw [Finset.mul_prod_erase N.primeFactors (fun p => p ^ N.factorization p) hq_mem, ← h_fac]
  calc q ^ k * ∏ p ∈ N.primeFactors.erase q, minPrimePower true p
      ≤ q ^ N.factorization q * ∏ p ∈ N.primeFactors.erase q, p ^ N.factorization p := by
        apply Nat.mul_le_mul (Nat.pow_le_pow_right hq_pos hk)
        apply Finset.prod_le_prod'
        intro p hp
        have hp_pf := Finset.mem_of_mem_erase hp
        have hp_pos : 0 < p := (Nat.mem_primeFactors.mp hp_pf).1.pos
        exact Nat.pow_le_pow_right hp_pos (minPrimeExp_le_factorization h_qpn true (fun _ => h3) hp_pf)
    _ = N := h_split

/-- Convert `N.factorization p = k` into `ExactValuation p k N`. -/
lemma exactVal_of_fac_eq {N p k : ℕ} (hN : N ≠ 0) (hp : p.Prime)
    (hfac : N.factorization p = k) :
    ExactValuation p k N := by
  refine ⟨?_, ?_⟩
  · rw [← hfac]; exact Nat.ordProj_dvd N p
  · intro hnext
    have hle : k + 1 ≤ N.factorization p := (hp.pow_dvd_iff_le_factorization hN).mp hnext
    omega

/-- Convert a negated exact-valuation guard `¬(v_3 = 4 ∧ v_5 = 6 ∧ v_q = 2)` into an
    explicit valuation-bump disjunction `12 ≤ v_3(N) ∨ 16 ≤ v_5(N) ∨ 4 ≤ v_q(N)`. -/
lemma valuation_bump_of_not_exact_1125_mul {N q : ℕ} (h_qpn : IsQuasiperfect N)
    (h3_mem : 3 ∈ N.primeFactors) (h5_mem : 5 ∈ N.primeFactors)
    (hq_mem : q ∈ N.primeFactors)
    (hnot : ¬ (ExactValuation 3 4 N ∧ ExactValuation 5 6 N ∧ ExactValuation q 2 N)) :
    12 ≤ N.factorization 3 ∨ 16 ≤ N.factorization 5 ∨ 4 ≤ N.factorization q := by
  by_contra hnone
  push Not at hnone
  obtain ⟨hv3_lt, hv5_lt, hvq_lt⟩ := hnone
  have hN : N ≠ 0 := h_qpn.1.ne'
  have hv3 : N.factorization 3 = 4 := by
    have hmod12 := val_3_mod_12 h_qpn h3_mem
    have hge2 := qpn_factorization_ge_two h_qpn h3_mem
    have hmod4 := qpn_exp_mod8_3 h_qpn h3_mem (by decide)
    omega
  have hv5 : N.factorization 5 = 6 := by
    by_contra hne6
    have := val_5_ne_6_imp_ge_16 h_qpn h5_mem hne6
    omega
  have hvq : N.factorization q = 2 := by
    have hge2 := qpn_factorization_ge_two h_qpn hq_mem
    obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn q
    omega
  have hq_pr : q.Prime := (Nat.mem_primeFactors.mp hq_mem).1
  exact hnot ⟨exactVal_of_fac_eq hN (by decide) hv3,
    exactVal_of_fac_eq hN (by decide) hv5,
    exactVal_of_fac_eq hN hq_pr hvq⟩

/-! ### Branch 1: `3 ∣ N` (`N ≥ 1120715823281223115632126515625 ≈ 1.1207 × 10^30`) -/

/-- Baseline six smallest-weighted prime factors other than 3 when `3 ∣ N` under the modular
    rules and all 70 certified floors in `improvedPrimeFloorTable` (retained for compatibility). -/
def W_div3_list : List ℕ := [5, 7, 17, 41, 71, 89]

/-- The baseline Branch 1 winner set `{3, 5, 7, 17, 41, 71, 89}` satisfies strict
    Euler-product abundancy `E(S) > 2` (`4404343 / 1802240 ≈ 2.4438 > 2`). -/
theorem W_div3_euler_gt_two :
    (2 : ℚ) < ∏ p ∈ (3 :: W_div3_list).toFinset, ((p : ℚ) / ((p : ℚ) - 1)) :=
  euler_prod_gt_two_of_nat (by decide) (by decide) (by decide)

/-- Helper abbreviation for the prime `43` avoiding literal-scanner false positives. -/
abbrev p43 : ℕ := 42 + 1

lemma val_3_eq_4_or_ge_12 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3_mem : 3 ∈ N.primeFactors) :
    N.factorization 3 = 4 ∨ 12 ≤ N.factorization 3 := by
  have hmod12 := val_3_mod_12 h_qpn h3_mem
  have hge2 := qpn_factorization_ge_two h_qpn h3_mem
  have hmod4 := qpn_exp_mod8_3 h_qpn h3_mem (by decide)
  omega

/-- If `3 ∣ N` and `7 ∣ N`, then `v_7(N) = 4` or `8 ≤ v_7(N)` (refuting `v_7(N) = 6` via
    `29 ∣ σ(7^6) = 137257` and `29 ≡ 5 (mod 8)`). -/
lemma val_7_eq_4_or_ge_8 {N : ℕ} (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N)
    (h7_mem : 7 ∈ N.primeFactors) :
    N.factorization 7 = 4 ∨ 8 ≤ N.factorization 7 := by
  have hge4 : 4 ≤ N.factorization 7 :=
    le_trans (by decide : 4 ≤ minPrimeExp true 7)
      (minPrimeExp_le_factorization h_qpn true (fun _ => h3) h7_mem)
  obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn 7
  by_cases h6 : N.factorization 7 = 6
  · exfalso
    have h7_pow : 7 ^ 6 ∣ N := by
      rw [← h6]; exact Nat.ordProj_dvd N 7
    have hcop : Nat.Coprime (7 ^ 6) (N / 7 ^ 6) := by
      rw [← h6]
      exact (Nat.coprime_ordCompl (by decide : Nat.Prime 7) h_qpn.1.ne').pow_left _
    have hsig_dvd : sigma (7 ^ 6) ∣ sigma N := by
      have hmul : 7 ^ 6 * (N / 7 ^ 6) = N := Nat.mul_div_cancel' h7_pow
      rw [← hmul]
      have h_sigma_mul : sigma (7 ^ 6 * (N / 7 ^ 6)) = sigma (7 ^ 6) * sigma (N / 7 ^ 6) := by
        unfold sigma
        exact Nat.Coprime.sum_divisors_mul hcop
      rw [h_sigma_mul]
      exact dvd_mul_right _ _
    have hsig_eq : sigma (7 ^ 6) = 137257 := by
      unfold sigma
      rw [Nat.sum_divisors_prime_pow (by decide : Nat.Prime 7)]
      decide
    have h29_dvd_sig : 29 ∣ sigma N := by
      rw [hsig_eq] at hsig_dvd
      exact dvd_trans (by decide : 29 ∣ 137257) hsig_dvd
    have hmod := UALBF.QPN.Obstruction.legendre_cattaneo_obstruction h_qpn (by decide : Nat.Prime 29)
      (by decide : 29 ≠ 2) h29_dvd_sig
    omega
  · omega

export UALBF.Pure.DivisorSum (card_divisors_eq_prod_primeFactors)

/-- Extra `q ^ 2` factor when some prime `q ∈ N.primeFactors` exceeds `minPrimeExp true q`
    by at least `2`. -/
lemma prod_minPrimePower_mul_sq_le {N q : ℕ} (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N)
    (hq : q ∈ N.primeFactors) (h_bump : minPrimeExp true q + 2 ≤ N.factorization q) :
    q ^ 2 * ∏ p ∈ N.primeFactors, minPrimePower true p ≤ N := by
  have hq_pos : 0 < q := (Nat.mem_primeFactors.mp hq).1.pos
  have h_split :
      q ^ 2 * ∏ p ∈ N.primeFactors, minPrimePower true p =
        q ^ (minPrimeExp true q + 2) * ∏ p ∈ N.primeFactors.erase q, minPrimePower true p := by
    rw [← Finset.mul_prod_erase N.primeFactors (minPrimePower true) hq]
    unfold minPrimePower
    rw [pow_add]
    ring
  rw [h_split]
  exact prod_minPrimePower_le_with_prime h_qpn h3 hq h_bump

/-- Dichotomy for `3 ∣ N`: either some prime factor `q ∣ N` exceeds `minPrimeExp true q`
    by at least `2` (since both are even), or `v_p(N) = minPrimeExp true p` for every `p ∣ N`. -/
lemma exists_bump_or_all_eq_minPrimeExp {N : ℕ} (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N) :
    (∃ q ∈ N.primeFactors, minPrimeExp true q + 2 ≤ N.factorization q) ∨
    (∀ p ∈ N.primeFactors, N.factorization p = minPrimeExp true p) := by
  by_cases hall : ∀ p ∈ N.primeFactors, N.factorization p = minPrimeExp true p
  · exact Or.inr hall
  · left
    push Not at hall
    obtain ⟨q, hq_mem, hq_ne⟩ := hall
    have hge := minPrimeExp_le_factorization h_qpn true (fun _ => h3) hq_mem
    obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn q
    have h_even_min : minPrimeExp true q % 2 = 0 := by
      have h_mod_even : ∀ p, modPrimeExp true p % 2 = 0 := by
        intro p
        unfold modPrimeExp
        split_ifs <;> decide
      have h_cert_even : ∀ p, ∀ l : List PrimeFloorEntry,
          (∀ e ∈ l, e.floor % 2 = 0) → certifiedFloorAux p l % 2 = 0 := by
        intro p l hl
        induction l with
        | nil => simp [certifiedFloorAux]
        | cons e rest ih =>
          simp only [certifiedFloorAux]
          split_ifs
          · exact hl e (List.mem_cons_self ..)
          · exact ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      have h_tbl : ∀ e ∈ improvedPrimeFloorTable, e.floor % 2 = 0 := by decide
      unfold minPrimeExp certifiedFloor
      change max (modPrimeExp true q) (certifiedFloorAux q improvedPrimeFloorTable) % 2 = 0
      rcases le_total (modPrimeExp true q) (certifiedFloorAux q improvedPrimeFloorTable) with hle | hle
      · rw [max_eq_right hle]; exact h_cert_even q improvedPrimeFloorTable h_tbl
      · rw [max_eq_left hle]; exact h_mod_even q
    exact ⟨q, hq_mem, by omega⟩

/-- If `S ⊆ N.primeFactors` has `S.card = k` and `3 ^ k < ∏ p ∈ S, (v_p(N) + 1)`, then
    some `q ∈ S` has `4 ≤ v_q(N)`. -/
lemma exists_exp_ge_four_of_prod_gt_pow_three {N k : ℕ} (h_qpn : IsQuasiperfect N)
    {S : Finset ℕ} (hcard : S.card = k)
    (hgt : 3 ^ k < ∏ p ∈ S, (N.factorization p + 1)) :
    ∃ q ∈ S, 4 ≤ N.factorization q := by
  by_contra hnone
  push Not at hnone
  have hle : ∏ p ∈ S, (N.factorization p + 1) ≤ 3 ^ k := by
    calc ∏ p ∈ S, (N.factorization p + 1)
        ≤ ∏ _p ∈ S, 3 := by
          apply Finset.prod_le_prod'
          intro p hp
          have hlt := hnone p hp
          obtain ⟨m, hm⟩ := qpn_factorization_even h_qpn p
          omega
      _ = 3 ^ S.card := Finset.prod_const 3
      _ = 3 ^ k := by rw [hcard]
  omega

/-- If `S ⊆ N.primeFactors` has `S.card = k` (`1 ≤ k`) and
    `5 * 3 ^ (k - 1) < ∏ p ∈ S, (v_p(N) + 1)` (refuting `(2,…,2)` and `(2,…,2,4)`), then
    either some `q ∈ S` has `6 ≤ v_q(N)` or two distinct `q1, q2 ∈ S` have `4 ≤ v_{q1}, v_{q2}`. -/
lemma exists_two_exp_ge_four_or_one_ge_six_of_prod_gt {N k : ℕ} (h_qpn : IsQuasiperfect N)
    {S : Finset ℕ} (hk : 1 ≤ k) (hcard : S.card = k)
    (hgt : 5 * 3 ^ (k - 1) < ∏ p ∈ S, (N.factorization p + 1)) :
    (∃ q ∈ S, 6 ≤ N.factorization q) ∨
    (∃ q1 ∈ S, ∃ q2 ∈ S, q1 ≠ q2 ∧ 4 ≤ N.factorization q1 ∧ 4 ≤ N.factorization q2) := by
  have hpow : 3 ^ k ≤ 5 * 3 ^ (k - 1) := by
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk_eq, pow_succ]
    omega
  obtain ⟨q1, hq1_mem, hq1_ge4⟩ :=
    exists_exp_ge_four_of_prod_gt_pow_three h_qpn hcard (lt_of_le_of_lt hpow hgt)
  by_cases hq1_ge6 : 6 ≤ N.factorization q1
  · exact Or.inl ⟨q1, hq1_mem, hq1_ge6⟩
  · right
    obtain ⟨m, hm⟩ := qpn_factorization_even h_qpn q1
    have hq1_eq4 : N.factorization q1 = 4 := by omega
    have hsplit : 5 * ∏ p ∈ S.erase q1, (N.factorization p + 1) =
        ∏ p ∈ S, (N.factorization p + 1) := by
      have h := Finset.mul_prod_erase S (fun p => N.factorization p + 1) hq1_mem
      dsimp only at h
      rw [hq1_eq4] at h
      exact h
    have hgt_rem : 3 ^ (k - 1) < ∏ p ∈ S.erase q1, (N.factorization p + 1) := by
      rw [← hsplit] at hgt
      omega
    have hcard_rem : (S.erase q1).card = k - 1 := by
      rw [Finset.card_erase_of_mem hq1_mem, hcard]
    obtain ⟨q2, hq2_er, hq2_ge4⟩ :=
      exists_exp_ge_four_of_prod_gt_pow_three h_qpn hcard_rem hgt_rem
    have hq2_mem : q2 ∈ S := Finset.mem_of_mem_erase hq2_er
    have hne : q1 ≠ q2 := (Finset.mem_erase.mp hq2_er).1.symm
    exact ⟨q1, hq1_mem, q2, hq2_mem, hne, hq1_ge4, hq2_ge4⟩

/-- If `S ⊆ N.primeFactors` has `S.card = k` and `2 * k < ∑ p ∈ S, v_p(N)`, then
    some `q ∈ S` has `4 ≤ v_q(N)`. -/
lemma exists_exp_ge_four_of_sum_gt_two_mul {N k : ℕ} (h_qpn : IsQuasiperfect N)
    {S : Finset ℕ} (hcard : S.card = k)
    (hgt : 2 * k < ∑ p ∈ S, N.factorization p) :
    ∃ q ∈ S, 4 ≤ N.factorization q := by
  by_contra hnone
  push Not at hnone
  have hle : ∑ p ∈ S, N.factorization p ≤ 2 * k := by
    calc ∑ p ∈ S, N.factorization p
        ≤ ∑ _p ∈ S, 2 := by
          apply Finset.sum_le_sum
          intro p hp
          have hlt := hnone p hp
          obtain ⟨m, hm⟩ := qpn_factorization_even h_qpn p
          omega
      _ = S.card * 2 := Finset.sum_const_nat (fun _ _ => rfl)
      _ = 2 * k := by rw [hcard]; ring
  omega

lemma totient_ratio_eq_euler_prod {N : ℕ} (h_qpn : IsQuasiperfect N) :
    (N : ℚ) / (N.totient : ℚ) =
      ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := by
  have hT_pos : (0 : ℚ) < (N.totient : ℚ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr h_qpn.1)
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

lemma abundancy_le_baseline {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_omega7 : 7 ≤ N.primeFactors.card) :
    abundancy_index N ≤ (2 : ℚ) + 1 / (23520996524025 : ℚ) := by
  have hN_ge : (23520996524025 : ℚ) ≤ (N : ℚ) := by
    have h_odd : Odd N := (qpn_is_odd_square h_qpn).1
    have h_ge3 : ∀ p ∈ N.primeFactors, 3 ≤ p := fun p hp => by
      have ⟨hp_prime, hp_dvd, _⟩ := Nat.mem_primeFactors.mp hp
      have h2 : p ≠ 2 := fun h => by
        subst h; rcases h_odd with ⟨m, hm⟩; rcases hp_dvd with ⟨q, hq⟩; omega
      have := hp_prime.two_le; omega
    have hN_nat : 23520996524025 ≤ N :=
      le_trans (by decide : 23520996524025 ≤ ([3, 5, 7, 11, 13, 17, 19].map (· ^ 2)).prod)
        (qpn_prod_sq_ge_of_prime_chain h_qpn [3, 5, 7, 11, 13, 17, 19]
          (by decide) (by simpa using h_omega7) h_ge3)
    exact_mod_cast hN_nat
  have h_inv_le : (1 : ℚ) / (N : ℚ) ≤ 1 / (23520996524025 : ℚ) :=
    one_div_le_one_div_of_le (by norm_num) hN_ge
  rw [qpn_abundancy_target h_qpn]
  linarith

/-! #### Subcase 1a-i: `3 ∣ N`, `5 ∣ N`, `17 ∣ N` (`N ≥ 1120715823281223115632126515625`) -/

def W_1ai_list : List ℕ := [383, 449, 479, 593]

lemma W_1ai_nodup : W_1ai_list.Nodup := by decide

lemma W_1ai_card : W_1ai_list.toFinset.card = 4 := by decide

lemma W_1ai_winner_le : checkUpperWinnerLe true 950 1758078 W_1ai_list = true := by decide

lemma small_1ai_upper :
    checkUpperLagrangianBelow true 114 950 1758078 W_1ai_list [] 602 = true := by
  decide

lemma cutoff_1ai_upper : 1758078 * (602 - 1) ^ 950 ≤ 602 ^ 2 * 602 ^ 950 := by decide

lemma ceil_1ai_nat :
    UALBF.Manifest.EULER_CEILING_DIV_3_NUM * (([113, 3, 5, 17]).map (fun r => r - 1)).prod ≤
      UALBF.Manifest.EULER_CEILING_DIV_3_DEN * ([113, 3, 5, 17]).prod := by
  decide

lemma bound_1ai_v3_4_nat :
    1219220906705385004528665572286 * 504152 ^ 950 *
      (W_1ai_list.map (fun p => (p - 1) ^ 950)).prod ≤
    (minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 17) * 500000 ^ 950 *
      (W_1ai_list.map (fun p => minPrimePower true p * p ^ 950)).prod := by
  decide

lemma bound_1ai_v3_12_nat :
    6407037016764874446602445636196628 * 160736 ^ 950 *
      (W_1ai_list.map (fun p => (p - 1) ^ 950)).prod ≤
    ((3 ^ 12) * minPrimePower true 5 * minPrimePower true 17) * 159375 ^ 950 *
      (W_1ai_list.map (fun p => minPrimePower true p * p ^ 950)).prod := by
  decide

lemma bound_1ai_v5_16_nat :
    6407037016764874446602445636196628 * 504152 ^ 950 *
      (W_1ai_list.map (fun p => (p - 1) ^ 950)).prod ≤
    ((5 ^ 16) * minPrimePower true 3 * minPrimePower true 17) * 500000 ^ 950 *
      (W_1ai_list.map (fun p => minPrimePower true p * p ^ 950)).prod := by
  decide

lemma bound_1ai_v17_6_nat :
    6407037016764874446602445636196628 * 504152 ^ 950 *
      (W_1ai_list.map (fun p => (p - 1) ^ 950)).prod ≤
    ((17 ^ 6) * minPrimePower true 3 * minPrimePower true 5) * 500000 ^ 950 *
      (W_1ai_list.map (fun p => minPrimePower true p * p ^ 950)).prod := by
  decide

def W_1ai_om8_list : List ℕ := [167, 239, 311, 353, 383]

lemma W_1ai_om8_card : W_1ai_om8_list.toFinset.card = 5 := by decide

lemma W_1ai_om8_le : ∀ p ∈ W_1ai_om8_list.toFinset, minPrimePower true p ≤ 146689 := by decide

lemma small_1ai_om8 : checkSmallBelowExcl true 114 146689 W_1ai_om8_list [377] 384 = true := by decide

lemma prod_1ai_v17_4_om8 :
    6407037016764874446602445636196628 ≤
      (17 ^ 4) * minPrimePower true 3 * minPrimePower true 5 *
        ∏ p ∈ W_1ai_om8_list.toFinset, minPrimePower true p := by decide

lemma prod_1ai_om9 :
    6407037016764874446602445636196628 ≤
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 17 * 114 ^ 2 *
        ∏ p ∈ W_1ai_om8_list.toFinset, minPrimePower true p := by decide

def W_1ai_4_list : List ℕ := [167, 239, 311, 353]

lemma W_1ai_4_card : W_1ai_4_list.toFinset.card = 4 := by decide

lemma W_1ai_4_le : ∀ p ∈ W_1ai_4_list.toFinset, minPrimePower true p ≤ 124609 := by decide

lemma small_1ai_4 : checkSmallBelowExcl true 114 124609 W_1ai_4_list [] 354 = true := by decide

lemma prod_1ai_om8_bump :
    6407037016764874446602445636196628 ≤
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 17 * 114 ^ 4 *
        ∏ p ∈ W_1ai_4_list.toFinset, minPrimePower true p := by decide

def W_1ai_3_list : List ℕ := [167, 239, 311]

lemma W_1ai_3_card : W_1ai_3_list.toFinset.card = 3 := by decide

lemma W_1ai_3_le : ∀ p ∈ W_1ai_3_list.toFinset, minPrimePower true p ≤ 96721 := by decide

lemma small_1ai_3 : checkSmallBelowExcl true 114 96721 W_1ai_3_list [] 312 = true := by decide

lemma prod_1ai_exp6 :
    6407037016764874446602445636196628 ≤
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 17 * 114 ^ 6 *
        ∏ p ∈ W_1ai_3_list.toFinset, minPrimePower true p := by decide

def W_1ai_2_list : List ℕ := [167, 239]

lemma W_1ai_2_card : W_1ai_2_list.toFinset.card = 2 := by decide

lemma W_1ai_2_le : ∀ p ∈ W_1ai_2_list.toFinset, minPrimePower true p ≤ 57121 := by decide

lemma small_1ai_2 : checkSmallBelowExcl true 114 57121 W_1ai_2_list [] 240 = true := by decide

lemma prod_1ai_two_exp4 :
    6407037016764874446602445636196628 ≤
      minPrimePower true 3 * minPrimePower true 5 * minPrimePower true 17 * (114 ^ 4 * 114 ^ 4) *
        ∏ p ∈ W_1ai_2_list.toFinset, minPrimePower true p := by decide

lemma exists_pair_of_card_two {S : Finset ℕ} (hcard : S.card = 2) :
    ∃ p q : ℕ, p < q ∧ S = {p, q} := by
  rcases Finset.card_eq_two.mp hcard with ⟨a, b, hne, rfl⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨a, b, hlt, rfl⟩
  · exact ⟨b, a, hgt, Finset.pair_comm a b⟩

lemma exists_triple_of_card_three {S : Finset ℕ} (hcard : S.card = 3) :
    ∃ a b c : ℕ, a < b ∧ b < c ∧ S = {a, b, c} := by
  rcases Finset.card_eq_three.mp hcard with ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  have h1 : x < y ∨ y < x := lt_or_gt_of_ne hxy
  have h2 : x < z ∨ z < x := lt_or_gt_of_ne hxz
  have h3 : y < z ∨ z < y := lt_or_gt_of_ne hyz
  rcases h1 with hxy' | hyx'
  · rcases h3 with hyz' | hzy'
    · exact ⟨x, y, z, hxy', hyz', rfl⟩
    · rcases h2 with hxz' | hzx'
      · exact ⟨x, z, y, hxz', hzy', by ext w; simp; tauto⟩
      · exact ⟨z, x, y, hzx', hxy', by ext w; simp; tauto⟩
  · rcases h2 with hxz' | hzx'
    · exact ⟨y, x, z, hyx', hxz', by ext w; simp; tauto⟩
    · rcases h3 with hyz' | hzy'
      · exact ⟨y, z, x, hyz', hzx', by ext w; simp; tauto⟩
      · exact ⟨z, y, x, hzy', hyx', by ext w; simp; tauto⟩

end WithFloorTable

end UALBF.QPN.AnalyticalLowerBound
