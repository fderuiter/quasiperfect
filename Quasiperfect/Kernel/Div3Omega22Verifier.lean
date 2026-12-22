import Mathlib.Data.Finset.Sort
import Mathlib.Tactic
import Quasiperfect.Kernel.Div3Omega22Core
import Quasiperfect.Kernel.Div3Omega22Verifier.SubcaseQ43
import Quasiperfect.Kernel.Div15ConfigBVerifier.Helpers
import Quasiperfect.Kernel.Div15ConfigBVerifier.Sweeps
/-!
# Pure-Kernel Refutation of `3 ∣ N, 5 ∤ N` Residual `Ω(N) = 22` Configurations

Proves two pure-kernel theorems (zero `sorry`, zero custom axioms, zero `native_decide`):
1. `qpn_div3_not_div5_omega10_all_sq_refuted`: refutes all-square `ω(N) = 10`
   configurations (`v_3(N) = 4` and `v_p(N) = 2` for all 9 remaining primes) via
   the exact rational Euler-product bound `(3/2) * ∏_{9 primes} p/(p-1) < 2`.
2. `qpn_div3_not_div5_omega8_bigOmega22_refuted`: refutes `ω(N) = 8, Ω(N) = 22`
   (`N = 3^4 * q_1^4 * q_2^4 * p_1^2 * p_2^2 * p_3^2 * p_4^2 * p_5^2`), using exact
   Euler bounds for `7 ∤ N`, `7 ∣ N ∧ 17 ∤ N`, and `q_2 ≥ 67`, mod-3 congruence
   `σ(N) ≡ 1 (mod 3)` forcing `q_2 ≡ 1 (mod 3)` (eliminating `q_2 = 23`), and pure
   kernel `decide` refuting the sole remaining pair `q_2 = 43` (5 raw `p_3` checks).
-/

namespace UALBF.QPN.Div3Omega22

open Finset Nat
open UALBF
open NumberTheory.Arithmetic
open NumberTheory.EulerProduct
open NumberTheory.ReflectivePrimitives hiding cond_eq_ite
open UALBF.QPN.BasicProperties
open UALBF.QPN.Valuation
open UALBF.QPN.ValuationOrder
open UALBF.QPN.ValuationOrderCert
open UALBF.QPN.Div15Omega20
open UALBF.QPN.Div15ConfigB

/-! ### Part 1: Euler-Product Refutation of All-Square `ω(N) = 10` -/

private def sq9Set : Finset ℕ := {17, 41, 71, 89, 113, 137, 167, 191, 233}
private lemma sq9Set_card : sq9Set.card = 9 := by decide
private lemma sq9Set_bounds : ∀ q ∈ sq9Set, 2 ≤ q ∧ q ≤ 233 := by decide

private lemma sq9_adm_small {p : ℕ} (hp_lt : p < 234) (hp_prime : p.Prime)
    (hmod : p % 24 = 17 ∨ p % 24 = 23) (hne23 : p ≠ 23) (hne47 : p ≠ 47) :
    p ∈ sq9Set := by
  have hcases :
      p = 17 ∨ p = 41 ∨ p = 65 ∨ p = 71 ∨ p = 89 ∨ p = 95 ∨ p = 113 ∨ p = 119 ∨
      p = 137 ∨ p = 143 ∨ p = 161 ∨ p = 167 ∨ p = 185 ∨ p = 191 ∨ p = 209 ∨ p = 215 ∨
      p = 233 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide | exact absurd hp_prime (by norm_num)

private lemma euler_prod_le_of_top {S T : Finset ℕ} {M : ℕ}
    (hcard : S.card ≤ T.card) (hM2 : 2 ≤ M) (hT : ∀ q ∈ T, 2 ≤ q ∧ q ≤ M)
    (hS : ∀ p ∈ S, 2 ≤ p ∧ (p ≤ M → p ∈ T)) :
    ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) ≤ ∏ p ∈ T, ((p : ℚ) / ((p : ℚ) - 1)) := by
  set I := S ∩ T; set S_out := S \ I; set T_rem := T \ I
  have hI_S : I ⊆ S := Finset.inter_subset_left
  have hI_T : I ⊆ T := Finset.inter_subset_right
  have h_card : S_out.card ≤ T_rem.card := by
    have h1 : S_out.card + I.card = S.card := Finset.card_sdiff_add_card_eq_card hI_S
    have h2 : T_rem.card + I.card = T.card := Finset.card_sdiff_add_card_eq_card hI_T; omega
  have hM2q : (2 : ℚ) ≤ (M : ℚ) := by exact_mod_cast hM2
  have h_piv : (1 : ℚ) ≤ (M : ℚ) / ((M : ℚ) - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
  have h_S_out : ∏ p ∈ S_out, ((p : ℚ) / ((p : ℚ) - 1)) ≤ ((M : ℚ) / ((M : ℚ) - 1)) ^ S_out.card := by
    calc ∏ p ∈ S_out, ((p : ℚ) / ((p : ℚ) - 1))
        ≤ ∏ _p ∈ S_out, ((M : ℚ) / ((M : ℚ) - 1)) := by
          apply Finset.prod_le_prod
          · intro p hp
            have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (hS p (Finset.mem_sdiff.mp hp).1).1
            exact div_nonneg (by linarith) (by linarith)
          · intro p hp
            have hpS := (Finset.mem_sdiff.mp hp).1
            have hpT : p ∉ T := fun hT => (Finset.mem_sdiff.mp hp).2 (Finset.mem_inter.mpr ⟨hpS, hT⟩)
            have hMp : M ≤ p := by by_contra hlt; exact hpT ((hS p hpS).2 (by omega))
            exact euler_factor_le_of_le hM2 hMp
      _ = ((M : ℚ) / ((M : ℚ) - 1)) ^ S_out.card := by rw [Finset.prod_const]
  have h_T_rem : ((M : ℚ) / ((M : ℚ) - 1)) ^ T_rem.card ≤ ∏ q ∈ T_rem, ((q : ℚ) / ((q : ℚ) - 1)) := by
    calc ((M : ℚ) / ((M : ℚ) - 1)) ^ T_rem.card
        = ∏ _q ∈ T_rem, ((M : ℚ) / ((M : ℚ) - 1)) := by rw [Finset.prod_const]
      _ ≤ ∏ q ∈ T_rem, ((q : ℚ) / ((q : ℚ) - 1)) := by
          apply Finset.prod_le_prod
          · intro _ _; linarith
          · intro q hq
            obtain ⟨hq2, hqM⟩ := hT q (Finset.mem_sdiff.mp hq).1
            exact euler_factor_le_of_le hq2 hqM
  have h_I_nn : (0 : ℚ) ≤ ∏ p ∈ I, ((p : ℚ) / ((p : ℚ) - 1)) := by
    apply Finset.prod_nonneg; intro p hp
    have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (hS p (hI_S hp)).1
    exact div_nonneg (by linarith) (by linarith)
  rw [← Finset.prod_sdiff hI_S, ← Finset.prod_sdiff hI_T]
  exact mul_le_mul_of_nonneg_right
    (le_trans (le_trans h_S_out (pow_le_pow_right₀ h_piv h_card)) h_T_rem) h_I_nn

private lemma qpn_euler_prod_gt_two {N : ℕ} (h_qpn : IsQuasiperfect N) :
    (2 : ℚ) < ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := by
  have hN_ne : N ≠ 0 := h_qpn.1.ne'
  have hN_pos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast h_qpn.1
  have hgt2 : (2 : ℚ) < (sigma N : ℚ) / (N : ℚ) := by
    rw [h_qpn.2, lt_div_iff₀ hN_pos]; push_cast; linarith
  have hsigma : (sigma N : ℚ) / (N : ℚ) =
      ∏ p ∈ N.primeFactors, ((sigma (p ^ N.factorization p) : ℚ) / ((p ^ N.factorization p : ℕ) : ℚ)) := by
    rw [Finset.prod_div_distrib]
    have h1 : sigma N = ∏ p ∈ N.primeFactors, sigma (p ^ N.factorization p) := by
      unfold sigma
      rw [Nat.sum_divisors hN_ne]
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [Nat.divisors_prime_pow (Nat.prime_of_mem_primeFactors hp), Finset.sum_map]; rfl
    have h2 : N = ∏ p ∈ N.primeFactors, p ^ N.factorization p :=
      (Nat.prod_factorization_pow_eq_self hN_ne).symm
    conv_lhs => arg 1; rw [h1]
    conv_lhs => arg 2; rw [h2]
    push_cast; rfl
  have hle : (sigma N : ℚ) / (N : ℚ) ≤ ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := by
    rw [hsigma]
    apply Finset.prod_le_prod
    · intro p _; positivity
    · intro p hp
      exact le_of_lt (abundancy_prime_pow_lt_euler (Nat.prime_of_mem_primeFactors hp) (N.factorization p))
  linarith

private lemma sq9_euler_bound_lt_two :
    ((3 : ℚ) / ((3 : ℚ) - 1)) * ∏ p ∈ sq9Set, ((p : ℚ) / ((p : ℚ) - 1)) < 2 := by
  unfold sq9Set; norm_num

/-- Refutes all-square `ω(N) = 10` configurations in the `3 ∣ N` branch:
    if `ω(N) = 10` and `v_p(N) = 2` for every `p ≠ 3`, the Euler product is
    bounded by `(3/2) * ∏_{p ∈ {17,41,71,89,113,137,167,191,233}} p/(p-1) < 2`. -/
theorem qpn_div3_omega10_all_sq_refuted {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (hcard : N.primeFactors.card = 10)
    (hv_rest : ∀ p ∈ N.primeFactors.erase 3, N.factorization p = 2) : False := by
  have h3_mem : 3 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, h_qpn.1.ne'⟩
  set E := N.primeFactors.erase 3
  have hE_card : E.card = 9 := by rw [Finset.card_erase_of_mem h3_mem]; omega
  have hE_le : ∏ p ∈ E, ((p : ℚ) / ((p : ℚ) - 1)) ≤ ∏ p ∈ sq9Set, ((p : ℚ) / ((p : ℚ) - 1)) := by
    apply euler_prod_le_of_top (M := 233) (by rw [hE_card, sq9Set_card]) (by decide) sq9Set_bounds
    intro p hp
    have hp_ne3 := (Finset.mem_erase.mp hp).1
    have hp_pf := (Finset.mem_erase.mp hp).2
    obtain ⟨hp_p, hmod, _⟩ := qpn_admissible_of_val_eq_2 h_qpn h3 hp_pf hp_ne3 (hv_rest p hp)
    have h23 : p ≠ 23 := by rintro rfl; have := val_23_ge_4 h_qpn hp_pf; have := hv_rest 23 hp; omega
    have h47 : p ≠ 47 := by rintro rfl; have := val_47_ge_6 h_qpn hp_pf; have := hv_rest 47 hp; omega
    exact ⟨hp_p.two_le, fun hle => sq9_adm_small (by omega) hp_p hmod h23 h47⟩
  have h_le : ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) ≤
      ((3 : ℚ) / ((3 : ℚ) - 1)) * ∏ p ∈ sq9Set, ((p : ℚ) / ((p : ℚ) - 1)) := by
    rw [← Finset.mul_prod_erase N.primeFactors (fun p => ((p : ℚ) / ((p : ℚ) - 1))) h3_mem]
    exact mul_le_mul_of_nonneg_left hE_le (by norm_num)
  have h_gt2 := qpn_euler_prod_gt_two h_qpn
  linarith [sq9_euler_bound_lt_two]

/-! ### Part 2: Euler Bounds for `ω(N) = 8, Ω(N) = 22` (`7 ∤ N`, `17 ∤ N`, `q_2 ≥ 67`) -/

private def sq5Set : Finset ℕ := {17, 41, 71, 89, 167}
private def gt17Sq5Set : Finset ℕ := {41, 71, 89, 167, 239}

private lemma sq5_adm_small {p : ℕ} (hp_lt : p < 168) (hp_p : p.Prime)
    (hmod : p % 24 = 17 ∨ p % 24 = 23) (htab : isTableExcluded p = false) : p ∈ sq5Set := by
  have hcases :
      p = 17 ∨ p = 23 ∨ p = 41 ∨ p = 47 ∨ p = 65 ∨ p = 71 ∨ p = 89 ∨ p = 95 ∨
      p = 113 ∨ p = 119 ∨ p = 137 ∨ p = 143 ∨ p = 161 ∨ p = 167 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide | exact absurd htab (by decide) | exact absurd hp_p (by norm_num)

private lemma gt17_sq5_adm_small {p : ℕ} (hp_lt : p < 240) (hp_p : p.Prime) (hp17 : 17 < p)
    (hmod : p % 24 = 17 ∨ p % 24 = 23) (htab : isTableExcluded p = false) : p ∈ gt17Sq5Set := by
  have hcases :
      p = 23 ∨ p = 41 ∨ p = 47 ∨ p = 65 ∨ p = 71 ∨ p = 89 ∨ p = 95 ∨ p = 113 ∨ p = 119 ∨
      p = 137 ∨ p = 143 ∨ p = 161 ∨ p = 167 ∨ p = 185 ∨ p = 191 ∨ p = 209 ∨ p = 215 ∨
      p = 233 ∨ p = 239 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | decide | exact absurd htab (by decide) | exact absurd hp_p (by norm_num)

private lemma no7_bound_lt_two :
    ((3 : ℚ) / 2) * ((23 : ℚ) / 22) * ((23 : ℚ) / 22) *
      ∏ p ∈ sq5Set, ((p : ℚ) / ((p : ℚ) - 1)) < 2 := by unfold sq5Set; norm_num

private lemma div7_no17_bound_lt_two :
    ((3 : ℚ) / 2) * ((7 : ℚ) / 6) * ((23 : ℚ) / 22) *
      ∏ p ∈ gt17Sq5Set, ((p : ℚ) / ((p : ℚ) - 1)) < 2 := by unfold gt17Sq5Set; norm_num

private lemma div7_17_q67_bound_lt_two :
    ((3 : ℚ) / 2) * ((7 : ℚ) / 6) * ((67 : ℚ) / 66) * ((17 : ℚ) / 16) *
      ∏ p ∈ ({41, 71, 89, 167} : Finset ℕ), ((p : ℚ) / ((p : ℚ) - 1)) < 2 := by norm_num

private lemma q_ge_23_of_v4_ne7 {N q : ℕ} (h_qpn : IsQuasiperfect N) (h5 : ¬(5 ∣ N))
    (hq : q ∈ N.primeFactors) (hq3 : q ≠ 3) (hq7 : q ≠ 7) (hv : N.factorization q = 4) : 23 ≤ q := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hmod8 := qpn_v4_mod8_3_or_7 h_qpn hq hv
  have htab := isTableExcludedV4_false_of_val_eq_4 h_qpn hq hv
  have hne5 : q ≠ 5 := fun h => h5 (h ▸ Nat.dvd_of_mem_primeFactors hq)
  by_contra hlt
  have hcases : q = 11 ∨ q = 15 ∨ q = 19 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact absurd htab (by decide)
  · exact absurd hqp (by norm_num)
  · exact absurd htab (by decide)

/-! ### Part 4: Master Refutation of `3 ∣ N, 5 ∤ N, ω(N) = 8, Ω(N) = 22` -/

theorem qpn_div3_not_div5_omega8_bigOmega22_refuted {N q1 q2 : ℕ}
    (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N) (h5 : ¬(5 ∣ N))
    (hcard : N.primeFactors.card = 8) (hv3 : N.factorization 3 = 4)
    (hq1 : q1 ∈ N.primeFactors.erase 3) (hq2 : q2 ∈ N.primeFactors.erase 3) (hq12 : q1 ≠ q2)
    (hvq1 : N.factorization q1 = 4) (hvq2 : N.factorization q2 = 4)
    (hv_rest : ∀ p ∈ ((N.primeFactors.erase 3).erase q1).erase q2, N.factorization p = 2) :
    False := by
  have h3_mem : 3 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, h_qpn.1.ne'⟩
  have hq1_pf : q1 ∈ N.primeFactors := (Finset.mem_erase.mp hq1).2
  have hq2_pf : q2 ∈ N.primeFactors := (Finset.mem_erase.mp hq2).2
  have hq1_ne3 : q1 ≠ 3 := (Finset.mem_erase.mp hq1).1
  have hq2_ne3 : q2 ≠ 3 := (Finset.mem_erase.mp hq2).1
  have hq2_e1 : q2 ∈ (N.primeFactors.erase 3).erase q1 := Finset.mem_erase.mpr ⟨hq12.symm, hq2⟩
  set R := ((N.primeFactors.erase 3).erase q1).erase q2
  have hR_card : R.card = 5 := by
    rw [Finset.card_erase_of_mem hq2_e1, Finset.card_erase_of_mem hq1, Finset.card_erase_of_mem h3_mem]; omega
  have hR_adm : ∀ p ∈ R, p.Prime ∧ (p % 24 = 17 ∨ p % 24 = 23) ∧ isTableExcluded p = false := by
    intro p hp
    have hp_e3 : p ∈ N.primeFactors.erase 3 := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)
    exact qpn_admissible_of_val_eq_2 h_qpn h3 (Finset.mem_erase.mp hp_e3).2 (Finset.mem_erase.mp hp_e3).1 (hv_rest p hp)
  have hprod_split :
      ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) =
        ((3 : ℚ) / 2) * ((q1 : ℚ) / ((q1 : ℚ) - 1)) * ((q2 : ℚ) / ((q2 : ℚ) - 1)) *
          ∏ p ∈ R, ((p : ℚ) / ((p : ℚ) - 1)) := by
    rw [← Finset.mul_prod_erase N.primeFactors (fun p => ((p : ℚ) / ((p : ℚ) - 1))) h3_mem,
        ← Finset.mul_prod_erase (N.primeFactors.erase 3) (fun p => ((p : ℚ) / ((p : ℚ) - 1))) hq1,
        ← Finset.mul_prod_erase ((N.primeFactors.erase 3).erase q1) (fun p => ((p : ℚ) / ((p : ℚ) - 1))) hq2_e1]
    push_cast; ring
  have h_gt2 := qpn_euler_prod_gt_two h_qpn
  -- Subcase 1: 7 ∤ N
  by_cases h7 : 7 ∈ N.primeFactors
  · -- 7 ∈ N.primeFactors, so v_7 ≥ 4, hence 7 = q1 ∨ 7 = q2
    have hv7 : 4 ≤ N.factorization 7 := val_7_ge_4 h_qpn h3 h7
    have h7_in : 7 = q1 ∨ 7 = q2 := by
      by_contra hne; push Not at hne
      have h7R : 7 ∈ R := Finset.mem_erase.mpr ⟨hne.2, Finset.mem_erase.mpr ⟨hne.1, Finset.mem_erase.mpr ⟨by decide, h7⟩⟩⟩
      have := hv_rest 7 h7R; omega
    -- WLOG let q be the other v4 prime (q ≠ 7)
    obtain ⟨q, hq_pf, hq_ne3, hq_ne7, hvq, hq_split⟩ :
        ∃ q, q ∈ N.primeFactors ∧ q ≠ 3 ∧ q ≠ 7 ∧ N.factorization q = 4 ∧
          ((q1 = 7 ∧ q2 = q) ∨ (q2 = 7 ∧ q1 = q)) := by
      rcases h7_in with rfl | rfl
      · exact ⟨q2, hq2_pf, hq2_ne3, hq12.symm, hvq2, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨q1, hq1_pf, hq1_ne3, hq12, hvq1, Or.inr ⟨rfl, rfl⟩⟩
    have hq_ge23 : 23 ≤ q := q_ge_23_of_v4_ne7 h_qpn h5 hq_pf hq_ne3 hq_ne7 hvq
    have hq12_prod : ((q1 : ℚ) / ((q1 : ℚ) - 1)) * ((q2 : ℚ) / ((q2 : ℚ) - 1)) =
        ((7 : ℚ) / 6) * ((q : ℚ) / ((q : ℚ) - 1)) := by
      rcases hq_split with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (norm_num; try ring)
    -- Subcase 2: 17 ∉ R (equivalently 17 ∤ N)
    by_cases h17R : 17 ∈ R
    · set Q := R.erase 17
      have hQ_card : Q.card = 4 := by rw [Finset.card_erase_of_mem h17R, hR_card]
      have hQ_adm : ∀ p ∈ Q, p.Prime ∧ 17 < p ∧ (p % 24 = 17 ∨ p % 24 = 23) ∧
          isTableExcluded p = false := by
        intro p hp
        have hp_ne17 := (Finset.mem_erase.mp hp).1
        obtain ⟨hp_p, hmod, htab⟩ := hR_adm p (Finset.mem_erase.mp hp).2
        exact ⟨hp_p, by omega, hmod, htab⟩
      -- Bound q < 67 via Euler product
      have hq_lt67 : q < 67 := by
        by_contra hge
        have hq_le : ((q : ℚ) / ((q : ℚ) - 1)) ≤ (67 : ℚ) / 66 := by
          have := euler_factor_le_of_le (a := q) (b := 67) (by decide) (by omega)
          norm_num at this; exact this
        have hQ_le : ∏ p ∈ Q, ((p : ℚ) / ((p : ℚ) - 1)) ≤
            ∏ p ∈ ({41, 71, 89, 167} : Finset ℕ), ((p : ℚ) / ((p : ℚ) - 1)) := by
          apply euler_prod_le_of_top (M := 167) (by rw [hQ_card]; decide) (by decide) (by decide)
          intro p hp
          obtain ⟨hp_p, hp17, hmod, htab⟩ := hQ_adm p hp
          refine ⟨hp_p.two_le, fun hle => ?_⟩
          have hmem := sq5_adm_small (by omega) hp_p hmod htab
          have hne17 : p ≠ 17 := by omega
          unfold sq5Set at hmem; simp only [Finset.mem_insert, Finset.mem_singleton] at hmem ⊢
          rcases hmem with rfl | hrest
          · exact absurd rfl hne17
          · exact hrest
        have hR_split : ∏ p ∈ R, ((p : ℚ) / ((p : ℚ) - 1)) =
            ((17 : ℚ) / 16) * ∏ p ∈ Q, ((p : ℚ) / ((p : ℚ) - 1)) := by
          rw [← Finset.mul_prod_erase R (fun p => ((p : ℚ) / ((p : ℚ) - 1))) h17R]
          push_cast; norm_num; rfl
        have hQ_nn : (0 : ℚ) ≤ ∏ p ∈ Q, ((p : ℚ) / ((p : ℚ) - 1)) := by
          apply Finset.prod_nonneg; intro p hp
          have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (hQ_adm p hp).1.two_le
          exact div_nonneg (by linarith) (by linarith)
        have h_all : ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) ≤
            ((3 : ℚ) / 2) * ((7 : ℚ) / 6) * ((67 : ℚ) / 66) * ((17 : ℚ) / 16) *
              ∏ p ∈ ({41, 71, 89, 167} : Finset ℕ), ((p : ℚ) / ((p : ℚ) - 1)) := by
          rw [hprod_split, mul_assoc ((3 : ℚ) / 2), hq12_prod, hR_split]
          have h1 : ((3 : ℚ) / 2) * (((7 : ℚ) / 6) * ((q : ℚ) / ((q : ℚ) - 1))) *
              (((17 : ℚ) / 16) * ∏ p ∈ Q, ((p : ℚ) / ((p : ℚ) - 1))) =
              ((3 : ℚ) / 2) * ((7 : ℚ) / 6) * ((q : ℚ) / ((q : ℚ) - 1)) * ((17 : ℚ) / 16) *
                ∏ p ∈ Q, ((p : ℚ) / ((p : ℚ) - 1)) := by ring
          rw [h1]; gcongr
        linarith [div7_17_q67_bound_lt_two]
      -- Sort Q = {p1, p2, p3, p4}
      set L := Q.sort (· ≤ ·)
      have hL_len : L.length = 4 := by rw [Finset.length_sort, hQ_card]
      have hL_sorted : L.Pairwise (· ≤ ·) := Q.pairwise_sort (· ≤ ·)
      have hL_nodup : L.Nodup := Q.sort_nodup (· ≤ ·)
      match hL_eq : L with
      | [p1, p2, p3, p4] =>
        simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
          forall_eq_or_imp, forall_eq] at hL_sorted
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hL_nodup
        obtain ⟨⟨h12_le, _, _⟩, ⟨h23_le, _⟩, h34_le, _⟩ := hL_sorted
        obtain ⟨⟨h12_ne, _, _⟩, ⟨h23_ne, _⟩, h34_ne, _⟩ := hL_nodup
        have h12 : p1 < p2 := lt_of_le_of_ne h12_le h12_ne
        have h23 : p2 < p3 := lt_of_le_of_ne h23_le h23_ne
        have h34 : p3 < p4 := lt_of_le_of_ne h34_le h34_ne
        have hmem_Q : ∀ x, x ∈ Q ↔ x = p1 ∨ x = p2 ∨ x = p3 ∨ x = p4 := by
          intro x; rw [← Finset.mem_sort (r := (· ≤ ·))]; change x ∈ L ↔ _; rw [hL_eq]; simp
        have hQ_eq : Q = {p1, p2, p3, p4} := by ext x; rw [hmem_Q]; simp
        obtain ⟨hp1_p, h17_1, hmod1, htab1⟩ := hQ_adm p1 ((hmem_Q p1).mpr (by simp))
        obtain ⟨hp2_p, _, hmod2, htab2⟩ := hQ_adm p2 ((hmem_Q p2).mpr (by simp))
        obtain ⟨hp3_p, _, hmod3, _⟩ := hQ_adm p3 ((hmem_Q p3).mpr (by simp))
        obtain ⟨hp4_p, _, hmod4, _⟩ := hQ_adm p4 ((hmem_Q p4).mpr (by simp))
        have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
        have hq_ne_Q : ∀ x ∈ Q, q ≠ x := by
          intro x hx hqx
          have hxR := Finset.mem_of_mem_erase hx
          rcases hq_split with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (Finset.mem_erase.mp hxR).1 hqx.symm
          · exact (Finset.mem_erase.mp (Finset.mem_erase.mp hxR).2).1 hqx.symm
        have hq_ne17 : q ≠ 17 := fun h => qpn_not_val4_17 h_qpn (h ▸ hq_pf) (h ▸ hvq)
        have hset : N.primeFactors = {3, 7, q, 17, p1, p2, p3, p4} := by
          ext x
          have hxQ := hmem_Q x
          simp only [Q, R, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hxQ ⊢
          constructor
          · intro hx
            by_cases h1 : x = 3; · exact Or.inl h1
            by_cases h2 : x = 7; · exact Or.inr (Or.inl h2)
            by_cases h3' : x = q; · exact Or.inr (Or.inr (Or.inl h3'))
            by_cases h4 : x = 17; · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
            refine Or.inr (Or.inr (Or.inr (Or.inr (hxQ.mp ?_))))
            rcases hq_split with ⟨hq1_eq, hq2_eq⟩ | ⟨hq2_eq, hq1_eq⟩
            · exact ⟨h4, hq2_eq ▸ h3', hq1_eq ▸ h2, h1, hx⟩
            · exact ⟨h4, hq2_eq ▸ h2, hq1_eq ▸ h3', h1, hx⟩
          · rintro (rfl | rfl | rfl | rfl | hr)
            · exact h3_mem
            · exact h7
            · exact hq_pf
            · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h17R))
            · exact (hxQ.mpr hr).2.2.2.2
        have hv_Q : ∀ x ∈ Q, N.factorization x = 2 := fun x hx => hv_rest x (Finset.mem_of_mem_erase hx)
        have hN_eq : N = 3 ^ 4 * 7 ^ 4 * q ^ 4 * 17 ^ 2 * p1 ^ 2 * p2 ^ 2 * p3 ^ 2 * p4 ^ 2 := by
          have hN_prod : N = ∏ p ∈ N.primeFactors, p ^ N.factorization p :=
            (Nat.prod_factorization_pow_eq_self h_qpn.1.ne').symm
          have hq1 := hq_ne_Q p1 ((hmem_Q p1).mpr (by simp))
          have hq2' := hq_ne_Q p2 ((hmem_Q p2).mpr (by simp))
          have hq3 := hq_ne_Q p3 ((hmem_Q p3).mpr (by simp))
          have hq4 := hq_ne_Q p4 ((hmem_Q p4).mpr (by simp))
          rw [hN_prod, hset,
              Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
              Finset.prod_insert (by simp [hq_ne17, hq1, hq2', hq3, hq4]),
              Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
              Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
              Finset.prod_singleton, hv3, (by rcases hq_split with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption : N.factorization 7 = 4),
              hvq, hv_rest 17 h17R, hv_Q p1 ((hmem_Q p1).mpr (by simp)),
              hv_Q p2 ((hmem_Q p2).mpr (by simp)), hv_Q p3 ((hmem_Q p3).mpr (by simp)),
              hv_Q p4 ((hmem_Q p4).mpr (by simp))]
          ring
        have hsig_eq : sigma N = 121 * 2801 * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * 307 *
            (p1 * p1 + p1 + 1) * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) * (p4 * p4 + p4 + 1) := by
          have hmul : ∀ a b : ℕ, Nat.Coprime a b → sigma (a * b) = sigma a * sigma b :=
            fun a b hc => Nat.Coprime.sum_divisors_mul hc
          have hcop : ∀ a b : ℕ, a.Prime → b.Prime → a ≠ b → ∀ i j, Nat.Coprime (a ^ i) (b ^ j) :=
            fun a b ha hb hne i j => ((Nat.coprime_primes ha hb).mpr hne).pow i j
          have hq1 := hq_ne_Q p1 ((hmem_Q p1).mpr (by simp))
          have hq2' := hq_ne_Q p2 ((hmem_Q p2).mpr (by simp))
          have hq3 := hq_ne_Q p3 ((hmem_Q p3).mpr (by simp))
          have hq4 := hq_ne_Q p4 ((hmem_Q p4).mpr (by simp))
          have h3p : Nat.Prime 3 := by decide
          have h7p : Nat.Prime 7 := by decide
          have h17p : Nat.Prime 17 := by decide
          rw [hN_eq,
              hmul _ (p4 ^ 2) (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
                (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
                  (hcop _ _ h3p hp4_p (by omega) 4 2) (hcop _ _ h7p hp4_p (by omega) 4 2))
                  (hcop _ _ hq_p hp4_p hq4 4 2)) (hcop _ _ h17p hp4_p (by omega) 2 2))
                (hcop _ _ hp1_p hp4_p (by omega) 2 2)) (hcop _ _ hp2_p hp4_p (by omega) 2 2))
                (hcop _ _ hp3_p hp4_p (by omega) 2 2)),
              hmul _ (p3 ^ 2) (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
                (Nat.Coprime.mul_left (Nat.Coprime.mul_left
                  (hcop _ _ h3p hp3_p (by omega) 4 2) (hcop _ _ h7p hp3_p (by omega) 4 2))
                  (hcop _ _ hq_p hp3_p hq3 4 2)) (hcop _ _ h17p hp3_p (by omega) 2 2))
                (hcop _ _ hp1_p hp3_p (by omega) 2 2)) (hcop _ _ hp2_p hp3_p (by omega) 2 2)),
              hmul _ (p2 ^ 2) (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
                (Nat.Coprime.mul_left
                  (hcop _ _ h3p hp2_p (by omega) 4 2) (hcop _ _ h7p hp2_p (by omega) 4 2))
                  (hcop _ _ hq_p hp2_p hq2' 4 2)) (hcop _ _ h17p hp2_p (by omega) 2 2))
                (hcop _ _ hp1_p hp2_p (by omega) 2 2)),
              hmul _ (p1 ^ 2) (Nat.Coprime.mul_left (Nat.Coprime.mul_left (Nat.Coprime.mul_left
                (hcop _ _ h3p hp1_p (by omega) 4 2) (hcop _ _ h7p hp1_p (by omega) 4 2))
                (hcop _ _ hq_p hp1_p hq1 4 2)) (hcop _ _ h17p hp1_p (by omega) 2 2)),
              hmul _ (17 ^ 2) (Nat.Coprime.mul_left (Nat.Coprime.mul_left
                (hcop _ _ h3p h17p (by decide) 4 2) (hcop _ _ h7p h17p (by decide) 4 2))
                (hcop _ _ hq_p h17p hq_ne17 4 2)),
              hmul _ (q ^ 4) (Nat.Coprime.mul_left
                (hcop _ _ h3p hq_p hq_ne3.symm 4 4) (hcop _ _ h7p hq_p hq_ne7.symm 4 4)),
              hmul (3 ^ 4) (7 ^ 4) (hcop _ _ h3p h7p (by decide) 4 4),
              sigma_3_pow_4, sigma_7_pow_4, sigma_prime_pow4 hq_p, sigma_17_pow_2,
              sigma_prime_sq hp1_p, sigma_prime_sq hp2_p, sigma_prime_sq hp3_p, sigma_prime_sq hp4_p]
        -- Mod-3 congruence forces q % 3 = 1, hence q = 43!
        have hq_mod3 : q % 3 = 1 := by
          by_contra hne1
          have hq_ne0 : q % 3 ≠ 0 := fun h0 => hq_ne3 ((Nat.prime_dvd_prime_iff_eq (by decide) hq_p).mp (Nat.dvd_of_mod_eq_zero h0)).symm
          have hq_m2 : q % 3 = 2 := by omega
          have hq4_m3 : (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) % 3 = 1 := by
            have h4 : q ^ 4 % 3 = 1 := by rw [Nat.pow_mod, hq_m2]
            have h3' : q ^ 3 % 3 = 2 := by rw [Nat.pow_mod, hq_m2]
            have h2 : q ^ 2 % 3 = 1 := by rw [Nat.pow_mod, hq_m2]
            omega
          have hm1 := sigma_sq_mod_3 (by omega : p1 % 3 = 2)
          have hm2 := sigma_sq_mod_3 (by omega : p2 % 3 = 2)
          have hm3 := sigma_sq_mod_3 (by omega : p3 % 3 = 2)
          have hm4 := sigma_sq_mod_3 (by omega : p4 % 3 = 2)
          have hsig_m3 : sigma N % 3 = 2 := by
            rw [hsig_eq]
            have hstep : ∀ a b : ℕ, a % 3 = 2 → b % 3 = 1 → (a * b) % 3 = 2 := by
              intro a b ha hb; rw [Nat.mul_mod, ha, hb]
            exact hstep _ _ (hstep _ _ (hstep _ _ (hstep _ _ (hstep _ _ (hstep _ _
              (by decide) hq4_m3) (by decide)) hm1) hm2) hm3) hm4
          have h2N1_m3 : (2 * N + 1) % 3 = 1 := by obtain ⟨k, hk⟩ := h3; omega
          rw [h_qpn.2] at hsig_m3; omega
        have hq_mod8 := qpn_v4_mod8_3_or_7 h_qpn hq_pf hvq
        have hq_eq_43 : q = 43 := by
          have hcases : q = 31 ∨ q = 43 ∨ q = 55 := by omega
          rcases hcases with rfl | rfl | rfl
          · have h5_dvd : 5 ∣ sigma N := by
              rw [hsig_eq]
              have h31 : 5 ∣ (31 ^ 4 + 31 ^ 3 + 31 ^ 2 + 31 + 1) := by decide
              exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
                (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h31 _) _) _) _) _) _
            set m := 3 ^ 2 * 7 ^ 2 * 31 ^ 2 * 17 * p1 * p2 * p3 * p4
            have hm : N = m * m := by rw [hN_eq]; ring
            rw [h_qpn.2, hm] at h5_dvd
            have hmod5 : (2 * (m * m) + 1) % 5 = 0 := Nat.dvd_iff_mod_eq_zero.mp h5_dvd
            have hmm : (m * m) % 5 = ((m % 5) * (m % 5)) % 5 := Nat.mul_mod m m 5
            have hrem : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by omega
            rcases hrem with hr | hr | hr | hr | hr <;> (rw [hr] at hmm; omega)
          · rfl
          · exact absurd hq_p (by norm_num)
        subst hq_eq_43
        -- Pure-kernel refutation for q = 43
        have hmain :
            S0 * (p1 * p1 + p1 + 1) * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) * (p4 * p4 + p4 + 1) =
              2 * (N0 * (p1 * p1) * (p2 * p2) * (p3 * p3) * (p4 * p4)) + 1 := by
          have hS : S0 = 121 * 2801 * (43 ^ 4 + 43 ^ 3 + 43 ^ 2 + 43 + 1) * 307 := by decide
          have hN' : N0 = 3 ^ 4 * 7 ^ 4 * 43 ^ 4 * 17 ^ 2 := by decide
          rw [hS, hN']
          have := h_qpn.2; rw [hsig_eq, hN_eq] at this; linarith
        exact div3_omega8_q43_refuted hp1_p hp2_p hmod1 hmod2 hmod3 htab1 htab2 h17_1 h12 h23 h34 hmain
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hL_len
    · -- Subcase 2: 7 ∣ N, 17 ∉ R
      have hR_le : ∏ p ∈ R, ((p : ℚ) / ((p : ℚ) - 1)) ≤ ∏ p ∈ gt17Sq5Set, ((p : ℚ) / ((p : ℚ) - 1)) := by
        apply euler_prod_le_of_top (M := 239) (by rw [hR_card]; decide) (by decide) (by decide)
        intro p hp
        obtain ⟨hp_p, hmod, htab⟩ := hR_adm p hp
        have hp17 : 17 < p := by have : p ≠ 17 := fun h => h17R (h ▸ hp); omega
        exact ⟨hp_p.two_le, fun hle => gt17_sq5_adm_small (by omega) hp_p hp17 hmod htab⟩
      have hq_le : ((q : ℚ) / ((q : ℚ) - 1)) ≤ (23 : ℚ) / 22 := by
        have := euler_factor_le_of_le (a := q) (b := 23) (by decide) hq_ge23
        norm_num at this; exact this
      have hR_nn : (0 : ℚ) ≤ ∏ p ∈ R, ((p : ℚ) / ((p : ℚ) - 1)) := by
        apply Finset.prod_nonneg; intro p hp
        have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (hR_adm p hp).1.two_le
        exact div_nonneg (by linarith) (by linarith)
      have h_all : ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) ≤
          ((3 : ℚ) / 2) * ((7 : ℚ) / 6) * ((23 : ℚ) / 22) * ∏ p ∈ gt17Sq5Set, ((p : ℚ) / ((p : ℚ) - 1)) := by
        rw [hprod_split, mul_assoc ((3 : ℚ) / 2), hq12_prod]
        have h1 : ((3 : ℚ) / 2) * (((7 : ℚ) / 6) * ((q : ℚ) / ((q : ℚ) - 1))) *
            ∏ p ∈ R, ((p : ℚ) / ((p : ℚ) - 1)) =
            ((3 : ℚ) / 2) * ((7 : ℚ) / 6) * ((q : ℚ) / ((q : ℚ) - 1)) * ∏ p ∈ R, ((p : ℚ) / ((p : ℚ) - 1)) := by ring
        rw [h1]; gcongr
      linarith [div7_no17_bound_lt_two]
  · -- Subcase 1: 7 ∉ N.primeFactors
    have hq1_ge23 : 23 ≤ q1 := q_ge_23_of_v4_ne7 h_qpn h5 hq1_pf hq1_ne3 (fun h => h7 (h ▸ hq1_pf)) hvq1
    have hq2_ge23 : 23 ≤ q2 := q_ge_23_of_v4_ne7 h_qpn h5 hq2_pf hq2_ne3 (fun h => h7 (h ▸ hq2_pf)) hvq2
    have hR_le : ∏ p ∈ R, ((p : ℚ) / ((p : ℚ) - 1)) ≤ ∏ p ∈ sq5Set, ((p : ℚ) / ((p : ℚ) - 1)) := by
      apply euler_prod_le_of_top (M := 167) (by rw [hR_card]; decide) (by decide) (by decide)
      intro p hp
      obtain ⟨hp_p, hmod, htab⟩ := hR_adm p hp
      exact ⟨hp_p.two_le, fun hle => sq5_adm_small (by omega) hp_p hmod htab⟩
    have h1 : ((q1 : ℚ) / ((q1 : ℚ) - 1)) ≤ (23 : ℚ) / 22 := by
      have := euler_factor_le_of_le (a := q1) (b := 23) (by decide) hq1_ge23; norm_num at this; exact this
    have h2 : ((q2 : ℚ) / ((q2 : ℚ) - 1)) ≤ (23 : ℚ) / 22 := by
      have := euler_factor_le_of_le (a := q2) (b := 23) (by decide) hq2_ge23; norm_num at this; exact this
    have hq2_nn : (0 : ℚ) ≤ (q2 : ℚ) / ((q2 : ℚ) - 1) := by
      have hq2q : (23 : ℚ) ≤ (q2 : ℚ) := by exact_mod_cast hq2_ge23
      exact div_nonneg (by linarith) (by linarith)
    have hR_nn : (0 : ℚ) ≤ ∏ p ∈ R, ((p : ℚ) / ((p : ℚ) - 1)) := by
      apply Finset.prod_nonneg; intro p hp
      have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (hR_adm p hp).1.two_le
      exact div_nonneg (by linarith) (by linarith)
    have h_all : ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) ≤
        ((3 : ℚ) / 2) * ((23 : ℚ) / 22) * ((23 : ℚ) / 22) * ∏ p ∈ sq5Set, ((p : ℚ) / ((p : ℚ) - 1)) := by
      rw [hprod_split]; gcongr
    linarith [no7_bound_lt_two]

end UALBF.QPN.Div3Omega22
