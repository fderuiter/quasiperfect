import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Quasiperfect.Kernel.Div15ConfigBVerifier.Helpers
import Quasiperfect.Kernel.Div15ConfigBVerifier.Sweeps
/-!
# Config B Subcase `17 ∤ N` Refutation (`15 ∣ N`)

Refutes `N = 3^4 * 5^6 * q^4 * p_1^2 * p_2^2 * p_3^2 * p_4^2` when `17 ∤ N`.
The mod-3 congruence `σ(N) ≡ 1 (mod 3)`, Cattaneo's mod-8 rule, `5 ∣ N`,
`improvedPrimeFloorTable`, and an exact Euler bound force `q = 23`, which is
refuted in pure kernel `decide` (3 pairs, 44 raw `p_3` checks).

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.Div15ConfigB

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

/-! ### Part 1: Euler Bound Forcing `q ≤ 80` and `q = 23` -/

private def gt17Sq4Set : Finset ℕ := {41, 71, 89, 167}

private lemma gt17Sq4Set_card : gt17Sq4Set.card = 4 := by decide

private lemma gt17Sq4Set_bounds : ∀ q ∈ gt17Sq4Set, 2 ≤ q ∧ q ≤ 167 := by decide

private lemma gt17_sq_adm_small {p : ℕ} (hp_lt : p < 168) (hp_prime : p.Prime)
    (hp17 : 17 < p) (hmod : p % 24 = 17 ∨ p % 24 = 23) (htab : isTableExcluded p = false) :
    p ∈ gt17Sq4Set := by
  have hcases :
      p = 23 ∨ p = 41 ∨ p = 47 ∨ p = 65 ∨ p = 71 ∨ p = 89 ∨ p = 95 ∨
      p = 113 ∨ p = 119 ∨ p = 137 ∨ p = 143 ∨ p = 161 ∨ p = 167 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso; revert htab; decide
  · decide
  · exfalso; revert htab; decide
  · exact absurd hp_prime (by norm_num)
  · decide
  · decide
  · exact absurd hp_prime (by norm_num)
  · exfalso; revert htab; decide
  · exact absurd hp_prime (by norm_num)
  · exfalso; revert htab; decide
  · exact absurd hp_prime (by norm_num)
  · exact absurd hp_prime (by norm_num)
  · decide

lemma gt17_sq4_euler_prod_le {S : Finset ℕ} (hcard : S.card ≤ 4)
    (hS : ∀ p ∈ S, p.Prime ∧ 17 < p ∧ (p % 24 = 17 ∨ p % 24 = 23) ∧
      isTableExcluded p = false) :
    ∏ p ∈ S, ((p : ℚ) / ((p : ℚ) - 1)) ≤
      ∏ p ∈ gt17Sq4Set, ((p : ℚ) / ((p : ℚ) - 1)) := by
  set T := gt17Sq4Set
  set I := S ∩ T
  set S_out := S \ I
  set T_rem := T \ I
  have hI_S : I ⊆ S := Finset.inter_subset_left
  have hI_T : I ⊆ T := Finset.inter_subset_right
  have h_card : S_out.card ≤ T_rem.card := by
    have h1 : S_out.card + I.card = S.card := Finset.card_sdiff_add_card_eq_card hI_S
    have h2 : T_rem.card + I.card = T.card := Finset.card_sdiff_add_card_eq_card hI_T
    have hT : T.card = 4 := gt17Sq4Set_card
    omega
  have h_piv : (1 : ℚ) ≤ (167 : ℚ) / ((167 : ℚ) - 1) := by norm_num
  have h_S_out : ∏ p ∈ S_out, ((p : ℚ) / ((p : ℚ) - 1)) ≤
      ((167 : ℚ) / ((167 : ℚ) - 1)) ^ S_out.card := by
    calc ∏ p ∈ S_out, ((p : ℚ) / ((p : ℚ) - 1))
        ≤ ∏ _p ∈ S_out, ((167 : ℚ) / ((167 : ℚ) - 1)) := by
          apply Finset.prod_le_prod
          · intro p hp
            have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (hS p (Finset.mem_sdiff.mp hp).1).1.two_le
            exact div_nonneg (by linarith) (by linarith)
          · intro p hp
            have hpS := (Finset.mem_sdiff.mp hp).1
            have hpT : p ∉ T := fun hT => (Finset.mem_sdiff.mp hp).2 (Finset.mem_inter.mpr ⟨hpS, hT⟩)
            obtain ⟨hp_p, h17, hmod, htab⟩ := hS p hpS
            have h168 : 168 ≤ p := by
              by_contra hlt; exact hpT (gt17_sq_adm_small (by omega) hp_p h17 hmod htab)
            exact euler_factor_le_of_le (b := 167) (by decide) (by omega)
      _ = ((167 : ℚ) / ((167 : ℚ) - 1)) ^ S_out.card := by rw [Finset.prod_const]
  have h_T_rem : ((167 : ℚ) / ((167 : ℚ) - 1)) ^ T_rem.card ≤
      ∏ q ∈ T_rem, ((q : ℚ) / ((q : ℚ) - 1)) := by
    calc ((167 : ℚ) / ((167 : ℚ) - 1)) ^ T_rem.card
        = ∏ _q ∈ T_rem, ((167 : ℚ) / ((167 : ℚ) - 1)) := by rw [Finset.prod_const]
      _ ≤ ∏ q ∈ T_rem, ((q : ℚ) / ((q : ℚ) - 1)) := by
          apply Finset.prod_le_prod
          · intro _ _; linarith
          · intro q hq
            obtain ⟨hq2, hq167⟩ := gt17Sq4Set_bounds q (Finset.mem_sdiff.mp hq).1
            exact euler_factor_le_of_le hq2 hq167
  have h_I_nn : (0 : ℚ) ≤ ∏ p ∈ I, ((p : ℚ) / ((p : ℚ) - 1)) := by
    apply Finset.prod_nonneg; intro p hp
    have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast (hS p (hI_S hp)).1.two_le
    exact div_nonneg (by linarith) (by linarith)
  rw [← Finset.prod_sdiff hI_S, ← Finset.prod_sdiff hI_T]
  exact mul_le_mul_of_nonneg_right
    (le_trans (le_trans h_S_out (pow_le_pow_right₀ h_piv h_card)) h_T_rem) h_I_nn

private lemma no17_q_ge_81_bound_lt_two :
    ((121 : ℚ) / 81) * ((19531 : ℚ) / 15625) * ((81 : ℚ) / 80) *
      ∏ p ∈ gt17Sq4Set, ((p : ℚ) / ((p : ℚ) - 1)) < 2 := by
  unfold gt17Sq4Set; norm_num

/-! ### Part 2: List-Checker Soundness for `q = 23` -/

private lemma checkNo17P2SpecsAll_sound :
    ∀ xs : List (ℕ × ℕ × List ℕ), checkNo17P2SpecsAll xs = true →
      ∀ e ∈ xs, checkNo17P2SpecEntry e = true
  | [], _, _, hm => by simp at hm
  | hd :: tl, h, e, hm => by
    unfold checkNo17P2SpecsAll at h
    rw [NumberTheory.ReflectivePrimitives.cond_eq_ite] at h
    split at h
    · rename_i hhd
      rcases List.mem_cons.mp hm with rfl | htl
      · exact hhd
      · exact checkNo17P2SpecsAll_sound tl h e htl
    · simp at h

private lemma checkNo17PairsList_sound :
    ∀ xs : List (ℕ × ℕ × ℕ), checkNo17PairsList xs = true →
      ∀ e ∈ xs, checkNo17PairFull e = true
  | [], _, _, hm => by simp at hm
  | hd :: tl, h, e, hm => by
    unfold checkNo17PairsList at h
    rw [NumberTheory.ReflectivePrimitives.cond_eq_ite] at h
    split at h
    · rename_i hhd
      rcases List.mem_cons.mp hm with rfl | htl
      · exact hhd
      · exact checkNo17PairsList_sound tl h e htl
    · simp at h

private lemma checkN23P1UB_sound {p1 p2 p3 p4 hi : ℕ}
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (heq : S23 * (p1 * p1 + p1 + 1) * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) *
        (p4 * p4 + p4 + 1) =
      2 * (N23 * (p1 * p1) * (p2 * p2) * (p3 * p3) * (p4 * p4)) + 1)
    (hchk : checkN23P1UB hi = true) : p1 ≤ hi := by
  by_contra hgt
  have hu1 : hi + 1 ≤ p1 := by omega
  have hu2 : hi + 1 ≤ p2 := by omega
  have hu3 : hi + 1 ≤ p3 := by omega
  have hu4 : hi + 1 ≤ p4 := by omega
  unfold checkN23P1UB at hchk
  simp only [nat_add_eq, nat_mul_eq, Nat.ble_eq] at hchk
  set u := hi + 1
  have hu_pos : 0 < (u * u * (u * u)) * (u * u * (u * u)) := by positivity
  have d1 := quad_ratio_decreasing hu1; have d2 := quad_ratio_decreasing hu2
  have d3 := quad_ratio_decreasing hu3; have d4 := quad_ratio_decreasing hu4
  have hprod :
      S23 * (p1 * p1 + p1 + 1) * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) * (p4 * p4 + p4 + 1) *
          ((u * u * (u * u)) * (u * u * (u * u))) ≤
        2 * (N23 * (p1 * p1) * (p2 * p2) * (p3 * p3) * (p4 * p4)) *
          ((u * u * (u * u)) * (u * u * (u * u))) := by
    calc S23 * (p1 * p1 + p1 + 1) * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) * (p4 * p4 + p4 + 1) *
            ((u * u * (u * u)) * (u * u * (u * u)))
        = S23 * ((p1 * p1 + p1 + 1) * (u * u)) * ((p2 * p2 + p2 + 1) * (u * u)) *
            ((p3 * p3 + p3 + 1) * (u * u)) * ((p4 * p4 + p4 + 1) * (u * u)) := by ring
      _ ≤ S23 * ((u * u + u + 1) * (p1 * p1)) * ((u * u + u + 1) * (p2 * p2)) *
            ((u * u + u + 1) * (p3 * p3)) * ((u * u + u + 1) * (p4 * p4)) := by gcongr
      _ = (S23 * (((u * u + u + 1) * (u * u + u + 1)) * ((u * u + u + 1) * (u * u + u + 1)))) *
            (p1 * p1 * (p2 * p2) * (p3 * p3) * (p4 * p4)) := by ring
      _ ≤ (2 * N23 * ((u * u * (u * u)) * (u * u * (u * u)))) *
            (p1 * p1 * (p2 * p2) * (p3 * p3) * (p4 * p4)) := Nat.mul_le_mul_right _ hchk
      _ = 2 * (N23 * (p1 * p1) * (p2 * p2) * (p3 * p3) * (p4 * p4)) *
            ((u * u * (u * u)) * (u * u * (u * u))) := by ring
  rw [heq] at hprod; nlinarith

/-! ### Part 3: Main Subcase `17 ∤ N` Refutation -/

theorem config_b_no17_refuted
    (h_floor : UALBF.QPN.ValuationOrder.checkFloorTable UALBF.QPN.ValuationOrder.improvedPrimeFloorTable = true)
    (h_cert : checkNo17Full = true) {N q p1 p2 p3 p4 : ℕ}
    (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∣ N) (h5 : 5 ∣ N)
    (hset : N.primeFactors = {3, 5, q, p1, p2, p3, p4})
    (hq_gt : 5 < q) (hq_ne : q ≠ p1 ∧ q ≠ p2 ∧ q ≠ p3 ∧ q ≠ p4)
    (h17_1 : 17 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (_hv3 : N.factorization 3 = 4) (_hv5 : N.factorization 5 = 6)
    (hvq : N.factorization q = 4)
    (hv1 : N.factorization p1 = 2) (hv2 : N.factorization p2 = 2)
    (hv3' : N.factorization p3 = 2) (hv4 : N.factorization p4 = 2)
    (hq_mod24 : q % 24 = 11 ∨ q % 24 = 23)
    (hN_eq : N = 3 ^ 4 * 5 ^ 6 * q ^ 4 * p1 ^ 2 * p2 ^ 2 * p3 ^ 2 * p4 ^ 2)
    (hsig_eq : sigma N = 121 * 19531 * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) *
      (p1 * p1 + p1 + 1) * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) * (p4 * p4 + p4 + 1)) :
    False := by
  have hq_pf : q ∈ N.primeFactors := by rw [hset]; simp
  have hp1_pf : p1 ∈ N.primeFactors := by rw [hset]; simp
  have hp2_pf : p2 ∈ N.primeFactors := by rw [hset]; simp
  have hp3_pf : p3 ∈ N.primeFactors := by rw [hset]; simp
  have hp4_pf : p4 ∈ N.primeFactors := by rw [hset]; simp
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
  obtain ⟨hp1_p, hmod1, htab1⟩ := qpn_admissible_of_val_eq_2 h_floor h_qpn h3 hp1_pf (by omega) hv1
  obtain ⟨hp2_p, hmod2, htab2⟩ := qpn_admissible_of_val_eq_2 h_floor h_qpn h3 hp2_pf (by omega) hv2
  obtain ⟨hp3_p, hmod3, htab3⟩ := qpn_admissible_of_val_eq_2 h_floor h_qpn h3 hp3_pf (by omega) hv3'
  obtain ⟨hp4_p, hmod4, htab4⟩ := qpn_admissible_of_val_eq_2 h_floor h_qpn h3 hp4_pf (by omega) hv4
  -- Step 1: Prove q ≤ 80 via Euler bound
  have hq_le_80 : q ≤ 80 := by
    by_contra hgt
    have hq81 : 81 ≤ q := by omega
    set S4 : Finset ℕ := {p1, p2, p3, p4}
    have hS4_card : S4.card ≤ 4 := by
      calc S4.card ≤ ({p1, p2, p3, p4} : Finset ℕ).card := le_refl _
        _ ≤ 4 := by
          refine le_trans (Finset.card_insert_le _ _) ?_
          refine Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) ?_)
          refine Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _) ?_)
          simp
    have hS4_adm : ∀ p ∈ S4, p.Prime ∧ 17 < p ∧ (p % 24 = 17 ∨ p % 24 = 23) ∧
        isTableExcluded p = false := by
      intro p hp
      simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact ⟨hp1_p, h17_1, hmod1, htab1⟩
      · exact ⟨hp2_p, by omega, hmod2, htab2⟩
      · exact ⟨hp3_p, by omega, hmod3, htab3⟩
      · exact ⟨hp4_p, by omega, hmod4, htab4⟩
    have hS4_le := gt17_sq4_euler_prod_le hS4_card hS4_adm
    have hS4_prod : ∏ p ∈ S4, ((p : ℚ) / ((p : ℚ) - 1)) =
        ((p1 : ℚ) / ((p1 : ℚ) - 1)) * ((p2 : ℚ) / ((p2 : ℚ) - 1)) *
        ((p3 : ℚ) / ((p3 : ℚ) - 1)) * ((p4 : ℚ) / ((p4 : ℚ) - 1)) := by
      simp only [S4]
      rw [Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
          Finset.prod_insert (by simp; omega), Finset.prod_singleton]; ring
    have hq_rat : ((q ^ 4 + q ^ 3 + q ^ 2 + q + 1 : ℕ) : ℚ) / ((q ^ 4 : ℕ) : ℚ) ≤ (81 : ℚ) / 80 := by
      have hq4_pos : (0 : ℚ) < ((q ^ 4 : ℕ) : ℚ) := by positivity
      rw [div_le_div_iff₀ hq4_pos (by norm_num)]
      have hnat := euler_ratio_pow4 (u := 81) (by decide) hq81
      have hcast : ((q ^ 4 + q ^ 3 + q ^ 2 + q + 1 : ℕ) : ℚ) * 80 ≤ 81 * ((q ^ 4 : ℕ) : ℚ) := by
        exact_mod_cast hnat
      linarith
    have hsq_rat : ∀ p : ℕ, 2 ≤ p → ((p * p + p + 1 : ℕ) : ℚ) / ((p * p : ℕ) : ℚ) ≤ (p : ℚ) / ((p : ℚ) - 1) := by
      intro p hp
      have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
      rw [div_le_div_iff₀ (by positivity) (by linarith)]
      push_cast; nlinarith
    have hab : (sigma N : ℚ) / (N : ℚ) ≤
        ((121 : ℚ) / 81) * ((19531 : ℚ) / 15625) * ((81 : ℚ) / 80) *
          ∏ p ∈ gt17Sq4Set, ((p : ℚ) / ((p : ℚ) - 1)) := by
      have hN_q : (N : ℚ) = (81 : ℚ) * 15625 * ((q ^ 4 : ℕ) : ℚ) *
          ((p1 * p1 : ℕ) : ℚ) * ((p2 * p2 : ℕ) : ℚ) * ((p3 * p3 : ℕ) : ℚ) * ((p4 * p4 : ℕ) : ℚ) := by
        rw [hN_eq]; push_cast; ring
      have hS_q : (sigma N : ℚ) = (121 : ℚ) * 19531 * ((q ^ 4 + q ^ 3 + q ^ 2 + q + 1 : ℕ) : ℚ) *
          ((p1 * p1 + p1 + 1 : ℕ) : ℚ) * ((p2 * p2 + p2 + 1 : ℕ) : ℚ) *
          ((p3 * p3 + p3 + 1 : ℕ) : ℚ) * ((p4 * p4 + p4 + 1 : ℕ) : ℚ) := by
        rw [hsig_eq]; push_cast; ring
      rw [hS_q, hN_q]
      have hrew :
          (121 * 19531 * ((q ^ 4 + q ^ 3 + q ^ 2 + q + 1 : ℕ) : ℚ) *
              ((p1 * p1 + p1 + 1 : ℕ) : ℚ) * ((p2 * p2 + p2 + 1 : ℕ) : ℚ) *
              ((p3 * p3 + p3 + 1 : ℕ) : ℚ) * ((p4 * p4 + p4 + 1 : ℕ) : ℚ)) /
            (81 * 15625 * ((q ^ 4 : ℕ) : ℚ) * ((p1 * p1 : ℕ) : ℚ) * ((p2 * p2 : ℕ) : ℚ) *
              ((p3 * p3 : ℕ) : ℚ) * ((p4 * p4 : ℕ) : ℚ)) =
          ((121 : ℚ) / 81) * ((19531 : ℚ) / 15625) *
            (((q ^ 4 + q ^ 3 + q ^ 2 + q + 1 : ℕ) : ℚ) / ((q ^ 4 : ℕ) : ℚ)) *
            ((((p1 * p1 + p1 + 1 : ℕ) : ℚ) / ((p1 * p1 : ℕ) : ℚ)) *
             (((p2 * p2 + p2 + 1 : ℕ) : ℚ) / ((p2 * p2 : ℕ) : ℚ)) *
             (((p3 * p3 + p3 + 1 : ℕ) : ℚ) / ((p3 * p3 : ℕ) : ℚ)) *
             (((p4 * p4 + p4 + 1 : ℕ) : ℚ) / ((p4 * p4 : ℕ) : ℚ))) := by ring
      rw [hrew]
      have h4le :
          (((p1 * p1 + p1 + 1 : ℕ) : ℚ) / ((p1 * p1 : ℕ) : ℚ)) *
          (((p2 * p2 + p2 + 1 : ℕ) : ℚ) / ((p2 * p2 : ℕ) : ℚ)) *
          (((p3 * p3 + p3 + 1 : ℕ) : ℚ) / ((p3 * p3 : ℕ) : ℚ)) *
          (((p4 * p4 + p4 + 1 : ℕ) : ℚ) / ((p4 * p4 : ℕ) : ℚ)) ≤
          ∏ p ∈ gt17Sq4Set, ((p : ℚ) / ((p : ℚ) - 1)) := by
        rw [hS4_prod] at hS4_le
        refine le_trans ?_ hS4_le
        have hnn : ∀ p : ℕ, 2 ≤ p → (0 : ℚ) ≤ (p : ℚ) / ((p : ℚ) - 1) := fun p hp => by
          have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp
          exact div_nonneg (by linarith) (by linarith)
        have h1 := hsq_rat p1 (by omega); have h2 := hsq_rat p2 (by omega)
        have h3' := hsq_rat p3 (by omega); have h4 := hsq_rat p4 (by omega)
        have hn1 := hnn p1 (by omega); have hn2 := hnn p2 (by omega); have hn3 := hnn p3 (by omega)
        exact mul_le_mul (mul_le_mul (mul_le_mul h1 h2 (by positivity) hn1) h3' (by positivity) (mul_nonneg hn1 hn2))
          h4 (by positivity) (mul_nonneg (mul_nonneg hn1 hn2) hn3)
      gcongr
    have hgt2 : (2 : ℚ) < (sigma N : ℚ) / (N : ℚ) := by
      have hNpos : (0 : ℚ) < (N : ℚ) := by exact_mod_cast h_qpn.1
      rw [h_qpn.2, lt_div_iff₀ hNpos]; push_cast; linarith
    linarith [no17_q_ge_81_bound_lt_two]
  -- Step 2: Force q = 23
  have hq_mod5 := qpn_v4_mod5_ne_1 h_qpn h5 hq_pf hvq
  have hq_tab := isTableExcludedV4_false_of_val_eq_4 h_floor h_qpn hq_pf hvq
  have hq_eq_23 : q = 23 := by
    have hcases : q = 11 ∨ q = 23 ∨ q = 35 ∨ q = 47 ∨ q = 59 ∨ q = 71 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · exfalso; revert hq_tab; decide
    · rfl
    · exact absurd hq_p (by norm_num)
    · exfalso; revert hq_tab; decide
    · exfalso; revert hq_tab; decide
    · omega
  subst hq_eq_23
  -- Step 3: Pure-kernel refutation for q = 23
  have hmain :
      S23 * (p1 * p1 + p1 + 1) * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) * (p4 * p4 + p4 + 1) =
        2 * (N23 * (p1 * p1) * (p2 * p2) * (p3 * p3) * (p4 * p4)) + 1 := by
    have hS : S23 = 121 * 19531 * (23 ^ 4 + 23 ^ 3 + 23 ^ 2 + 23 + 1) := by decide
    have hN' : N23 = 3 ^ 4 * 5 ^ 6 * 23 ^ 4 := by decide
    rw [hS, hN']
    have := h_qpn.2; rw [hsig_eq, hN_eq] at this; linarith
  unfold checkNo17Full at h_cert
  simp only [Bool.and_eq_true] at h_cert
  obtain ⟨⟨⟨⟨hp1_chk, hp1_cov⟩, hp2_specs⟩, hp2_cov⟩, hpairs⟩ := h_cert
  unfold checkNo17P1All at hp1_chk; simp only [Bool.and_eq_true] at hp1_chk
  have hp1_le : p1 ≤ 165 := checkN23P1UB_sound h12 h23 h34 hmain hp1_chk.1
  have hstep1 := checkP3Range_sound 7 0 hp1_chk.2 (p1 / 24) (by omega) (by omega)
  have hcand1 := checkP3Mod24Step_sound hstep1 h17_1 hp1_le (by omega)
  unfold checkP3Cand at hcand1
  simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_mul_eq, nat_add_eq, Nat.ble_eq] at hcand1
  have hnc1 : isComposite p1 = false := by cases hc : isComposite p1 <;> [rfl; exact absurd hp1_p (not_prime_of_isComposite hc)]
  simp only [hnc1, htab1, Bool.false_eq_true, ↓reduceIte] at hcand1
  have hN23_pos : 0 < N23 := by unfold N23; omega
  have hS23_ge2 : 2 ≤ S23 := by unfold S23; omega
  by_cases hov1 : 2 * (N23 * (p1 * p1)) ≤ S23 * (p1 * p1 + p1 + 1)
  · exact overflow_3_contra (Nat.mul_pos hN23_pos (Nat.mul_pos (by omega) (by omega)))
      (by omega) (by omega) (by omega)
      (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos (by omega) (by omega)) hov1 hmain
  · simp only [hov1, ↓reduceIte] at hcand1
    have hp1_mem : p1 ∈ no17P1Candidates := (memNatList_iff no17P1Candidates).mp hcand1
    have hspec : ∃ hi allowed, (p1, hi, allowed) ∈ no17P2Specs := by
      unfold checkSpecCovers at hp1_cov
      obtain ⟨⟨a, hi, al⟩, hm, heq⟩ := List.any_eq_true.mp (List.all_eq_true.mp hp1_cov p1 hp1_mem)
      rw [Nat.beq_eq] at heq; subst heq; exact ⟨hi, al, hm⟩
    obtain ⟨p2_hi, allowed, hspec_mem⟩ := hspec
    have hspec_ok := checkNo17P2SpecsAll_sound no17P2Specs hp2_specs (p1, p2_hi, allowed) hspec_mem
    unfold checkNo17P2SpecEntry at hspec_ok
    simp only [nat_mul_eq, nat_add_eq, nat_div_eq, nat_sub_eq, Bool.and_eq_true] at hspec_ok
    set N4 := N23 * (p1 * p1); set S4 := S23 * (p1 * p1 + p1 + 1)
    have hp2_le : p2 ≤ p2_hi := checkP3UpperBound_sound h23 h34 hmain hspec_ok.1
    have hstep2 := checkP3Range_sound (p2_hi / 24 - p1 / 24 + 1) (p1 / 24) hspec_ok.2 (p2 / 24) (by omega) (by omega)
    have hcand2 := checkP3Mod24Step_sound hstep2 h12 hp2_le (by omega)
    unfold checkP3Cand at hcand2
    simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_mul_eq, nat_add_eq, Nat.ble_eq] at hcand2
    have hnc2 : isComposite p2 = false := by cases hc : isComposite p2 <;> [rfl; exact absurd hp2_p (not_prime_of_isComposite hc)]
    simp only [hnc2, htab2, Bool.false_eq_true, ↓reduceIte] at hcand2
    by_cases hov2 : 2 * (N4 * (p2 * p2)) ≤ S4 * (p2 * p2 + p2 + 1)
    · exact overflow_2_contra
        (Nat.mul_pos (Nat.mul_pos hN23_pos (Nat.mul_pos (by omega) (by omega)))
          (Nat.mul_pos (by omega) (by omega)))
        (by omega) (by omega) (Nat.mul_pos (by omega) (by omega)) hov2 hmain
    · simp only [hov2, ↓reduceIte] at hcand2
      have hp2_mem : p2 ∈ allowed := (memNatList_iff allowed).mp hcand2
      have hpair_ex : ∃ p3_hi, (p1, p2, p3_hi) ∈ no17Pairs := by
        unfold checkSpecsCoverTriples at hp2_cov
        exact (memTripleList_iff no17Pairs).mp
          (List.all_eq_true.mp (List.all_eq_true.mp hp2_cov (p1, p2_hi, allowed) hspec_mem) p2 hp2_mem)
      obtain ⟨p3_hi, hpair_mem⟩ := hpair_ex
      have hfull := checkNo17PairsList_sound no17Pairs hpairs (p1, p2, p3_hi) hpair_mem
      unfold checkNo17PairFull at hfull
      simp only [nat_mul_eq, nat_add_eq, nat_div_eq, Bool.and_eq_true, Nat.blt_eq] at hfull
      obtain ⟨⟨hspan, hub⟩, htree⟩ := hfull
      set N5 := N4 * (p2 * p2); set S5 := S4 * (p2 * p2 + p2 + 1)
      have hp3_le : p3 ≤ p3_hi := checkP4UpperBound_sound h34 hmain hub
      have hstep3 := checkP4Tree_sound 5 (p2 / 24) htree (p3 / 24) (by omega) (by omega) (by omega)
      have hval := checkP4Mod24Step_sound hstep3 h23 hp3_le (by omega)
      unfold checkP4Val at hval; simp only [nat_mul_eq, nat_add_eq] at hval
      have hN6 : 1 ≤ N5 * (p3 * p3) :=
        Nat.mul_pos
          (Nat.mul_pos (Nat.mul_pos hN23_pos (Nat.mul_pos (by omega) (by omega)))
            (Nat.mul_pos (by omega) (by omega)))
          (Nat.mul_pos (by omega) (by omega))
      have hS6 : 2 ≤ S5 * (p3 * p3 + p3 + 1) := by
        have h1 : 1 ≤ p1 * p1 + p1 + 1 := by omega
        have h2 : 1 ≤ p2 * p2 + p2 + 1 := by omega
        have h3' : 1 ≤ p3 * p3 + p3 + 1 := by omega
        calc 2 ≤ S23 := hS23_ge2
          _ = S23 * 1 * 1 * 1 := by ring
          _ ≤ S23 * (p1 * p1 + p1 + 1) * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) := by gcongr
      exact checkQuadNoRoot_sound hN6 hS6 (by omega) hmain hval

end UALBF.QPN.Div15ConfigB
