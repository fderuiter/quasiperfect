import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import NumberTheory.Attributes
import Quasiperfect.Kernel.ReflectiveCertSoundness.OmegaCofactor
import Quasiperfect.Kernel.Div15Omega22Verifier.Helpers
/-!
# Master Soundness Verifier for `15 ∣ N` 8-Prime Profile `(4, 6, 2^6)` (`Ω(N) = 22`)

Proves `qpn_div15_omega22_refuted_of_cert`: no quasiperfect number `N` with `15 ∣ N`
and `ω(N) = 8` can have prime factorization `3^4 * 5^6 * p_1^2 * ... * p_6^2`.

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.Div15Omega22

open Finset Nat
open UALBF
open NumberTheory.Arithmetic
open NumberTheory.ReflectivePrimitives
open UALBF.QPN.BasicProperties
open UALBF.QPN.Obstruction
open UALBF.QPN.Valuation
open UALBF.QPN.Div15Omega20
open UALBF.QPN.Div15ConfigB
open UALBF.QPN.Div15ConfigC
open UALBF.QPN.Div15ConfigDE
open UALBF.QPN.Div15ConfigF
open UALBF.QPN.Div15Mixed

/-- Master soundness theorem for `15 ∣ N` 8-prime profile `(4, 6, 2^6)` (`Ω(N) = 22`). -/
theorem qpn_div15_omega22_refuted_of_cert
    (h_floor : UALBF.QPN.ValuationOrder.checkFloorTable UALBF.QPN.ValuationOrder.improvedPrimeFloorTable = true)
    (hcert : checkDiv15Omega22 .full = true) {N : ℕ}
    (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N) (h5 : 5 ∣ N)
    (hcard : N.primeFactors.card = 8)
    (hv3 : N.factorization 3 = 4) (hv5 : N.factorization 5 = 6)
    (hv_rest : ∀ p ∈ (N.primeFactors.erase 3).erase 5, N.factorization p = 2) :
    False := by
  unfold checkDiv15Omega22 at hcert
  simp only [Bool.and_eq_true] at hcert
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp2_cov, hp3_cov⟩, hdom_ub3⟩, hoth0⟩, hoth1⟩,
    hd0⟩, hd1⟩, hd2⟩, hd3⟩, hd4⟩, hd5⟩, hd6⟩, hd7⟩, hd8⟩, hd9⟩, hd10⟩, hd11⟩,
    hd12⟩, hd13⟩, hd14⟩, hd15⟩, hd16⟩, hd17⟩, hd18⟩, hd19⟩, hd20⟩, hd21⟩ := hcert
  have hN_pos : 0 < N := h_qpn.1
  have h3_mem : 3 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, hN_pos.ne'⟩
  have h5_mem : 5 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h5, hN_pos.ne'⟩
  have h5_e3 : 5 ∈ N.primeFactors.erase 3 := Finset.mem_erase.mpr ⟨by decide, h5_mem⟩
  set R := (N.primeFactors.erase 3).erase 5
  have hR_card : R.card = 6 := by
    rw [Finset.card_erase_of_mem h5_e3, Finset.card_erase_of_mem h3_mem, hcard]
  have hL_len : (R.sort (· ≤ ·)).length = 6 := by rw [Finset.length_sort, hR_card]
  have hL_sorted : (R.sort (· ≤ ·)).Pairwise (· < ·) := (Finset.sortedLT_sort R).pairwise
  match hL : R.sort (· ≤ ·) with
  | [p1, p2, p3, p4, p5, p6] =>
    rw [hL] at hL_sorted
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hL_sorted
    obtain ⟨⟨h12, h13, h14, h15, h16⟩, ⟨h23, h24, h25, h26⟩,
      ⟨h34, h35, h36⟩, ⟨h45, h46⟩, h56, _⟩ := hL_sorted
    have hmem_R : ∀ x ∈ ([p1, p2, p3, p4, p5, p6] : List ℕ), x ∈ R := fun x hx =>
      (Finset.mem_sort (· ≤ ·)).mp (hL ▸ hx)
    have hR_eq : R = {p1, p2, p3, p4, p5, p6} := by
      ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
      rw [← Finset.mem_sort (· ≤ ·), hL]; simp
    have hpf : ∀ p ∈ R, p ∈ N.primeFactors := fun p hp =>
      Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp)
    have hprops : ∀ p ∈ R, p.Prime ∧ (p % 24 = 17 ∨ p % 24 = 23) ∧
        isTableExcluded p = false ∧ isCattaneoBadV2 p = false ∧ isAdmissibleV2 p = true := fun p hp => by
      have hp3 := Finset.mem_of_mem_erase hp
      have hpf' := (Finset.mem_erase.mp hp3).2
      have hne3 := (Finset.mem_erase.mp hp3).1
      have hv := hv_rest p hp
      obtain ⟨hp_p, hm24, htab⟩ := qpn_admissible_of_val_eq_2 h_floor h_qpn h3 hpf' hne3 hv
      exact ⟨hp_p, hm24, htab, isCattaneoBadV2_false_of_val_eq_2 h_qpn hpf' hv,
        isAdmissibleV2_of_qpn h_floor h_qpn h3 hpf' hne3 hv⟩
    obtain ⟨hp1_p, hm1, ht1, _, _⟩ := hprops p1 (hmem_R p1 (by simp))
    obtain ⟨hp2_p, hm2, ht2, _, hadm2⟩ := hprops p2 (hmem_R p2 (by simp))
    obtain ⟨hp3_p, hm3, ht3, _, hadm3⟩ := hprops p3 (hmem_R p3 (by simp))
    obtain ⟨hp4_p, hm4, ht4, _, hadm4⟩ := hprops p4 (hmem_R p4 (by simp))
    obtain ⟨hp5_p, hm5, ht5, hcat5, _⟩ := hprops p5 (hmem_R p5 (by simp))
    obtain ⟨hp6_p, hm6, ht6, _, _⟩ := hprops p6 (hmem_R p6 (by simp))
    have hN_eq : N = 81 * 15625 * (p1 * p1) * (p2 * p2) * (p3 * p3) *
        (p4 * p4) * (p5 * p5) * (p6 * p6) := by
      have hfac := Nat.prod_factorization_pow_eq_self hN_pos.ne'
      rw [Finsupp.prod, Nat.support_factorization] at hfac
      rw [← Finset.mul_prod_erase N.primeFactors _ h3_mem,
          ← Finset.mul_prod_erase (N.primeFactors.erase 3) _ h5_e3] at hfac
      change 3 ^ N.factorization 3 * (5 ^ N.factorization 5 *
          ∏ p ∈ R, p ^ N.factorization p) = N at hfac
      rw [hv3, hv5, hR_eq] at hfac
      rw [Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
          Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
          Finset.prod_insert (by simp; omega), Finset.prod_singleton] at hfac
      rw [hv_rest p1 (hmem_R p1 (by simp)), hv_rest p2 (hmem_R p2 (by simp)),
          hv_rest p3 (hmem_R p3 (by simp)), hv_rest p4 (hmem_R p4 (by simp)),
          hv_rest p5 (hmem_R p5 (by simp)), hv_rest p6 (hmem_R p6 (by simp))] at hfac
      rw [← hfac]; ring
    have hS_eq : sigma N = 121 * 19531 * (p1 * p1 + p1 + 1) * (p2 * p2 + p2 + 1) *
        (p3 * p3 + p3 + 1) * (p4 * p4 + p4 + 1) * (p5 * p5 + p5 + 1) * (p6 * p6 + p6 + 1) := by
      have hmul : sigma N = ∏ p ∈ N.primeFactors, sigma (p ^ N.factorization p) := by
        unfold sigma
        rw [Nat.sum_divisors hN_pos.ne']
        refine Finset.prod_congr rfl fun p hp => ?_
        rw [Nat.divisors_prime_pow (Nat.prime_of_mem_primeFactors hp), Finset.sum_map]; rfl
      rw [← Finset.mul_prod_erase N.primeFactors _ h3_mem,
          ← Finset.mul_prod_erase (N.primeFactors.erase 3) _ h5_e3] at hmul
      change sigma N = sigma (3 ^ N.factorization 3) * (sigma (5 ^ N.factorization 5) *
          ∏ p ∈ R, sigma (p ^ N.factorization p)) at hmul
      rw [hv3, hv5, hR_eq] at hmul
      rw [Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
          Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
          Finset.prod_insert (by simp; omega), Finset.prod_singleton] at hmul
      rw [hv_rest p1 (hmem_R p1 (by simp)), hv_rest p2 (hmem_R p2 (by simp)),
          hv_rest p3 (hmem_R p3 (by simp)), hv_rest p4 (hmem_R p4 (by simp)),
          hv_rest p5 (hmem_R p5 (by simp)), hv_rest p6 (hmem_R p6 (by simp)),
          sigma_prime_sq hp1_p, sigma_prime_sq hp2_p, sigma_prime_sq hp3_p,
          sigma_prime_sq hp4_p, sigma_prime_sq hp5_p, sigma_prime_sq hp6_p,
          show sigma (3 ^ 4) = 121 by rw [sigma_prime_pow4 (by decide)]; norm_num,
          show sigma (5 ^ 6) = 19531 by rw [sigma_prime_pow6 (by decide)]; norm_num] at hmul
      rw [hmul]; ring
    have heq : 121 * 19531 * (p1 * p1 + p1 + 1) * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) *
        (p4 * p4 + p4 + 1) * (p5 * p5 + p5 + 1) * (p6 * p6 + p6 + 1) =
        2 * (81 * 15625 * (p1 * p1) * (p2 * p2) * (p3 * p3) * (p4 * p4) * (p5 * p5) * (p6 * p6)) + 1 := by
      rw [← hS_eq, ← hN_eq, h_qpn.2]
    have h16_all : (121 * 19531 * (p1 * p1 + p1 + 1) * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) *
        (p4 * p4 + p4 + 1) * (p5 * p5 + p5 + 1) * (p6 * p6 + p6 + 1)) % 16 = 3 := by
      rw [heq, ← hN_eq]; exact two_mul_odd_sq_add_one_mod_16 h_qpn
    by_cases hp1_17 : p1 = 17
    · subst hp1_17
      have heq3 : S3 * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) * (p4 * p4 + p4 + 1) *
          (p5 * p5 + p5 + 1) * (p6 * p6 + p6 + 1) =
          2 * (N3 * (p2 * p2) * (p3 * p3) * (p4 * p4) * (p5 * p5) * (p6 * p6)) + 1 := by
        have hN3 : N3 = 81 * 15625 * (17 * 17) := by decide
        have hS3 : S3 = 121 * 19531 * (17 * 17 + 17 + 1) := by decide
        rw [hN3, hS3]; exact heq
      have h16_3 : (S3 * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) * (p4 * p4 + p4 + 1) *
          (p5 * p5 + p5 + 1) * (p6 * p6 + p6 + 1)) % 16 = 3 := by
        have hS3 : S3 = 121 * 19531 * (17 * 17 + 17 + 1) := by decide
        rw [hS3]; exact h16_all
      unfold checkP2CoverO22 at hp2_cov
      simp only [Bool.and_eq_true] at hp2_cov
      obtain ⟨hub5, htree2⟩ := hp2_cov
      unfold checkUB5 at hub5
      simp only [nat_add_eq, nat_mul_eq, Nat.ble_eq] at hub5
      have hp2_le : p2 ≤ 606 := by
        by_contra hgt; push Not at hgt
        exact ub5_sq (by decide) (by decide) hub5 hgt
          (Nat.lt_trans hgt h23) (Nat.lt_trans (Nat.lt_trans hgt h23) h34)
          (Nat.lt_trans (Nat.lt_trans (Nat.lt_trans hgt h23) h34) h45)
          (Nat.lt_trans (Nat.lt_trans (Nat.lt_trans (Nat.lt_trans hgt h23) h34) h45) h56) heq3
      have hp2_ok := checkRangeTree_sound _ 606 10 18 htree2 p2
        (Nat.succ_le_of_lt h12) (Nat.lt_of_le_of_lt hp2_le (by decide)) hp2_le
      simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, hadm2, ↓reduceIte,
        nat_mul_eq, nat_add_eq, Nat.ble_eq] at hp2_ok
      have hS4_lt : S3 * (p2 * p2 + p2 + 1) < 2 * (N3 * (p2 * p2)) := by
        by_contra hge; push Not at hge
        have hA2 : 2 ≤ S3 * (p2 * p2 + p2 + 1) :=
          le_trans (by decide : 2 ≤ S3) (Nat.le_mul_of_pos_right S3 (Nat.succ_pos _))
        have h3_le : p3 * p3 + 1 ≤ p3 * p3 + p3 + 1 :=
          Nat.add_le_add_right (Nat.le_add_right (p3 * p3) p3) 1
        have h4_le : p4 * p4 ≤ p4 * p4 + p4 + 1 := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)
        have h5_le : p5 * p5 ≤ p5 * p5 + p5 + 1 := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)
        have h6_le : p6 * p6 ≤ p6 * p6 + p6 + 1 := Nat.le_trans (Nat.le_add_right _ _) (Nat.le_succ _)
        have hK_pos : 1 ≤ (p4 * p4) * (p5 * p5) * (p6 * p6) :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hp4_p.pos hp4_p.pos) (Nat.mul_pos hp5_p.pos hp5_p.pos))
            (Nat.mul_pos hp6_p.pos hp6_p.pos)
        have hmul1 : S3 * (p2 * p2 + p2 + 1) * (p3 * p3 + 1) * (p4 * p4) * (p5 * p5) * (p6 * p6) ≤
            S3 * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) * (p4 * p4 + p4 + 1) *
              (p5 * p5 + p5 + 1) * (p6 * p6 + p6 + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h3_le) h4_le) h5_le) h6_le
        rw [heq3] at hmul1
        have hmul2 : 2 * (N3 * (p2 * p2)) * (p3 * p3) * ((p4 * p4) * (p5 * p5) * (p6 * p6)) +
            S3 * (p2 * p2 + p2 + 1) * ((p4 * p4) * (p5 * p5) * (p6 * p6)) ≤
            S3 * (p2 * p2 + p2 + 1) * (p3 * p3 + 1) * (p4 * p4) * (p5 * p5) * (p6 * p6) := by
          have h1 : 2 * (N3 * (p2 * p2)) * (p3 * p3) ≤ S3 * (p2 * p2 + p2 + 1) * (p3 * p3) :=
            Nat.mul_le_mul_right _ hge
          have h2 := Nat.mul_le_mul_right ((p4 * p4) * (p5 * p5) * (p6 * p6))
            (Nat.add_le_add_right h1 (S3 * (p2 * p2 + p2 + 1)))
          calc 2 * (N3 * (p2 * p2)) * (p3 * p3) * ((p4 * p4) * (p5 * p5) * (p6 * p6)) +
                S3 * (p2 * p2 + p2 + 1) * ((p4 * p4) * (p5 * p5) * (p6 * p6))
              = (2 * (N3 * (p2 * p2)) * (p3 * p3) + S3 * (p2 * p2 + p2 + 1)) *
                ((p4 * p4) * (p5 * p5) * (p6 * p6)) := by ring
            _ ≤ (S3 * (p2 * p2 + p2 + 1) * (p3 * p3) + S3 * (p2 * p2 + p2 + 1)) *
                ((p4 * p4) * (p5 * p5) * (p6 * p6)) := h2
            _ = S3 * (p2 * p2 + p2 + 1) * (p3 * p3 + 1) * (p4 * p4) * (p5 * p5) * (p6 * p6) := by ring
        have hcomb := le_trans hmul2 hmul1
        have hrhs : 2 * (N3 * (p2 * p2) * (p3 * p3) * (p4 * p4) * (p5 * p5) * (p6 * p6)) + 1 =
            2 * (N3 * (p2 * p2)) * (p3 * p3) * ((p4 * p4) * (p5 * p5) * (p6 * p6)) + 1 := by ring
        rw [hrhs] at hcomb
        have hle1 : S3 * (p2 * p2 + p2 + 1) * ((p4 * p4) * (p5 * p5) * (p6 * p6)) ≤ 1 :=
          Nat.le_of_add_le_add_left hcomb
        have hge2 : 2 ≤ S3 * (p2 * p2 + p2 + 1) * ((p4 * p4) * (p5 * p5) * (p6 * p6)) :=
          le_trans hA2 (Nat.le_mul_of_pos_right _ hK_pos)
        exact absurd (le_trans hge2 hle1) (by decide)
      have hnot4 : ¬ (2 * (N3 * (p2 * p2)) ≤ S3 * (p2 * p2 + p2 + 1)) := hS4_lt.not_ge
      simp only [hnot4, ↓reduceIte, List.any_eq_true, nat_beq_eq_beq, beq_iff_eq] at hp2_ok
      obtain ⟨⟨p2', hi3⟩, hmem2, hp2'_eq⟩ := hp2_ok
      subst hp2'_eq
      have hp3_cov1 := checkP3CoverList_mem p2SpecsO22 (p2', hi3) hp3_cov hmem2
      unfold checkP3CoverOne at hp3_cov1
      simp only [Bool.and_eq_true, nat_mul_eq, nat_add_eq, nat_sub_eq] at hp3_cov1
      obtain ⟨hub4, htree3⟩ := hp3_cov1
      unfold checkUB4 at hub4
      simp only [nat_add_eq, nat_mul_eq, Nat.ble_eq] at hub4
      have hp3_le : p3 ≤ hi3 := by
        by_contra hgt; push Not at hgt
        exact ub4_mixed (Nat.mul_pos (by decide) (Nat.succ_pos _)) hub4
          (sigma2_mul_lt_succ_mul_sq (by omega))
          (sigma2_mul_lt_succ_mul_sq (by omega))
          (sigma2_mul_lt_succ_mul_sq (by omega))
          (sigma2_mul_lt_succ_mul_sq (by omega)) heq3
      have hp3_ok := checkRangeTree_sound _ hi3 (Nat.log2 (hi3 - (p2' + 1) + 1) + 1) (p2' + 1)
        htree3 p3 (by omega) (by have := lt_two_pow_log2_succ (hi3 - (p2' + 1) + 1); omega) hp3_le
      simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, hadm3, ↓reduceIte,
        Nat.ble_eq] at hp3_ok
      set N4 := N3 * (p2' * p2')
      set S4 := S3 * (p2' * p2' + p2' + 1)
      have hS5_ge : 2 ≤ S4 * (p3 * p3 + p3 + 1) :=
        le_trans (by decide : 2 ≤ S3)
          (le_trans (Nat.le_mul_of_pos_right S3 (Nat.succ_pos _))
            (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
      have hS5_lt : S4 * (p3 * p3 + p3 + 1) < 2 * (N4 * (p3 * p3)) :=
        overflow_3_mixed hS5_ge (by omega) (by omega) (by omega)
          (Nat.mul_pos (by omega) (by omega)) heq3
      have hnot5 : ¬ (2 * (N4 * (p3 * p3)) ≤ S4 * (p3 * p3 + p3 + 1)) := hS5_lt.not_ge
      simp only [hnot5, ↓reduceIte] at hp3_ok
      split at hp3_ok
      · rename_i hwit3
        exact hasCattaneoWit_sound h_qpn (hpf p3 (hmem_R p3 (by simp)))
          (hv_rest p3 (hmem_R p3 (by simp))) p3WitsO22 hwit3
      · have hS3_16 : S3 % 16 = 1 ∨ S3 % 16 = 3 ∨ S3 % 16 = 9 ∨ S3 % 16 = 11 := by decide
        have hS5_16 := odd_sq_mod16_mul (odd_sq_mod16_mul hS3_16 hm2) hm3
        split at hp3_ok
        · rename_i hdom
          simp only [Bool.and_eq_true, Nat.beq_eq] at hdom
          obtain ⟨rfl, rfl⟩ := hdom
          have hN5_eq : N3 * (167 * 167) * (449 * 449) = N5_dom := by decide
          have hS5_eq : S3 * (167 * 167 + 167 + 1) * (449 * 449 + 449 + 1) = S5_dom := by decide
          have hS5_16_dom : S5_dom % 16 = 1 ∨ S5_dom % 16 = 3 ∨ S5_dom % 16 = 9 ∨ S5_dom % 16 = 11 := by
            decide
          dsimp only [N4, S4] at heq3 h16_3
          rw [hN5_eq] at heq3
          rw [hS5_eq] at heq3 h16_3
          by_cases hp4_small : p4 ≤ 53980
          · have hov := dom_small_p4_overflow hp4_small
            have hp5_pos : 0 < p5 := Nat.lt_trans (by decide) hp5_p.one_lt
            have hp6_pos : 0 < p6 := Nat.lt_trans (by decide) hp6_p.one_lt
            have hlt := overflow_2_mixed (le_trans (by decide : 2 ≤ S5_dom)
                (Nat.le_mul_of_pos_right S5_dom (Nat.succ_pos _)))
              (Nat.add_le_add_right (Nat.le_add_right (p5 * p5) p5) 1)
              (Nat.add_le_add_right (Nat.le_add_right (p6 * p6) p6) 1)
              (Nat.mul_pos hp5_pos hp5_pos) heq3
            exact absurd hlt (not_lt.mpr hov)
          · unfold checkDomUB3 checkUB3 at hdom_ub3
            simp only [nat_add_eq, nat_mul_eq, Nat.ble_eq] at hdom_ub3
            have hp4_le : p4 ≤ 161941 := by
              by_contra hgt; push Not at hgt
              have h4_gt : 161941 < p4 := hgt
              have h5_gt : 161941 < p5 := Nat.lt_trans h4_gt h45
              have h6_gt : 161941 < p6 := Nat.lt_trans h5_gt h56
              exact ub3_mixed (by decide) hdom_ub3
                (sigma2_mul_lt_succ_mul_sq h4_gt)
                (sigma2_mul_lt_succ_mul_sq h5_gt)
                (sigma2_mul_lt_succ_mul_sq h6_gt) heq3
            have hrun : ∀ lo hi wits, lo ≤ p4 → p4 ≤ hi → checkDomRange lo hi wits = true → False :=
              fun lo hi wits hlo hhi hchk =>
                checkP4Range_sound h_qpn (by decide) (by decide) hS5_16_dom hlo hhi h45 h56
                  (hpf p4 (hmem_R p4 (by simp))) (hv_rest p4 (hmem_R p4 (by simp)))
                  hadm4 hm4 hm5 hp5_p hcat5 hm6 h16_3 heq3 hchk
            have hnext : ∀ {a : ℕ}, ¬ p4 ≤ a → a + 1 ≤ p4 :=
              fun h => Nat.succ_le_of_lt (Nat.lt_of_not_ge h)
            by_cases h0 : p4 ≤ 54448; · exact hrun 53981 54448 domWitsO22_0 (hnext hp4_small) h0 hd0
            by_cases h1 : p4 ≤ 54520; · exact hrun 54449 54520 domWitsO22_1 (hnext h0) h1 hd1
            by_cases h2 : p4 ≤ 54616; · exact hrun 54521 54616 domWitsO22_2 (hnext h1) h2 hd2
            by_cases h3 : p4 ≤ 54982; · exact hrun 54617 54982 domWitsO22_3 (hnext h2) h3 hd3
            by_cases h4 : p4 ≤ 55438; · exact hrun 54983 55438 domWitsO22_4 (hnext h3) h4 hd4
            by_cases h5 : p4 ≤ 56086; · exact hrun 55439 56086 domWitsO22_5 (hnext h4) h5 hd5
            by_cases h6 : p4 ≤ 56686; · exact hrun 56087 56686 domWitsO22_6 (hnext h5) h6 hd6
            by_cases h7 : p4 ≤ 57118; · exact hrun 56687 57118 domWitsO22_7 (hnext h6) h7 hd7
            by_cases h8 : p4 ≤ 57976; · exact hrun 57119 57976 domWitsO22_8 (hnext h7) h8 hd8
            by_cases h9 : p4 ≤ 58942; · exact hrun 57977 58942 domWitsO22_9 (hnext h8) h9 hd9
            by_cases h10 : p4 ≤ 60496; · exact hrun 58943 60496 domWitsO22_10 (hnext h9) h10 hd10
            by_cases h11 : p4 ≤ 63376; · exact hrun 60497 63376 domWitsO22_11 (hnext h10) h11 hd11
            by_cases h12 : p4 ≤ 66862; · exact hrun 63377 66862 domWitsO22_12 (hnext h11) h12 hd12
            by_cases h13 : p4 ≤ 69472; · exact hrun 66863 69472 domWitsO22_13 (hnext h12) h13 hd13
            by_cases h14 : p4 ≤ 74902; · exact hrun 69473 74902 domWitsO22_14 (hnext h13) h14 hd14
            by_cases h15 : p4 ≤ 79816; · exact hrun 74903 79816 domWitsO22_15 (hnext h14) h15 hd15
            by_cases h16 : p4 ≤ 86398; · exact hrun 79817 86398 domWitsO22_16 (hnext h15) h16 hd16
            by_cases h17 : p4 ≤ 94582; · exact hrun 86399 94582 domWitsO22_17 (hnext h16) h17 hd17
            by_cases h18 : p4 ≤ 103528; · exact hrun 94583 103528 domWitsO22_18 (hnext h17) h18 hd18
            by_cases h19 : p4 ≤ 114112; · exact hrun 103529 114112 domWitsO22_19 (hnext h18) h19 hd19
            by_cases h20 : p4 ≤ 130438; · exact hrun 114113 130438 domWitsO22_20 (hnext h19) h20 hd20
            exact hrun 130439 161941 domWitsO22_21 (hnext h20) hp4_le hd21
        · simp only [List.any_eq_true, Bool.and_eq_true, Nat.beq_eq] at hp3_ok
          obtain ⟨⟨a, b, hi4⟩, hmem_oth, ha_eq, hb_eq⟩ := hp3_ok
          subst ha_eq; subst hb_eq
          have hoth_all := checkOtherList_append otherTriplesO22_0 otherTriplesO22_1 hoth0 hoth1
          have hoth := checkOtherList_mem otherTriplesO22 (a, b, hi4) hoth_all hmem_oth
          unfold checkOtherTriple at hoth
          dsimp only [N4, S4] at hnot5
          simp only [nat_mul_eq, nat_add_eq, NumberTheory.ReflectivePrimitives.cond_eq_ite,
            Nat.ble_eq, hnot5, ↓reduceIte, Bool.and_eq_true] at hoth
          obtain ⟨hub3, hp4_rng⟩ := hoth
          unfold checkUB3 at hub3
          simp only [nat_add_eq, nat_mul_eq, Nat.ble_eq] at hub3
          have hp4_le : p4 ≤ hi4 := by
            by_contra hgt; push Not at hgt
            exact ub3_mixed (by dsimp only [S4] at hS5_ge; omega) hub3
              (sigma2_mul_lt_succ_mul_sq (by omega))
              (sigma2_mul_lt_succ_mul_sq (by omega))
              (sigma2_mul_lt_succ_mul_sq (by omega)) heq3
          exact checkP4Range_sound h_qpn
            (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega)))
              (Nat.mul_pos (by omega) (by omega)))
            hS5_ge hS5_16 (show b + 1 ≤ p4 by dsimp only at h34; omega) hp4_le h45 h56
            (hpf p4 (hmem_R p4 (by simp))) (hv_rest p4 (hmem_R p4 (by simp)))
            hadm4 hm4 hm5 hp5_p hcat5 hm6 h16_3 heq3 hp4_rng
    · obtain ⟨hb1, hb2, hb3, hb4, hb5, hb6⟩ := v2_no17_ge_bounds hp1_17 h12 h23 h34 h45 h56
        hp1_p hm1 ht1 hp2_p hm2 ht2 hp3_p hm3 ht3 hp4_p hm4 ht4 hp5_p hm5 ht5 hp6_p hm6 ht6
      exact refute_omega22_no17 hb1 hb2 hb3 hb4 hb5 hb6 heq
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | [_, _, _, _, _] |
    _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => rw [hL] at hL_len; simp at hL_len

/-- Soundness of `Div15Omega22Check.omegaCeiling` backed by `qpn_prefix_upper_bound_le`. -/
@[ualbf_core_theorem]
theorem checkDiv15Omega22_omegaCeiling_sound
    {N rem : ℕ} {es : List UALBF.QPN.ReflectiveCertCore.Entry}
    (h_qpn : IsQuasiperfect N)
    (hv : UALBF.QPN.ReflectiveCertSoundness.ValidEntries N es)
    (hrem : (N.primeFactors \ (es.map (·.p)).toFinset).card ≤ rem)
    (hcheck : checkDiv15Omega22 (.omegaCeiling es rem) = true) :
    False :=
  UALBF.QPN.ReflectiveCertSoundness.checkOmegaCeilingEntries_sound h_qpn hv hrem hcheck

/-- Soundness of `Div15Omega22Check.cofactorPowDvd` backed by `qpn_cofactor_pow_dvd`. -/
@[ualbf_core_theorem]
theorem checkDiv15Omega22_cofactorPowDvd_sound
    {N rem idx : ℕ} {es : List UALBF.QPN.ReflectiveCertCore.Entry}
    (h_qpn : IsQuasiperfect N)
    (hv : UALBF.QPN.ReflectiveCertSoundness.ValidEntries N es)
    (hrem : (N.primeFactors \ (es.map (·.p)).toFinset).card ≤ rem)
    (hcheck : checkDiv15Omega22 (.cofactorPowDvd es rem idx) = true) :
    False :=
  UALBF.QPN.ReflectiveCertSoundness.checkCofactorPowDvdEntries_sound h_qpn hv hrem hcheck

end UALBF.QPN.Div15Omega22
