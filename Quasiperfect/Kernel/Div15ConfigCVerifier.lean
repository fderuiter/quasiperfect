import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import NumberTheory.Attributes
import Quasiperfect.Kernel.ReflectiveCertSoundness.OmegaCofactor
import Quasiperfect.Kernel.Div15ConfigCVerifier.No17
/-!
# Master Soundness Verifier for `15 ∣ N` Config C (`(4, 6, 6, 2^4)`, `τ(N) = 19,845`)

Proves `qpn_div15_config_c_refuted_of_cert`: no quasiperfect number `N` with `15 ∣ N`
and `ω(N) = 7` can have prime factorization `3^4 * 5^6 * q^6 * p_1^2 * p_2^2 * p_3^2 * p_4^2`.

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.Div15ConfigC

open Finset Nat
open UALBF
open NumberTheory.Arithmetic
open NumberTheory.ReflectivePrimitives
open UALBF.QPN.Div15Omega20
open UALBF.QPN.Div15ConfigB
open UALBF.QPN.Div15Mixed
open UALBF.QPN.Div15ConfigDE

private lemma checkPos0List_append :
    ∀ (l1 l2 : List (ℕ × ℕ)),
      checkPos0List l1 = true → checkPos0List l2 = true → checkPos0List (l1 ++ l2) = true
  | [], _, _, h2 => h2
  | (_, _) :: tl, l2, h1, h2 => by
    unfold checkPos0List at h1 ⊢
    simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite] at h1 ⊢
    split at h1
    · rename_i hhd; simp [hhd, checkPos0List_append tl l2 h1 h2]
    · simp at h1

private lemma checkPos2List_append :
    ∀ (l1 l2 : List (ℕ × ℕ)),
      checkPos2List l1 = true → checkPos2List l2 = true → checkPos2List (l1 ++ l2) = true
  | [], _, _, h2 => h2
  | (_, _) :: tl, l2, h1, h2 => by
    unfold checkPos2List at h1 ⊢
    simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite] at h1 ⊢
    split at h1
    · rename_i hhd; simp [hhd, checkPos2List_append tl l2 h1 h2]
    · simp at h1

private lemma small_q_overflow_N3 {q : ℕ} (hq_gt5 : 5 < q) (hq_lt18 : q < 18)
    (hq8 : q % 8 = 5 ∨ q % 8 = 7) :
    2 * (N3 * q ^ 6) ≤ S3 * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) := by
  have : q = 7 ∨ q = 13 ∨ q = 15 := by omega
  rcases this with rfl | rfl | rfl <;> decide

private lemma refute_configC_with17 {q a2 a3 a4 : ℕ}
    (hq_p : q.Prime) (hq_gt5 : 5 < q) (hq8 : q % 8 = 5 ∨ q % 8 = 7)
    (hadm_q : isAdmissibleV6 q = true) (hcat_q : isCattaneoBadV6 q = false)
    (hq_ne2 : q ≠ a2) (hq_ne3 : q ≠ a3) (hq_ne4 : q ≠ a4)
    (ha2_gt17 : 17 < a2) (h23 : a2 < a3) (h34 : a3 < a4)
    (hm2 : a2 % 24 = 17 ∨ a2 % 24 = 23) (hadm2 : isAdmissibleV2 a2 = true)
    (ha3_p : a3.Prime) (hm3 : a3 % 24 = 17 ∨ a3 % 24 = 23)
    (hcat3 : isCattaneoBadV2 a3 = false) (hadm3 : isAdmissibleV2 a3 = true)
    (hm4 : a4 % 24 = 17 ∨ a4 % 24 = 23)
    (h16_3 : (S3 * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) *
      (a2 * a2 + a2 + 1) * (a3 * a3 + a3 + 1) * (a4 * a4 + a4 + 1)) % 16 = 3)
    (heq3 : S3 * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) *
      (a2 * a2 + a2 + 1) * (a3 * a3 + a3 + 1) * (a4 * a4 + a4 + 1) =
      2 * (N3 * q ^ 6 * (a2 * a2) * (a3 * a3) * (a4 * a4)) + 1)
    (hpos0_cov : checkPos0Cover pos0SpecsC = true)
    (hpos0_all : checkPos0List pos0SpecsC = true)
    (hp2_cov : checkP2Cover N3 S3 485 p2SpecsC = true)
    (hpos1_list : checkPos1List p2SpecsC = true)
    (hpos2_all : checkPos2List p2SpecsC = true)
    (hpos3_list : checkPos3List p2SpecsC = true) : False := by
  by_cases hq_lt2 : q < a2
  · clear hp2_cov hpos1_list hpos2_all hpos3_list
    have hS4_lt : S3 * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) < 2 * (N3 * q ^ 6) :=
      overflow_3_mixed (le_trans (by decide : 2 ≤ S3)
        (Nat.le_mul_of_pos_right S3 (Nat.succ_pos _)))
        (by omega) (by omega) (by omega) (Nat.mul_pos (by omega) (by omega)) heq3
    have hq_ge18 : 18 ≤ q := by
      by_contra hlt; push Not at hlt
      have := small_q_overflow_N3 hq_gt5 hlt hq8; omega
    unfold checkPos0Cover at hpos0_cov
    simp only [Bool.and_eq_true] at hpos0_cov
    obtain ⟨hub4, hcov0⟩ := hpos0_cov
    unfold checkUB4 at hub4
    simp only [nat_add_eq, nat_mul_eq, Nat.ble_eq] at hub4
    have hq_le : q ≤ 485 := by
      clear hcov0 hpos0_all
      by_contra hgt; push Not at hgt
      exact ub4_mixed (by decide) hub4
        (sigma6_mul_lt_succ_mul_pow6 (by clear hub4; omega))
        (sigma2_mul_lt_succ_mul_sq (by clear hub4; omega))
        (sigma2_mul_lt_succ_mul_sq (by clear hub4; omega))
        (sigma2_mul_lt_succ_mul_sq (by clear hub4; omega)) heq3
    have hcov_q := checkRangeTree_sound _ 485 9 18 hcov0 q hq_ge18 (by omega) hq_le
    rw [pow6_eq, sigma6_eq] at hcov_q
    simp only [hadm_q, nat_mul_eq, NumberTheory.ReflectivePrimitives.cond_eq_ite,
      Nat.ble_eq] at hcov_q
    have hnot4 : ¬ (2 * (N3 * q ^ 6) ≤
        S3 * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1)) := hS4_lt.not_ge
    simp only [hnot4, ↓reduceIte, List.any_eq_true, nat_beq_eq_beq, beq_iff_eq] at hcov_q
    obtain ⟨⟨q', hi2⟩, hmem0, hq'_eq⟩ := hcov_q
    subst hq'_eq
    have hchk0 := list_extract (fun e => checkPos0One e.1 e.2) checkPos0List
      (fun ⟨a, b⟩ l h => by
        unfold checkPos0List at h
        simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite] at h
        split at h
        · rename_i hhd; exact ⟨hhd, h⟩
        · simp at h)
      pos0SpecsC (q', hi2) hpos0_all hmem0
    exact checkPos0One_sound hq8 hq_ge18 hq_lt2 h23 h34 hadm2 hm2 hm3 ha3_p hcat3 hm4
      h16_3 heq3 hchk0
  · clear hpos0_cov hpos0_all
    have ha2_lt_q : a2 < q := by omega
    unfold checkP2Cover at hp2_cov
    simp only [Bool.and_eq_true, nat_add_eq, nat_sub_eq] at hp2_cov
    obtain ⟨hub4, hcov2⟩ := hp2_cov
    unfold checkUB4 at hub4
    simp only [nat_add_eq, nat_mul_eq, Nat.ble_eq] at hub4
    have ha2_le : a2 ≤ 485 := by
      clear hcov2 hpos1_list hpos2_all hpos3_list
      by_contra hgt; push Not at hgt
      exact ub4_mixed (by decide) hub4
        (sigma6_mul_lt_succ_mul_pow6 (by clear hub4; omega))
        (sigma2_mul_lt_succ_mul_sq (by clear hub4; omega))
        (sigma2_mul_lt_succ_mul_sq (by clear hub4; omega))
        (sigma2_mul_lt_succ_mul_sq (by clear hub4; omega)) heq3
    have ha2_lt_tree : a2 < 18 + 2 ^ (Nat.log2 (485 - 18 + 1) + 1) :=
      Nat.lt_of_le_of_lt ha2_le (by decide)
    have hcov_a2 := checkRangeTree_sound _ 485 (Nat.log2 (485 - 18 + 1) + 1) 18 hcov2 a2
      (by clear hub4; omega) ha2_lt_tree ha2_le
    simp only [hadm2, nat_mul_eq, NumberTheory.ReflectivePrimitives.cond_eq_ite,
      Nat.ble_eq] at hcov_a2
    have hS4_lt : S3 * (a2 * a2 + a2 + 1) < 2 * (N3 * (a2 * a2)) :=
      overflow_3_mixed (le_trans (by decide : 2 ≤ S3)
        (Nat.le_mul_of_pos_right S3 (Nat.succ_pos _)))
        (show q ^ 6 + 1 ≤ q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1 by omega)
        (show a3 * a3 + 1 ≤ a3 * a3 + a3 + 1 by omega)
        (show a4 * a4 + 1 ≤ a4 * a4 + a4 + 1 by omega)
        (Nat.pow_pos (by omega))
        (by rw [show S3 * (a2 * a2 + a2 + 1) * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) *
          (a3 * a3 + a3 + 1) * (a4 * a4 + a4 + 1) =
          S3 * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * (a2 * a2 + a2 + 1) *
          (a3 * a3 + a3 + 1) * (a4 * a4 + a4 + 1) by ring, heq3]; ring)
    have hnot4 : ¬ (2 * (N3 * (a2 * a2)) ≤ S3 * (a2 * a2 + a2 + 1)) := hS4_lt.not_ge
    simp only [hnot4, ↓reduceIte, List.any_eq_true, nat_beq_eq_beq, beq_iff_eq] at hcov_a2
    obtain ⟨⟨p2', hi_b⟩, hmem2, hp2'_eq⟩ := hcov_a2
    subst hp2'_eq
    have hp2'_ge18 : 18 ≤ p2' := by clear hub4 hcov2 hS4_lt hnot4; omega
    by_cases hq_lt3 : q < a3
    · have hchk1 := list_extract (fun e => checkPos1One e.1 e.2) checkPos1List
        (fun ⟨a, b⟩ l h => by
          unfold checkPos1List at h
          simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite] at h
          split at h
          · rename_i hhd; exact ⟨hhd, h⟩
          · simp at h)
        p2SpecsC (p2', hi_b) hpos1_list hmem2
      exact checkPos1One_sound hp2'_ge18 hm2 ha2_lt_q hq_lt3 h34 hq8 hadm_q hm3 ha3_p hcat3 hm4
        (by rw [show S3 * (p2' * p2' + p2' + 1) *
            (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) *
            (a3 * a3 + a3 + 1) * (a4 * a4 + a4 + 1) =
            S3 * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) *
            (p2' * p2' + p2' + 1) * (a3 * a3 + a3 + 1) * (a4 * a4 + a4 + 1) by ring]; exact h16_3)
        (by rw [show S3 * (p2' * p2' + p2' + 1) *
            (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) *
            (a3 * a3 + a3 + 1) * (a4 * a4 + a4 + 1) =
            S3 * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) *
            (p2' * p2' + p2' + 1) * (a3 * a3 + a3 + 1) * (a4 * a4 + a4 + 1) by ring, heq3]; ring)
        hchk1
    · by_cases hq_lt4 : q < a4
      · have hchk2 := list_extract (fun e => checkPos2One e.1 e.2) checkPos2List
          (fun ⟨a, b⟩ l h => by
            unfold checkPos2List at h
            simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite] at h
            split at h
            · rename_i hhd; exact ⟨hhd, h⟩
            · simp at h)
          p2SpecsC (p2', hi_b) hpos2_all hmem2
        exact checkPos2One_sound hp2'_ge18 h23 (by clear hub4 hcov2 hS4_lt hnot4; omega)
          hq_lt4 hadm3 hq_p hq8 hcat_q
          (by rw [show S3 * (p2' * p2' + p2' + 1) * (a3 * a3 + a3 + 1) *
              (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * (a4 * a4 + a4 + 1) =
              S3 * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) *
              (p2' * p2' + p2' + 1) * (a3 * a3 + a3 + 1) * (a4 * a4 + a4 + 1) by ring, heq3]; ring)
          hchk2
      · have hchk3 := list_extract (fun e => checkPos3One e.1 e.2) checkPos3List
          (fun ⟨a, b⟩ l h => by
            unfold checkPos3List at h
            simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite] at h
            split at h
            · rename_i hhd; exact ⟨hhd, h⟩
            · simp at h)
          p2SpecsC (p2', hi_b) hpos3_list hmem2
        exact checkPos3One_sound hp2'_ge18 h23 h34
          (lt_of_le_of_ne (not_lt.mp hq_lt4) hq_ne4.symm) hadm3 hm4
          (by rw [show S3 * (p2' * p2' + p2' + 1) * (a3 * a3 + a3 + 1) * (a4 * a4 + a4 + 1) *
              (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) =
              S3 * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) *
              (p2' * p2' + p2' + 1) * (a3 * a3 + a3 + 1) * (a4 * a4 + a4 + 1) by ring, heq3]; ring)
          hchk3

theorem qpn_div15_config_c_refuted_of_cert
    (h_floor : UALBF.QPN.ValuationOrder.checkFloorTable UALBF.QPN.ValuationOrder.improvedPrimeFloorTable = true)
    (hcert : checkDiv15ConfigC .full = true) {N q : ℕ}
    (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N) (h5 : 5 ∣ N)
    (hcard : N.primeFactors.card = 7)
    (hv3 : N.factorization 3 = 4) (hv5 : N.factorization 5 = 6)
    (hq : q ∈ (N.primeFactors.erase 3).erase 5) (hvq : N.factorization q = 6)
    (hv_rest : ∀ p ∈ ((N.primeFactors.erase 3).erase 5).erase q, N.factorization p = 2) :
    False := by
  unfold checkDiv15ConfigC at hcert
  simp only [Bool.and_eq_true] at hcert
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hno17_cov, hno17_list⟩, hpos0_cov⟩, hpos0_0⟩, hpos0_1⟩,
    hp2_cov⟩, hpos1_list⟩, hpos2_hd⟩, hpos2_tl⟩, hpos3_list⟩ := hcert
  have h3_mem : 3 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, h_qpn.1.ne'⟩
  have h5_mem : 5 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h5, h_qpn.1.ne'⟩
  have h5_e3 : 5 ∈ N.primeFactors.erase 3 := Finset.mem_erase.mpr ⟨by decide, h5_mem⟩
  have hq_ne5 : q ≠ 5 := (Finset.mem_erase.mp hq).1
  have hq_e3 : q ∈ N.primeFactors.erase 3 := (Finset.mem_erase.mp hq).2
  have hq_ne3 : q ≠ 3 := (Finset.mem_erase.mp hq_e3).1
  have hq_pf : q ∈ N.primeFactors := (Finset.mem_erase.mp hq_e3).2
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
  have hq_odd : q % 2 = 1 := by
    have := (UALBF.QPN.BasicProperties.qpn_is_odd_square h_qpn).1
    have hq_dvd : q ∣ N := (Nat.mem_primeFactors.mp hq_pf).2.1
    have hq_ne2 : q ≠ 2 := by
      rintro rfl; obtain ⟨k, hk⟩ := hq_dvd; obtain ⟨m, hm⟩ := this; omega
    rcases hq_p.eq_two_or_odd with rfl | hodd
    · exact absurd rfl hq_ne2
    · exact hodd
  have hq_gt5 : 5 < q := by have := hq_p.two_le; omega
  set R := ((N.primeFactors.erase 3).erase 5).erase q
  have hR_card : R.card = 4 := by
    rw [Finset.card_erase_of_mem hq, Finset.card_erase_of_mem h5_e3,
        Finset.card_erase_of_mem h3_mem]; omega
  set L := R.sort (· ≤ ·)
  have hL_len : L.length = 4 := by rw [Finset.length_sort, hR_card]
  have hL_sorted : L.Pairwise (· ≤ ·) := R.pairwise_sort (· ≤ ·)
  have hL_nodup : L.Nodup := R.sort_nodup (· ≤ ·)
  match hL_eq : L with
  | [a1, a2, a3, a4] =>
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hL_sorted
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hL_nodup
    obtain ⟨⟨h12_le, _, _⟩, ⟨h23_le, _⟩, h34_le, _⟩ := hL_sorted
    obtain ⟨⟨h12_ne, _, _⟩, ⟨h23_ne, _⟩, h34_ne, _⟩ := hL_nodup
    have h12 : a1 < a2 := lt_of_le_of_ne h12_le h12_ne
    have h23 : a2 < a3 := lt_of_le_of_ne h23_le h23_ne
    have h34 : a3 < a4 := lt_of_le_of_ne h34_le h34_ne
    have hmem_R : ∀ x, x ∈ R ↔ x = a1 ∨ x = a2 ∨ x = a3 ∨ x = a4 := by
      intro x; rw [← Finset.mem_sort (r := (· ≤ ·))]; change x ∈ L ↔ _; rw [hL_eq]; simp
    have hp_mem : ∀ x ∈ ({a1, a2, a3, a4} : Finset ℕ), x ∈ R := by
      intro x hx; rw [hmem_R]; simpa using hx
    have get_info : ∀ x ∈ R, x.Prime ∧ (x % 24 = 17 ∨ x % 24 = 23) ∧
        isTableExcluded x = false ∧ isCattaneoBadV2 x = false ∧ isAdmissibleV2 x = true := by
      intro x hx
      have hx5 := Finset.mem_of_mem_erase hx
      have hx3 := Finset.mem_of_mem_erase hx5
      have hpf := (Finset.mem_erase.mp hx3).2
      have hne3 := (Finset.mem_erase.mp hx3).1
      obtain ⟨hp, hm, ht⟩ := qpn_admissible_of_val_eq_2 h_floor h_qpn h3 hpf hne3 (hv_rest x hx)
      exact ⟨hp, hm, ht, isCattaneoBadV2_false_of_val_eq_2 h_qpn hpf (hv_rest x hx),
        isAdmissibleV2_of_qpn h_floor h_qpn h3 hpf hne3 (hv_rest x hx)⟩
    obtain ⟨ha1_p, hm1, ht1, _, hadm1⟩ := get_info a1 (hp_mem a1 (by simp))
    obtain ⟨ha2_p, hm2, ht2, _, hadm2⟩ := get_info a2 (hp_mem a2 (by simp))
    obtain ⟨ha3_p, hm3, ht3, hcat3, hadm3⟩ := get_info a3 (hp_mem a3 (by simp))
    obtain ⟨ha4_p, hm4, ht4, _, _⟩ := get_info a4 (hp_mem a4 (by simp))
    have hq_ne1 : q ≠ a1 := (Finset.mem_erase.mp (hp_mem a1 (by simp))).1.symm
    have hq_ne2 : q ≠ a2 := (Finset.mem_erase.mp (hp_mem a2 (by simp))).1.symm
    have hq_ne3' : q ≠ a3 := (Finset.mem_erase.mp (hp_mem a3 (by simp))).1.symm
    have hq_ne4 : q ≠ a4 := (Finset.mem_erase.mp (hp_mem a4 (by simp))).1.symm
    have hset : N.primeFactors = {3, 5, q, a1, a2, a3, a4} := by
      ext x
      have hxR := hmem_R x
      simp only [R, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hxR ⊢
      constructor
      · intro hx
        by_cases h1 : x = 3; · exact Or.inl h1
        by_cases h2 : x = 5; · exact Or.inr (Or.inl h2)
        by_cases h3' : x = q; · exact Or.inr (Or.inr (Or.inl h3'))
        exact Or.inr (Or.inr (Or.inr (hxR.mp ⟨h3', h2, h1, hx⟩)))
      · rintro (rfl | rfl | rfl | hr)
        · exact h3_mem
        · exact h5_mem
        · exact hq_pf
        · exact (hxR.mpr hr).2.2.2
    have hN_eq : N = N0_C * q ^ 6 * (a1 * a1) * (a2 * a2) * (a3 * a3) * (a4 * a4) := by
      have hN_prod : N = ∏ p ∈ N.primeFactors, p ^ N.factorization p :=
        (Nat.prod_factorization_pow_eq_self h_qpn.1.ne').symm
      rw [hN_prod, hset,
          Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
          Finset.prod_insert (by simp [hq_ne1, hq_ne2, hq_ne3', hq_ne4]),
          Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
          Finset.prod_insert (by simp; omega), Finset.prod_singleton,
          hv3, hv5, hvq,
          hv_rest a1 (hp_mem a1 (by simp)), hv_rest a2 (hp_mem a2 (by simp)),
          hv_rest a3 (hp_mem a3 (by simp)), hv_rest a4 (hp_mem a4 (by simp))]
      change 3 ^ 4 * (5 ^ 6 * (q ^ 6 * (a1 ^ 2 * (a2 ^ 2 * (a3 ^ 2 * a4 ^ 2))))) = _
      unfold N0_C; ring
    have hsig_eq : sigma N = S0_C * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) *
        (a1 * a1 + a1 + 1) * (a2 * a2 + a2 + 1) * (a3 * a3 + a3 + 1) * (a4 * a4 + a4 + 1) := by
      have hsig_prod : sigma N = ∏ p ∈ N.primeFactors, sigma (p ^ N.factorization p) := by
        unfold sigma
        rw [Nat.sum_divisors h_qpn.1.ne']
        refine Finset.prod_congr rfl fun p hp => ?_
        rw [Nat.divisors_prime_pow (Nat.prime_of_mem_primeFactors hp), Finset.sum_map]; rfl
      rw [hsig_prod, hset,
          Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
          Finset.prod_insert (by simp [hq_ne1, hq_ne2, hq_ne3', hq_ne4]),
          Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
          Finset.prod_insert (by simp; omega), Finset.prod_singleton,
          hv3, hv5, hvq,
          hv_rest a1 (hp_mem a1 (by simp)), hv_rest a2 (hp_mem a2 (by simp)),
          hv_rest a3 (hp_mem a3 (by simp)), hv_rest a4 (hp_mem a4 (by simp)),
          sigma_3_pow_4, sigma_5_pow_6, sigma_prime_pow6 hq_p,
          sigma_prime_sq ha1_p, sigma_prime_sq ha2_p, sigma_prime_sq ha3_p, sigma_prime_sq ha4_p]
      unfold S0_C; ring
    have heq_main : S0_C * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) *
        (a1 * a1 + a1 + 1) * (a2 * a2 + a2 + 1) * (a3 * a3 + a3 + 1) * (a4 * a4 + a4 + 1) =
        2 * (N0_C * q ^ 6 * (a1 * a1) * (a2 * a2) * (a3 * a3) * (a4 * a4)) + 1 := by
      rw [← hsig_eq, ← hN_eq]; exact h_qpn.2
    have h16_main : (S0_C * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) *
        (a1 * a1 + a1 + 1) * (a2 * a2 + a2 + 1) * (a3 * a3 + a3 + 1) * (a4 * a4 + a4 + 1)) % 16 =
        3 := by
      have h := Div15Mixed.two_mul_odd_sq_add_one_mod_16 h_qpn
      rw [← h_qpn.2, hsig_eq] at h; exact h
    have hq8 : q % 8 = 5 ∨ q % 8 = 7 := by
      set M := S0_C * (a1 * a1 + a1 + 1) * (a2 * a2 + a2 + 1) *
        (a3 * a3 + a3 + 1) * (a4 * a4 + a4 + 1)
      have hM_step : ∀ {X p : ℕ}, (X % 16 = 1 ∨ X % 16 = 3 ∨ X % 16 = 9 ∨ X % 16 = 11) →
          (p % 24 = 17 ∨ p % 24 = 23) →
          (X * (p * p + p + 1)) % 16 = 1 ∨ (X * (p * p + p + 1)) % 16 = 3 ∨
          (X * (p * p + p + 1)) % 16 = 9 ∨ (X * (p * p + p + 1)) % 16 = 11 := by
        intro X p hX hp
        rcases odd_sq_mod16_of_mod24 hp with h | h | h | h
        · exact mul_mod16_valid hX (Or.inr (Or.inl h))
        · exact mul_mod16_valid hX (Or.inr (Or.inr (Or.inr h)))
        · exact mul_mod16_valid hX (Or.inl h)
        · exact mul_mod16_valid hX (Or.inr (Or.inr (Or.inl h)))
      have hM16 : M % 16 = 1 ∨ M % 16 = 3 ∨ M % 16 = 9 ∨ M % 16 = 11 :=
        hM_step (hM_step (hM_step (hM_step (Or.inr (Or.inl (by decide))) hm1) hm2) hm3) hm4
      have hre : M * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) =
          S0_C * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) *
          (a1 * a1 + a1 + 1) * (a2 * a2 + a2 + 1) * (a3 * a3 + a3 + 1) * (a4 * a4 + a4 + 1) := by
        dsimp [M]; ring
      exact q_mod8_of_sigma_mod16 hq_odd hM16 (by rwa [hre])
    have hadm_q : isAdmissibleV6 q = true := isAdmissibleV6_of_qpn h_floor h_qpn hq_pf hq_gt5 hq8 hvq
    have hcat_q : isCattaneoBadV6 q = false := isCattaneoBadV6_false_of_val_eq_6 h_qpn hq_pf hvq
    by_cases ha1_17 : a1 = 17
    · subst ha1_17
      have heq3 : S3 * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) *
          (a2 * a2 + a2 + 1) * (a3 * a3 + a3 + 1) * (a4 * a4 + a4 + 1) =
          2 * (N3 * q ^ 6 * (a2 * a2) * (a3 * a3) * (a4 * a4)) + 1 := by
        have hN3 : N3 = N0_C * (17 * 17) := by decide
        have hS3 : S3 = S0_C * (17 * 17 + 17 + 1) := by decide
        rw [hN3, hS3]; linarith
      have h16_3 : (S3 * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) *
          (a2 * a2 + a2 + 1) * (a3 * a3 + a3 + 1) * (a4 * a4 + a4 + 1)) % 16 = 3 := by
        have hS3 : S3 = S0_C * (17 * 17 + 17 + 1) := by decide
        have : S3 * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) *
            (a2 * a2 + a2 + 1) * (a3 * a3 + a3 + 1) * (a4 * a4 + a4 + 1) =
            S0_C * (q ^ 6 + q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1) *
            (17 * 17 + 17 + 1) * (a2 * a2 + a2 + 1) * (a3 * a3 + a3 + 1) * (a4 * a4 + a4 + 1) := by
          rw [hS3]; ring
        rw [this]; exact h16_main
      exact refute_configC_with17 hq_p hq_gt5 hq8 hadm_q hcat_q hq_ne2 hq_ne3' hq_ne4
        h12 h23 h34 hm2 hadm2 ha3_p hm3 hcat3 hadm3 hm4 h16_3 heq3 hpos0_cov
        (checkPos0List_append pos0SpecsC0 pos0SpecsC1 hpos0_0 hpos0_1)
        hp2_cov hpos1_list (checkPos2List_append p2SpecsC_head p2SpecsC_tail hpos2_hd hpos2_tl)
        hpos3_list
    · exact refute_configC_no17 hq8 hq_gt5 hadm_q hq_ne1 ha1_17 h12 h23 h34
        ha1_p hm1 ht1 hadm1 ha2_p hm2 ht2 hadm2 ha3_p hm3 ht3 hcat3 ha4_p hm4 ht4
        h16_main heq_main hno17_cov hno17_list
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hL_len

/-- Soundness of `Div15ConfigCCheck.omegaCeiling` backed by `qpn_prefix_upper_bound_le`. -/
@[ualbf_core_theorem]
theorem checkDiv15ConfigC_omegaCeiling_sound
    {N rem : ℕ} {es : List UALBF.QPN.ReflectiveCertCore.Entry}
    (h_qpn : IsQuasiperfect N)
    (hv : UALBF.QPN.ReflectiveCertSoundness.ValidEntries N es)
    (hrem : (N.primeFactors \ (es.map (·.p)).toFinset).card ≤ rem)
    (hcheck : checkDiv15ConfigC (.omegaCeiling es rem) = true) :
    False :=
  UALBF.QPN.ReflectiveCertSoundness.checkOmegaCeilingEntries_sound h_qpn hv hrem hcheck

/-- Soundness of `Div15ConfigCCheck.cofactorPowDvd` backed by `qpn_cofactor_pow_dvd`. -/
@[ualbf_core_theorem]
theorem checkDiv15ConfigC_cofactorPowDvd_sound
    {N rem idx : ℕ} {es : List UALBF.QPN.ReflectiveCertCore.Entry}
    (h_qpn : IsQuasiperfect N)
    (hv : UALBF.QPN.ReflectiveCertSoundness.ValidEntries N es)
    (hrem : (N.primeFactors \ (es.map (·.p)).toFinset).card ≤ rem)
    (hcheck : checkDiv15ConfigC (.cofactorPowDvd es rem idx) = true) :
    False :=
  UALBF.QPN.ReflectiveCertSoundness.checkCofactorPowDvdEntries_sound h_qpn hv hrem hcheck

end UALBF.QPN.Div15ConfigC
