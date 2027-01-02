import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import NumberTheory.Attributes
import Quasiperfect.BasicProperties
import Quasiperfect.Kernel.ReflectiveCertSoundness.OmegaCofactor
import Quasiperfect.Kernel.Div15ConfigDEVerifier.Helpers
/-!
# Soundness Verifier for `15 ∣ N` Configs D & E (`(4, 16, 2^5)` and `(12, 6, 2^5)`)

Proves parameterized soundness theorems:
- `qpn_div15_config_d_refuted_of_cert`: refutes `N = 3^4 * 5^16 * p_1^2 * ... * p_5^2`.
- `qpn_div15_config_e_refuted_of_cert`: refutes `N = 3^12 * 5^6 * p_1^2 * ... * p_5^2`.

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.Div15ConfigDE

open Finset Nat
open UALBF
open NumberTheory.Arithmetic
open NumberTheory.ReflectivePrimitives
open UALBF.QPN.Div15Omega20
open UALBF.QPN.Div15ConfigB
open UALBF.QPN.Div15Mixed

lemma refute_div15_all_v2_of_cert
    (h_floor : UALBF.QPN.ValuationOrder.checkFloorTable UALBF.QPN.ValuationOrder.improvedPrimeFloorTable = true)
    {N N0 S0 e3 e5 hi2 : ℕ} {specs : List (ℕ × ℕ)}
    (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N) (h5 : 5 ∣ N)
    (hcard : N.primeFactors.card = 7)
    (hv3 : N.factorization 3 = e3) (hv5 : N.factorization 5 = e5)
    (hv_rest : ∀ p ∈ (N.primeFactors.erase 3).erase 5, N.factorization p = 2)
    (hN0 : N0 = 3 ^ e3 * 5 ^ e5)
    (hS0 : S0 = sigma (3 ^ e3) * sigma (5 ^ e5))
    (hN0_pos : 1 ≤ N0) (hS0_ge : 2 ≤ S0)
    (hS0_16 : S0 % 16 = 1 ∨ S0 % 16 = 3 ∨ S0 % 16 = 9 ∨ S0 % 16 = 11)
    (hno17 : S0 * (41 * 71 * 89 * 167 * 239) ≤ 2 * N0 * (40 * 70 * 88 * 166 * 238))
    (hcov : checkP2Cover (N0 * 289) (S0 * 307) hi2 specs = true)
    (hlist : checkP2List (N0 * 289) (S0 * 307) specs = true) : False := by
  have h3_mem : 3 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, h_qpn.1.ne'⟩
  have h5_mem : 5 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h5, h_qpn.1.ne'⟩
  have h5_e3 : 5 ∈ N.primeFactors.erase 3 := Finset.mem_erase.mpr ⟨by decide, h5_mem⟩
  set R := (N.primeFactors.erase 3).erase 5
  have hR_card : R.card = 5 := by
    rw [Finset.card_erase_of_mem h5_e3, Finset.card_erase_of_mem h3_mem]; omega
  set L := R.sort (· ≤ ·)
  have hL_len : L.length = 5 := by rw [Finset.length_sort, hR_card]
  have hL_sorted : L.Pairwise (· ≤ ·) := R.pairwise_sort (· ≤ ·)
  have hL_nodup : L.Nodup := R.sort_nodup (· ≤ ·)
  match hL_eq : L with
  | [p1, p2, p3, p4, p5] =>
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hL_sorted
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hL_nodup
    obtain ⟨⟨h12_le, _, _, _⟩, ⟨h23_le, _, _⟩, ⟨h34_le, _⟩, h45_le, _⟩ := hL_sorted
    obtain ⟨⟨h12_ne, _, _, _⟩, ⟨h23_ne, _, _⟩, ⟨h34_ne, _⟩, h45_ne, _⟩ := hL_nodup
    have h12 : p1 < p2 := lt_of_le_of_ne h12_le h12_ne
    have h23 : p2 < p3 := lt_of_le_of_ne h23_le h23_ne
    have h34 : p3 < p4 := lt_of_le_of_ne h34_le h34_ne
    have h45 : p4 < p5 := lt_of_le_of_ne h45_le h45_ne
    have hmem_R : ∀ x, x ∈ R ↔ x = p1 ∨ x = p2 ∨ x = p3 ∨ x = p4 ∨ x = p5 := by
      intro x; rw [← Finset.mem_sort (r := (· ≤ ·))]; change x ∈ L ↔ _; rw [hL_eq]; simp
    have hp_mem : ∀ x ∈ ({p1, p2, p3, p4, p5} : Finset ℕ), x ∈ R := by
      intro x hx; rw [hmem_R]; simpa using hx
    have get_info : ∀ x ∈ R, x.Prime ∧ (x % 24 = 17 ∨ x % 24 = 23) ∧
        isTableExcluded x = false ∧ isCattaneoBadV2 x = false ∧ isAdmissibleV2 x = true := by
      intro x hx
      have hx3 := Finset.mem_of_mem_erase hx
      have hpf := (Finset.mem_erase.mp hx3).2
      have hne3 := (Finset.mem_erase.mp hx3).1
      obtain ⟨hp, hm, ht⟩ := qpn_admissible_of_val_eq_2 h_floor h_qpn h3 hpf hne3 (hv_rest x hx)
      exact ⟨hp, hm, ht, isCattaneoBadV2_false_of_val_eq_2 h_qpn hpf (hv_rest x hx),
        isAdmissibleV2_of_qpn h_floor h_qpn h3 hpf hne3 (hv_rest x hx)⟩
    obtain ⟨hp1_p, hm1, ht1, _, _⟩ := get_info p1 (hp_mem p1 (by simp))
    obtain ⟨hp2_p, hm2, ht2, _, hadm2⟩ := get_info p2 (hp_mem p2 (by simp))
    obtain ⟨hp3_p, hm3, ht3, _, hadm3⟩ := get_info p3 (hp_mem p3 (by simp))
    obtain ⟨hp4_p, hm4, ht4, hcat4, _⟩ := get_info p4 (hp_mem p4 (by simp))
    obtain ⟨hp5_p, hm5, ht5, _, _⟩ := get_info p5 (hp_mem p5 (by simp))
    have hset : N.primeFactors = {3, 5, p1, p2, p3, p4, p5} := by
      ext x
      have hxR := hmem_R x
      simp only [R, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hxR ⊢
      constructor
      · intro hx
        by_cases h1 : x = 3; · exact Or.inl h1
        by_cases h2 : x = 5; · exact Or.inr (Or.inl h2)
        exact Or.inr (Or.inr (hxR.mp ⟨h2, h1, hx⟩))
      · rintro (rfl | rfl | hr)
        · exact h3_mem
        · exact h5_mem
        · exact (hxR.mpr hr).2.2
    have hN_eq : N = N0 * (p1 * p1) * (p2 * p2) * (p3 * p3) * (p4 * p4) * (p5 * p5) := by
      have hN_prod : N = ∏ p ∈ N.primeFactors, p ^ N.factorization p :=
        (Nat.prod_factorization_pow_eq_self h_qpn.1.ne').symm
      rw [hN_prod, hset,
          Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
          Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
          Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
          Finset.prod_singleton, hv3, hv5,
          hv_rest p1 (hp_mem p1 (by simp)), hv_rest p2 (hp_mem p2 (by simp)),
          hv_rest p3 (hp_mem p3 (by simp)), hv_rest p4 (hp_mem p4 (by simp)),
          hv_rest p5 (hp_mem p5 (by simp)), hN0]
      ring
    have hsig_eq : sigma N = S0 * (p1 * p1 + p1 + 1) * (p2 * p2 + p2 + 1) *
        (p3 * p3 + p3 + 1) * (p4 * p4 + p4 + 1) * (p5 * p5 + p5 + 1) := by
      have hsig_prod : sigma N = ∏ p ∈ N.primeFactors, sigma (p ^ N.factorization p) := by
        unfold sigma
        rw [Nat.sum_divisors h_qpn.1.ne']
        refine Finset.prod_congr rfl fun p hp => ?_
        rw [Nat.divisors_prime_pow (Nat.prime_of_mem_primeFactors hp), Finset.sum_map]; rfl
      rw [hsig_prod, hset,
          Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
          Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
          Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
          Finset.prod_singleton, hv3, hv5,
          hv_rest p1 (hp_mem p1 (by simp)), hv_rest p2 (hp_mem p2 (by simp)),
          hv_rest p3 (hp_mem p3 (by simp)), hv_rest p4 (hp_mem p4 (by simp)),
          hv_rest p5 (hp_mem p5 (by simp)), hS0,
          sigma_prime_sq hp1_p, sigma_prime_sq hp2_p, sigma_prime_sq hp3_p,
          sigma_prime_sq hp4_p, sigma_prime_sq hp5_p]
      ring
    have heq_main : S0 * (p1 * p1 + p1 + 1) * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) *
        (p4 * p4 + p4 + 1) * (p5 * p5 + p5 + 1) =
        2 * (N0 * (p1 * p1) * (p2 * p2) * (p3 * p3) * (p4 * p4) * (p5 * p5)) + 1 := by
      rw [← hsig_eq, ← hN_eq]; exact h_qpn.2
    by_cases hp1_17 : p1 = 17
    · subst hp1_17
      set N3 := N0 * 289
      set S3 := S0 * 307
      have hN3_pos : 1 ≤ N3 := Nat.mul_pos hN0_pos (by decide)
      have hS3_ge : 2 ≤ S3 := le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (by decide))
      have hS3_16 : S3 % 16 = 1 ∨ S3 % 16 = 3 ∨ S3 % 16 = 9 ∨ S3 % 16 = 11 :=
        mul_mod16_valid hS0_16 (Or.inr (Or.inl (by decide)))
      have heq3 : S3 * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) * (p4 * p4 + p4 + 1) *
          (p5 * p5 + p5 + 1) =
          2 * (N3 * (p2 * p2) * (p3 * p3) * (p4 * p4) * (p5 * p5)) + 1 := by
        simpa [N3, S3] using heq_main
      have h16 : (S3 * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) * (p4 * p4 + p4 + 1) *
          (p5 * p5 + p5 + 1)) % 16 = 3 := by
        have h := Div15Mixed.two_mul_odd_sq_add_one_mod_16 h_qpn
        rw [← h_qpn.2, hsig_eq] at h; simpa [S3] using h
      unfold checkP2Cover at hcov
      simp only [Bool.and_eq_true, nat_add_eq, nat_sub_eq] at hcov
      obtain ⟨hub4, hcov_tree⟩ := hcov
      unfold checkUB4 at hub4
      simp only [nat_add_eq, nat_mul_eq, Nat.ble_eq] at hub4
      have hp2_le : p2 ≤ hi2 := by
        clear hcov_tree hlist
        by_contra hgt; push Not at hgt
        have h2 := sigma2_mul_lt_succ_mul_sq (show hi2 + 1 ≤ p2 by omega)
        have h3' := sigma2_mul_lt_succ_mul_sq (show hi2 + 1 ≤ p3 by omega)
        have h4 := sigma2_mul_lt_succ_mul_sq (show hi2 + 1 ≤ p4 by omega)
        have h5' := sigma2_mul_lt_succ_mul_sq (show hi2 + 1 ≤ p5 by omega)
        have hmall := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' h2 h3') (Nat.mul_lt_mul'' h4 h5')
        have h1 : S3 * ((((p2 * p2 + p2 + 1) * hi2) * ((p3 * p3 + p3 + 1) * hi2)) *
            (((p4 * p4 + p4 + 1) * hi2) * ((p5 * p5 + p5 + 1) * hi2))) <
            S3 * ((((hi2 + 1) * (p2 * p2)) * ((hi2 + 1) * (p3 * p3))) *
            (((hi2 + 1) * (p4 * p4)) * ((hi2 + 1) * (p5 * p5)))) :=
          Nat.mul_lt_mul_of_pos_left hmall (by omega)
        have h2' : S3 * ((((hi2 + 1) * (p2 * p2)) * ((hi2 + 1) * (p3 * p3))) *
            (((hi2 + 1) * (p4 * p4)) * ((hi2 + 1) * (p5 * p5)))) ≤
            2 * N3 * (hi2 * hi2 * (hi2 * hi2)) *
            ((p2 * p2) * (p3 * p3) * (p4 * p4) * (p5 * p5)) := by
          have := Nat.mul_le_mul_right ((p2 * p2) * (p3 * p3) * (p4 * p4) * (p5 * p5)) hub4
          linarith
        have h3'' : S3 * ((((p2 * p2 + p2 + 1) * hi2) * ((p3 * p3 + p3 + 1) * hi2)) *
            (((p4 * p4 + p4 + 1) * hi2) * ((p5 * p5 + p5 + 1) * hi2))) =
            2 * N3 * (hi2 * hi2 * (hi2 * hi2)) *
            ((p2 * p2) * (p3 * p3) * (p4 * p4) * (p5 * p5)) + hi2 * hi2 * (hi2 * hi2) := by
          have : S3 * ((((p2 * p2 + p2 + 1) * hi2) * ((p3 * p3 + p3 + 1) * hi2)) *
              (((p4 * p4 + p4 + 1) * hi2) * ((p5 * p5 + p5 + 1) * hi2))) =
              (S3 * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) * (p4 * p4 + p4 + 1) *
              (p5 * p5 + p5 + 1)) * (hi2 * hi2 * (hi2 * hi2)) := by ring
          rw [this, heq3]; ring
        omega
      have hcov_p2 := checkRangeTree_sound _ hi2 (Nat.log2 (hi2 - 18 + 1) + 1) 18 hcov_tree p2
        (by omega) (by have := lt_two_pow_log2_succ (hi2 - 18 + 1); omega) hp2_le
      simp only [hadm2, nat_mul_eq,
        NumberTheory.ReflectivePrimitives.cond_eq_ite, Nat.ble_eq] at hcov_p2
      set N4 := N3 * (p2 * p2)
      set S4 := S3 * (p2 * p2 + p2 + 1)
      have hN4_pos : 1 ≤ N4 := Nat.mul_pos hN3_pos (Nat.mul_pos (by omega) (by omega))
      have hS4_ge : 2 ≤ S4 := le_trans hS3_ge (Nat.le_mul_of_pos_right S3 (Nat.succ_pos _))
      have hS4_lt : S4 < 2 * N4 := by
        clear hcov_tree hlist hcov_p2
        by_contra hge; push Not at hge
        have hdiff : (p3 * p3) * (p4 * p4) * (p5 * p5) + 2 ≤
            (p3 * p3 + p3 + 1) * (p4 * p4 + p4 + 1) * (p5 * p5 + p5 + 1) := by
          have h1 : (p3 * p3 + 1) * (p4 * p4 + 1) * (p5 * p5 + 1) ≤
              (p3 * p3 + p3 + 1) * (p4 * p4 + p4 + 1) * (p5 * p5 + p5 + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
          have h2 : (p3 * p3 + 1) * (p4 * p4 + 1) * (p5 * p5 + 1) =
              (p3 * p3) * (p4 * p4) * (p5 * p5) + (p3 * p3) * (p4 * p4) +
              (p3 * p3) * (p5 * p5) + (p4 * p4) * (p5 * p5) +
              p3 * p3 + p4 * p4 + p5 * p5 + 1 := by ring
          have h3pos : 1 ≤ p3 * p3 := Nat.mul_pos (by omega) (by omega)
          omega
        have ha : 2 * N4 * ((p3 * p3) * (p4 * p4) * (p5 * p5)) ≤
            S4 * ((p3 * p3) * (p4 * p4) * (p5 * p5)) := Nat.mul_le_mul_right _ hge
        have hb : S4 * ((p3 * p3) * (p4 * p4) * (p5 * p5)) + S4 * 2 ≤
            S4 * ((p3 * p3 + p3 + 1) * (p4 * p4 + p4 + 1) * (p5 * p5 + p5 + 1)) := by
          rw [← Nat.mul_add]; exact Nat.mul_le_mul_left S4 hdiff
        have hre : S4 * ((p3 * p3 + p3 + 1) * (p4 * p4 + p4 + 1) * (p5 * p5 + p5 + 1)) =
            2 * N4 * ((p3 * p3) * (p4 * p4) * (p5 * p5)) + 1 := by
          calc S4 * ((p3 * p3 + p3 + 1) * (p4 * p4 + p4 + 1) * (p5 * p5 + p5 + 1))
              = S4 * (p3 * p3 + p3 + 1) * (p4 * p4 + p4 + 1) * (p5 * p5 + p5 + 1) := by ring
            _ = 2 * (N4 * (p3 * p3) * (p4 * p4) * (p5 * p5)) + 1 := heq3
            _ = 2 * N4 * ((p3 * p3) * (p4 * p4) * (p5 * p5)) + 1 := by ring
        omega
      have hnot4 : ¬ (2 * N4 ≤ S4) := by omega
      simp only [hnot4, ↓reduceIte, List.any_eq_true, nat_beq_eq_beq,
        beq_iff_eq] at hcov_p2
      obtain ⟨⟨q2, hi3⟩, hmem_sp, hq2_eq⟩ := hcov_p2
      subst hq2_eq
      have hchk_one : checkP2One N3 S3 q2 hi3 = true := by
        clear hcov_tree
        induction specs with
        | nil => simp at hmem_sp
        | cons hd tl ih =>
          unfold checkP2List at hlist
          simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite] at hlist
          split at hlist
          · rename_i hhd
            rcases List.mem_cons.mp hmem_sp with rfl | htl
            · exact hhd
            · exact ih hlist htl
          · simp at hlist
      unfold checkP2One at hchk_one
      simp only [nat_mul_eq, nat_add_eq, nat_sub_eq,
        NumberTheory.ReflectivePrimitives.cond_eq_ite, Nat.ble_eq] at hchk_one
      have hnot4' : ¬ (2 * (N3 * (q2 * q2)) ≤ S3 * (q2 * q2 + q2 + 1)) := by omega
      simp only [hnot4', ↓reduceIte, Bool.and_eq_true] at hchk_one
      obtain ⟨hub3, hp3_tree⟩ := hchk_one
      unfold checkUB3 at hub3
      simp only [nat_add_eq, nat_mul_eq, Nat.ble_eq] at hub3
      have hp3_le : p3 ≤ hi3 := by
        clear hp3_tree hcov_tree hlist
        by_contra hgt; push Not at hgt
        have h3' := sigma2_mul_lt_succ_mul_sq (show hi3 + 1 ≤ p3 by omega)
        have h4 := sigma2_mul_lt_succ_mul_sq (show hi3 + 1 ≤ p4 by omega)
        have h5' := sigma2_mul_lt_succ_mul_sq (show hi3 + 1 ≤ p5 by omega)
        have hmall := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' h3' h4) h5'
        have h1 : S4 * ((((p3 * p3 + p3 + 1) * hi3) * ((p4 * p4 + p4 + 1) * hi3)) *
            ((p5 * p5 + p5 + 1) * hi3)) <
            S4 * ((((hi3 + 1) * (p3 * p3)) * ((hi3 + 1) * (p4 * p4))) *
            ((hi3 + 1) * (p5 * p5))) :=
          Nat.mul_lt_mul_of_pos_left hmall (by omega)
        have h2' : S4 * ((((hi3 + 1) * (p3 * p3)) * ((hi3 + 1) * (p4 * p4))) *
            ((hi3 + 1) * (p5 * p5))) ≤
            2 * N4 * (hi3 * hi3 * hi3) * ((p3 * p3) * (p4 * p4) * (p5 * p5)) := by
          have := Nat.mul_le_mul_right ((p3 * p3) * (p4 * p4) * (p5 * p5)) hub3
          dsimp only [N4, S4] at *; linarith
        have h3'' : S4 * ((((p3 * p3 + p3 + 1) * hi3) * ((p4 * p4 + p4 + 1) * hi3)) *
            ((p5 * p5 + p5 + 1) * hi3)) =
            2 * N4 * (hi3 * hi3 * hi3) * ((p3 * p3) * (p4 * p4) * (p5 * p5)) +
            hi3 * hi3 * hi3 := by
          have : S4 * ((((p3 * p3 + p3 + 1) * hi3) * ((p4 * p4 + p4 + 1) * hi3)) *
              ((p5 * p5 + p5 + 1) * hi3)) =
              (S4 * (p3 * p3 + p3 + 1) * (p4 * p4 + p4 + 1) * (p5 * p5 + p5 + 1)) *
              (hi3 * hi3 * hi3) := by ring
          rw [this, heq3]; ring
        omega
      have hchk_p3 := checkRangeTree_sound _ hi3 (Nat.log2 (hi3 - (q2 + 1) + 1) + 1) (q2 + 1)
        hp3_tree p3 (by omega) (by have := lt_two_pow_log2_succ (hi3 - (q2 + 1) + 1); omega) hp3_le
      simp only [hadm3] at hchk_p3
      have hS4_16 : S4 % 16 = 1 ∨ S4 % 16 = 3 ∨ S4 % 16 = 9 ∨ S4 % 16 = 11 := by
        rcases odd_sq_mod16_of_mod24 hm2 with h | h | h | h
        · exact mul_mod16_valid hS3_16 (Or.inr (Or.inl h))
        · exact mul_mod16_valid hS3_16 (Or.inr (Or.inr (Or.inr h)))
        · exact mul_mod16_valid hS3_16 (Or.inl h)
        · exact mul_mod16_valid hS3_16 (Or.inr (Or.inr (Or.inl h)))
      exact checkP3Pair_sound hN4_pos hS4_ge hS4_16 hm3 h34 h45 hm4 hp4_p hcat4
        hm5 (by simpa [S4] using h16) (by simpa [N4, S4] using heq3) hchk_p3
    · have hp1_ge : 41 ≤ p1 := by
        by_contra h; push Not at h
        have := small_admissible_no17 (by omega) hp1_17 hm1 ht1 hp1_p; omega
      have hp2_ge : 71 ≤ p2 := by
        by_contra h; push Not at h
        have := small_admissible_no17 (by omega) (by omega) hm2 ht2 hp2_p; omega
      have hp3_ge : 89 ≤ p3 := by
        by_contra h; push Not at h
        have := small_admissible_no17 (by omega) (by omega) hm3 ht3 hp3_p; omega
      have hp4_ge : 167 ≤ p4 := by
        by_contra h; push Not at h
        have := small_admissible_no17 (by omega) (by omega) hm4 ht4 hp4_p; omega
      have hp5_ge : 239 ≤ p5 := by
        by_contra h; push Not at h
        have := small_admissible_no17 (by omega) (by omega) hm5 ht5 hp5_p; omega
      have h1 := sigma2_mul_lt_succ_mul_sq (show 40 + 1 ≤ p1 by omega)
      have h2 := sigma2_mul_lt_succ_mul_sq (show 70 + 1 ≤ p2 by omega)
      have h3' := sigma2_mul_lt_succ_mul_sq (show 88 + 1 ≤ p3 by omega)
      have h4 := sigma2_mul_lt_succ_mul_sq (show 166 + 1 ≤ p4 by omega)
      have h5' := sigma2_mul_lt_succ_mul_sq (show 238 + 1 ≤ p5 by omega)
      have hmall := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' h1 h2)
        (Nat.mul_lt_mul'' h3' h4)) h5'
      have hlhs : S0 * ((((p1 * p1 + p1 + 1) * 40) * ((p2 * p2 + p2 + 1) * 70)) *
          (((p3 * p3 + p3 + 1) * 88) * ((p4 * p4 + p4 + 1) * 166)) *
          ((p5 * p5 + p5 + 1) * 238)) <
          S0 * ((((41 * (p1 * p1)) * (71 * (p2 * p2))) *
          ((89 * (p3 * p3)) * (167 * (p4 * p4)))) * (239 * (p5 * p5))) :=
        Nat.mul_lt_mul_of_pos_left hmall (by omega)
      have hrhs : S0 * ((((41 * (p1 * p1)) * (71 * (p2 * p2))) *
          ((89 * (p3 * p3)) * (167 * (p4 * p4)))) * (239 * (p5 * p5))) ≤
          2 * N0 * (40 * 70 * 88 * 166 * 238) *
          ((p1 * p1) * (p2 * p2) * (p3 * p3) * (p4 * p4) * (p5 * p5)) := by
        have := Nat.mul_le_mul_right
          ((p1 * p1) * (p2 * p2) * (p3 * p3) * (p4 * p4) * (p5 * p5)) hno17
        linarith
      clear hcov hlist
      have hre : S0 * ((((p1 * p1 + p1 + 1) * 40) * ((p2 * p2 + p2 + 1) * 70)) *
          (((p3 * p3 + p3 + 1) * 88) * ((p4 * p4 + p4 + 1) * 166)) *
          ((p5 * p5 + p5 + 1) * 238)) =
          2 * N0 * (40 * 70 * 88 * 166 * 238) *
          ((p1 * p1) * (p2 * p2) * (p3 * p3) * (p4 * p4) * (p5 * p5)) +
          40 * 70 * 88 * 166 * 238 := by
        have : S0 * ((((p1 * p1 + p1 + 1) * 40) * ((p2 * p2 + p2 + 1) * 70)) *
            (((p3 * p3 + p3 + 1) * 88) * ((p4 * p4 + p4 + 1) * 166)) *
            ((p5 * p5 + p5 + 1) * 238)) =
            (S0 * (p1 * p1 + p1 + 1) * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) *
            (p4 * p4 + p4 + 1) * (p5 * p5 + p5 + 1)) * (40 * 70 * 88 * 166 * 238) := by ring
        rw [this, heq_main]; ring
      omega
  | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _] | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
    simp at hL_len

theorem qpn_div15_config_d_refuted_of_cert
    (h_floor : UALBF.QPN.ValuationOrder.checkFloorTable UALBF.QPN.ValuationOrder.improvedPrimeFloorTable = true)
    (hcert : checkDiv15ConfigDE .configD = true) {N : ℕ}
    (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N) (h5 : 5 ∣ N)
    (hcard : N.primeFactors.card = 7)
    (hv3 : N.factorization 3 = 4) (hv5 : N.factorization 5 = 16)
    (hv_rest : ∀ p ∈ (N.primeFactors.erase 3).erase 5, N.factorization p = 2) :
    False := by
  unfold checkDiv15ConfigDE at hcert
  simp only [Bool.and_eq_true] at hcert
  exact refute_div15_all_v2_of_cert h_floor h_qpn h3 h5 hcard hv3 hv5 hv_rest
    (N0 := N0_D) (S0 := S0_D) (hi2 := 485) (specs := specsD)
    (by decide) (by rw [sigma_3_pow_4, sigma_5_pow_16]; decide)
    (by decide) (by decide) (Or.inr (Or.inr (Or.inl (by decide)))) (by decide)
    hcert.1 hcert.2

private lemma checkP2List_append {N3 S3 : ℕ} :
    ∀ (l1 l2 : List (ℕ × ℕ)),
      checkP2List N3 S3 l1 = true → checkP2List N3 S3 l2 = true →
      checkP2List N3 S3 (l1 ++ l2) = true
  | [], _, _, h2 => h2
  | (_, _) :: tl, l2, h1, h2 => by
    unfold checkP2List at h1 ⊢
    simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite] at h1 ⊢
    split at h1
    · rename_i hhd; simp [hhd, checkP2List_append tl l2 h1 h2]
    · simp at h1

theorem qpn_div15_config_e_refuted_of_cert
    (h_floor : UALBF.QPN.ValuationOrder.checkFloorTable UALBF.QPN.ValuationOrder.improvedPrimeFloorTable = true)
    (hcert : checkDiv15ConfigDE .configE = true) {N : ℕ}
    (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N) (h5 : 5 ∣ N)
    (hcard : N.primeFactors.card = 7)
    (hv3 : N.factorization 3 = 12) (hv5 : N.factorization 5 = 6)
    (hv_rest : ∀ p ∈ (N.primeFactors.erase 3).erase 5, N.factorization p = 2) :
    False := by
  unfold checkDiv15ConfigDE at hcert
  simp only [Bool.and_eq_true] at hcert
  have hlist : checkP2List (N0_E * 289) (S0_E * 307) specsE = true :=
    checkP2List_append specsE0 specsE1 hcert.1.2 hcert.2
  exact refute_div15_all_v2_of_cert h_floor h_qpn h3 h5 hcard hv3 hv5 hv_rest
    (N0 := N0_E) (S0 := S0_E) (hi2 := 968) (specs := specsE)
    (by decide) (by rw [sigma_3_pow_12, sigma_5_pow_6]; decide)
    (by decide) (by decide) (Or.inr (Or.inl (by decide))) (by decide)
    hcert.1.1 hlist

/-- Soundness of `Div15ConfigDECheck.omegaCeiling` backed by `qpn_prefix_upper_bound_le`. -/
@[ualbf_core_theorem]
theorem checkDiv15ConfigDE_omegaCeiling_sound
    {N rem : ℕ} {es : List UALBF.QPN.ReflectiveCertCore.Entry}
    (h_qpn : IsQuasiperfect N)
    (hv : UALBF.QPN.ReflectiveCertSoundness.ValidEntries N es)
    (hrem : (N.primeFactors \ (es.map (·.p)).toFinset).card ≤ rem)
    (hcheck : checkDiv15ConfigDE (.omegaCeiling es rem) = true) :
    False :=
  UALBF.QPN.ReflectiveCertSoundness.checkOmegaCeilingEntries_sound h_qpn hv hrem hcheck

/-- Soundness of `Div15ConfigDECheck.cofactorPowDvd` backed by `qpn_cofactor_pow_dvd`. -/
@[ualbf_core_theorem]
theorem checkDiv15ConfigDE_cofactorPowDvd_sound
    {N rem idx : ℕ} {es : List UALBF.QPN.ReflectiveCertCore.Entry}
    (h_qpn : IsQuasiperfect N)
    (hv : UALBF.QPN.ReflectiveCertSoundness.ValidEntries N es)
    (hrem : (N.primeFactors \ (es.map (·.p)).toFinset).card ≤ rem)
    (hcheck : checkDiv15ConfigDE (.cofactorPowDvd es rem idx) = true) :
    False :=
  UALBF.QPN.ReflectiveCertSoundness.checkCofactorPowDvdEntries_sound h_qpn hv hrem hcheck

end UALBF.QPN.Div15ConfigDE
