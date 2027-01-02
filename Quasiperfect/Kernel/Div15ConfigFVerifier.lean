import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import NumberTheory.Attributes
import Quasiperfect.Kernel.ReflectiveCertSoundness.OmegaCofactor
import Quasiperfect.Kernel.Div15ConfigFVerifier.No17
import Quasiperfect.Kernel.Div15ConfigFVerifier.With17
/-!
# Master Soundness Verifier for `15 ∣ N` Config F (`(4, 6, 4, 4, 2^3)`, `τ(N) = 23,625`)

Proves `qpn_div15_config_f_refuted_of_cert`: no quasiperfect number `N` with `15 ∣ N`
and `ω(N) = 7` can have prime factorization `3^4 * 5^6 * q_1^4 * q_2^4 * p_1^2 * p_2^2 * p_3^2`.

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.Div15ConfigF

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
open UALBF.QPN.Div15Mixed
open UALBF.QPN.Div15ConfigDE

private lemma prod_mod8_of_prime_mod8 :
    ∀ n : ℕ, 1 ≤ n → (∀ r : ℕ, r.Prime → r ∣ n → r % 8 = 1 ∨ r % 8 = 3) →
      n % 8 = 1 ∨ n % 8 = 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hfac
    by_cases h1 : n = 1
    · subst h1; exact Or.inl rfl
    · set r := n.minFac
      have hr_p : r.Prime := Nat.minFac_prime h1
      have hr_dvd : r ∣ n := Nat.minFac_dvd n
      have hr8 : r % 8 = 1 ∨ r % 8 = 3 := hfac r hr_p hr_dvd
      have hdiv_pos : 1 ≤ n / r := Nat.div_pos (Nat.le_of_dvd (by omega) hr_dvd) hr_p.pos
      have hdiv_lt : n / r < n := Nat.div_lt_self (by omega) hr_p.one_lt
      have hdiv8 : (n / r) % 8 = 1 ∨ (n / r) % 8 = 3 :=
        ih (n / r) hdiv_lt hdiv_pos fun p hp hd => hfac p hp (dvd_trans hd (Nat.div_dvd_of_dvd hr_dvd))
      have hmul : r * (n / r) = n := Nat.mul_div_cancel' hr_dvd
      rw [← hmul, Nat.mul_mod]
      rcases hr8 with h | h <;> rcases hdiv8 with h' | h' <;> rw [h, h'] <;> decide

private lemma v4_mod_constraints
    (h_floor : UALBF.QPN.ValuationOrder.checkFloorTable UALBF.QPN.ValuationOrder.improvedPrimeFloorTable = true)
    {N q : ℕ} (h_qpn : IsQuasiperfect N) (h5 : 5 ∣ N)
    (hq_pf : q ∈ N.primeFactors) (hq_gt5 : 5 < q) (hvq : N.factorization q = 4) :
    q % 4 = 3 ∧ q % 5 ≠ 1 ∧ isAdmissibleV4 q = true := by
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
  have hq_odd : q % 2 = 1 := by
    rcases hq_p.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  have hsig_dvd : sigma (q ^ 4) ∣ sigma N := by
    have hex : ExactValuation q (2 * 2) N := by
      have hvq' : N.factorization q = 2 * 2 := by omega
      rw [← hvq']; exact qpn_exact_val h_qpn hq_pf
    exact exact_val_sigma_dvd hq_p hex
  have hsig_eq : sigma (q ^ 4) = q ^ 4 + q ^ 3 + q ^ 2 + q + 1 := sigma_prime_pow4 hq_p
  have hsig_odd : sigma (q ^ 4) % 2 = 1 := by
    rw [hsig_eq]
    have : (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) % 2 =
        ((q % 2) ^ 4 + (q % 2) ^ 3 + (q % 2) ^ 2 + (q % 2) + 1) % 2 := by
      simp [Nat.add_mod, Nat.pow_mod]
    rw [this, hq_odd]; decide
  have hsig_8 : sigma (q ^ 4) % 8 = 1 ∨ sigma (q ^ 4) % 8 = 3 := by
    refine prod_mod8_of_prime_mod8 (sigma (q ^ 4)) (by rw [hsig_eq]; omega) ?_
    intro r hr_p hr_dvd
    have hr_ne2 : r ≠ 2 := by
      rintro rfl; obtain ⟨k, hk⟩ := hr_dvd; omega
    have hr_odd : r % 2 = 1 := by
      rcases hr_p.eq_two_or_odd with rfl | h
      · exact absurd rfl hr_ne2
      · exact h
    have hmod := legendre_cattaneo_obstruction h_qpn hr_p (by omega) (dvd_trans hr_dvd hsig_dvd)
    omega
  have hq4 : q % 4 = 3 := by
    rw [hsig_eq] at hsig_8
    have hred : (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) % 8 =
        ((q % 8) ^ 4 + (q % 8) ^ 3 + (q % 8) ^ 2 + (q % 8) + 1) % 8 := by
      simp [Nat.add_mod, Nat.pow_mod]
    rw [hred] at hsig_8
    have h8 : q % 8 = 1 ∨ q % 8 = 3 ∨ q % 8 = 5 ∨ q % 8 = 7 := by omega
    rcases h8 with h | h | h | h
    · rw [h] at hsig_8; simp at hsig_8
    · omega
    · rw [h] at hsig_8; simp at hsig_8
    · omega
  have hq5 : q % 5 ≠ 1 := by
    intro h5_1
    have hd5 : 5 ∣ sigma (q ^ 4) := by
      rw [hsig_eq]; apply Nat.dvd_of_mod_eq_zero
      calc (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) % 5
          = ((q % 5) ^ 4 + (q % 5) ^ 3 + (q % 5) ^ 2 + (q % 5) + 1) % 5 := by
              simp [Nat.add_mod, Nat.pow_mod]
        _ = 0 := by rw [h5_1]; decide
    have h5_sig : 5 ∣ sigma N := dvd_trans hd5 hsig_dvd
    rw [h_qpn.2] at h5_sig
    obtain ⟨a, ha⟩ := h5
    obtain ⟨b, hb⟩ := h5_sig
    omega
  have htab : isTableExcludedV4 q = false := isTableExcludedV4_false_of_val_eq_4 h_floor h_qpn hq_pf hvq
  have hcat : isCattaneoBadV4 q = false := isCattaneoBadV4_false_of_val_eq_4 h_qpn hq_pf hvq
  have hpr : isPrimeBool q = true := isPrimeBool_complete hq_p
  refine ⟨hq4, hq5, ?_⟩
  unfold isAdmissibleV4
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq, nat_mod_eq, Nat.beq_eq,
    htab, hcat, hpr, and_true]
  exact ⟨⟨hq_gt5, hq4⟩, by simp [nat_beq_eq_beq, hq5]⟩

private lemma q1_mod3_eq_q2_mod3 {q1 q2 a1 a2 a3 : ℕ}
    (hq1_3 : q1 % 3 ≠ 0) (hq2_3 : q2 % 3 ≠ 0)
    (hm1 : a1 % 24 = 17 ∨ a1 % 24 = 23) (hm2 : a2 % 24 = 17 ∨ a2 % 24 = 23)
    (hm3 : a3 % 24 = 17 ∨ a3 % 24 = 23)
    (heq : S0_C * (q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1) * (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) *
      (a1 * a1 + a1 + 1) * (a2 * a2 + a2 + 1) * (a3 * a3 + a3 + 1) =
      2 * (N0_C * q1 ^ 4 * q2 ^ 4 * (a1 * a1) * (a2 * a2) * (a3 * a3)) + 1) :
    q2 % 3 = q1 % 3 := by
  have h3_rhs : (2 * (N0_C * q1 ^ 4 * q2 ^ 4 * (a1 * a1) * (a2 * a2) * (a3 * a3)) + 1) % 3 = 1 := by
    have hN0 : N0_C % 3 = 0 := by decide
    simp [Nat.add_mod, Nat.mul_mod, hN0]
  have h3_lhs : (S0_C * (q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1) * (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) *
      (a1 * a1 + a1 + 1) * (a2 * a2 + a2 + 1) * (a3 * a3 + a3 + 1)) % 3 = 1 := by
    rw [heq]; exact h3_rhs
  have hp_mod3 : ∀ p : ℕ, (p % 24 = 17 ∨ p % 24 = 23) → (p * p + p + 1) % 3 = 1 := by
    intro p hp
    have h3 : p % 3 = 2 := by omega
    calc (p * p + p + 1) % 3 = ((p % 3) * (p % 3) + (p % 3) + 1) % 3 := by
          simp [Nat.add_mod, Nat.mul_mod]
      _ = 1 := by rw [h3]
  have hS0_3 : S0_C % 3 = 1 := by decide
  have hq_mod3 : ∀ q : ℕ, (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) % 3 =
      ((q % 3) ^ 4 + (q % 3) ^ 3 + (q % 3) ^ 2 + (q % 3) + 1) % 3 := by
    intro q; simp [Nat.add_mod, Nat.pow_mod]
  have hred : (S0_C * (q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1) * (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) *
      (a1 * a1 + a1 + 1) * (a2 * a2 + a2 + 1) * (a3 * a3 + a3 + 1)) % 3 =
      (((q1 % 3) ^ 4 + (q1 % 3) ^ 3 + (q1 % 3) ^ 2 + (q1 % 3) + 1) % 3 *
       (((q2 % 3) ^ 4 + (q2 % 3) ^ 3 + (q2 % 3) ^ 2 + (q2 % 3) + 1) % 3)) % 3 := by
    simp [Nat.mul_mod, hS0_3, hp_mod3 a1 hm1, hp_mod3 a2 hm2, hp_mod3 a3 hm3, hq_mod3]
  rw [hred] at h3_lhs
  have h1 : q1 % 3 = 1 ∨ q1 % 3 = 2 := by omega
  have h2 : q2 % 3 = 1 ∨ q2 % 3 = 2 := by omega
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · omega
  · rw [h1, h2] at h3_lhs; simp at h3_lhs
  · rw [h1, h2] at h3_lhs; simp at h3_lhs
  · omega

private theorem qpn_div15_config_f_refuted_ordered
    (h_floor : UALBF.QPN.ValuationOrder.checkFloorTable UALBF.QPN.ValuationOrder.improvedPrimeFloorTable = true)
    (hcert : checkDiv15ConfigF .full = true) {N q1 q2 : ℕ}
    (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N) (h5 : 5 ∣ N)
    (hcard : N.primeFactors.card = 7)
    (hv3 : N.factorization 3 = 4) (hv5 : N.factorization 5 = 6)
    (hq1 : q1 ∈ (N.primeFactors.erase 3).erase 5)
    (hq2 : q2 ∈ (N.primeFactors.erase 3).erase 5)
    (h12 : q1 < q2)
    (hvq1 : N.factorization q1 = 4) (hvq2 : N.factorization q2 = 4)
    (hv_rest : ∀ p ∈ (((N.primeFactors.erase 3).erase 5).erase q1).erase q2,
      N.factorization p = 2) :
    False := by
  unfold checkDiv15ConfigF at hcert
  simp only [Bool.and_eq_true] at hcert
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hno17_cov, hno17_q23⟩, hno17_q43⟩, hno17_ge67⟩,
    hq1_cov⟩, hp2_cov⟩, ho0_127⟩, ho0_rest⟩, h127_ub3⟩,
    ho1_127_0⟩, ho1_127_1⟩, ho1_127_2⟩, ho1_127_3⟩, ho1_rest⟩,
    ho2_127_0⟩, ho2_127_1⟩, ho2_127_2⟩, ho2_127_3⟩, ho2_rest⟩,
    ho3⟩, ho4⟩, ho5⟩ := hcert
  have h3_mem : 3 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, h_qpn.1.ne'⟩
  have h5_mem : 5 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h5, h_qpn.1.ne'⟩
  have h5_e3 : 5 ∈ N.primeFactors.erase 3 := Finset.mem_erase.mpr ⟨by decide, h5_mem⟩
  have hq1_ne5 : q1 ≠ 5 := (Finset.mem_erase.mp hq1).1
  have hq1_ne3 : q1 ≠ 3 := (Finset.mem_erase.mp (Finset.mem_erase.mp hq1).2).1
  have hq1_pf : q1 ∈ N.primeFactors := (Finset.mem_erase.mp (Finset.mem_erase.mp hq1).2).2
  have hq1_p : q1.Prime := Nat.prime_of_mem_primeFactors hq1_pf
  have hq2_ne5 : q2 ≠ 5 := (Finset.mem_erase.mp hq2).1
  have hq2_ne3 : q2 ≠ 3 := (Finset.mem_erase.mp (Finset.mem_erase.mp hq2).2).1
  have hq2_pf : q2 ∈ N.primeFactors := (Finset.mem_erase.mp (Finset.mem_erase.mp hq2).2).2
  have hq2_p : q2.Prime := Nat.prime_of_mem_primeFactors hq2_pf
  have hodd_q : ∀ q ∈ N.primeFactors, q ≠ 2 := by
    intro q hq h2; subst h2
    have := (UALBF.QPN.BasicProperties.qpn_is_odd_square h_qpn).1
    obtain ⟨k, hk⟩ := (Nat.mem_primeFactors.mp hq).2.1
    obtain ⟨m, hm⟩ := this; omega
  have hq1_gt5 : 5 < q1 := by
    have := hq1_p.two_le; have := hodd_q q1 hq1_pf
    rcases hq1_p.eq_two_or_odd with h | h <;> omega
  have hq2_gt5 : 5 < q2 := by omega
  obtain ⟨hq1_4, hq1_5, hadm_q1⟩ := v4_mod_constraints h_floor h_qpn h5 hq1_pf hq1_gt5 hvq1
  obtain ⟨hq2_4, hq2_5, hadm_q2⟩ := v4_mod_constraints h_floor h_qpn h5 hq2_pf hq2_gt5 hvq2
  have hq1_3 : q1 % 3 ≠ 0 := by
    intro h0; have : 3 ∣ q1 := Nat.dvd_of_mod_eq_zero h0
    rcases hq1_p.eq_one_or_self_of_dvd 3 this with h | h <;> omega
  have hq2_3 : q2 % 3 ≠ 0 := by
    intro h0; have : 3 ∣ q2 := Nat.dvd_of_mod_eq_zero h0
    rcases hq2_p.eq_one_or_self_of_dvd 3 this with h | h <;> omega
  set R := (((N.primeFactors.erase 3).erase 5).erase q1).erase q2
  have hq2_e : q2 ∈ ((N.primeFactors.erase 3).erase 5).erase q1 :=
    Finset.mem_erase.mpr ⟨by omega, hq2⟩
  have hR_card : R.card = 3 := by
    rw [Finset.card_erase_of_mem hq2_e, Finset.card_erase_of_mem hq1,
        Finset.card_erase_of_mem h5_e3, Finset.card_erase_of_mem h3_mem]; omega
  set L := R.sort (· ≤ ·)
  have hL_len : L.length = 3 := by rw [Finset.length_sort, hR_card]
  have hL_sorted : L.Pairwise (· ≤ ·) := R.pairwise_sort (· ≤ ·)
  have hL_nodup : L.Nodup := R.sort_nodup (· ≤ ·)
  match hL_eq : L with
  | [a1, a2, a3] =>
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hL_sorted
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hL_nodup
    obtain ⟨⟨h12_le, _⟩, h23_le, _⟩ := hL_sorted
    obtain ⟨⟨h12_ne, _⟩, h23_ne, _⟩ := hL_nodup
    have hp12 : a1 < a2 := lt_of_le_of_ne h12_le h12_ne
    have hp23 : a2 < a3 := lt_of_le_of_ne h23_le h23_ne
    have hmem_R : ∀ x, x ∈ R ↔ x = a1 ∨ x = a2 ∨ x = a3 := by
      intro x; rw [← Finset.mem_sort (r := (· ≤ ·))]; change x ∈ L ↔ _; rw [hL_eq]; simp
    have hp_mem : ∀ x ∈ ({a1, a2, a3} : Finset ℕ), x ∈ R := by
      intro x hx; rw [hmem_R]; simpa using hx
    have get_info : ∀ x ∈ R, x.Prime ∧ (x % 24 = 17 ∨ x % 24 = 23) ∧
        isTableExcluded x = false ∧ isCattaneoBadV2 x = false ∧ isAdmissibleV2 x = true := by
      intro x hx
      have hxq1 := Finset.mem_of_mem_erase hx
      have hx5 := Finset.mem_of_mem_erase hxq1
      have hx3 := Finset.mem_of_mem_erase hx5
      have hpf := (Finset.mem_erase.mp hx3).2
      have hne3 := (Finset.mem_erase.mp hx3).1
      obtain ⟨hp, hm, ht⟩ := qpn_admissible_of_val_eq_2 h_floor h_qpn h3 hpf hne3 (hv_rest x hx)
      exact ⟨hp, hm, ht, isCattaneoBadV2_false_of_val_eq_2 h_qpn hpf (hv_rest x hx),
        isAdmissibleV2_of_qpn h_floor h_qpn h3 hpf hne3 (hv_rest x hx)⟩
    obtain ⟨ha1_p, hm1, ht1, _, hadm1⟩ := get_info a1 (hp_mem a1 (by simp))
    obtain ⟨ha2_p, hm2, ht2, hcat2, hadm2⟩ := get_info a2 (hp_mem a2 (by simp))
    obtain ⟨ha3_p, hm3, ht3, _, hadm3⟩ := get_info a3 (hp_mem a3 (by simp))
    have hq2_ne1 : q2 ≠ a1 := (Finset.mem_erase.mp (hp_mem a1 (by simp))).1.symm
    have hq2_ne2 : q2 ≠ a2 := (Finset.mem_erase.mp (hp_mem a2 (by simp))).1.symm
    have hq2_ne3 : q2 ≠ a3 := (Finset.mem_erase.mp (hp_mem a3 (by simp))).1.symm
    have hq1_ne1 : q1 ≠ a1 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hp_mem a1 (by simp)))).1.symm
    have hq1_ne2 : q1 ≠ a2 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hp_mem a2 (by simp)))).1.symm
    have hq1_ne3 : q1 ≠ a3 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hp_mem a3 (by simp)))).1.symm
    have hset : N.primeFactors = {3, 5, q1, q2, a1, a2, a3} := by
      ext x
      have hxR := hmem_R x
      simp only [R, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hxR ⊢
      constructor
      · intro hx
        by_cases h1 : x = 3; · exact Or.inl h1
        by_cases h2 : x = 5; · exact Or.inr (Or.inl h2)
        by_cases h3' : x = q1; · exact Or.inr (Or.inr (Or.inl h3'))
        by_cases h4' : x = q2; · exact Or.inr (Or.inr (Or.inr (Or.inl h4')))
        exact Or.inr (Or.inr (Or.inr (Or.inr (hxR.mp ⟨h4', h3', h2, h1, hx⟩))))
      · rintro (rfl | rfl | rfl | rfl | hr)
        · exact h3_mem
        · exact h5_mem
        · exact hq1_pf
        · exact hq2_pf
        · exact (hxR.mpr hr).2.2.2.2
    have hN_eq : N = N0_C * q1 ^ 4 * q2 ^ 4 * (a1 * a1) * (a2 * a2) * (a3 * a3) := by
      have hN_prod : N = ∏ p ∈ N.primeFactors, p ^ N.factorization p :=
        (Nat.prod_factorization_pow_eq_self h_qpn.1.ne').symm
      rw [hN_prod, hset,
          Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
          Finset.prod_insert (by simp [hq1_ne1, hq1_ne2, hq1_ne3]; omega),
          Finset.prod_insert (by simp [hq2_ne1, hq2_ne2, hq2_ne3]),
          Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
          Finset.prod_singleton,
          hv3, hv5, hvq1, hvq2,
          hv_rest a1 (hp_mem a1 (by simp)), hv_rest a2 (hp_mem a2 (by simp)),
          hv_rest a3 (hp_mem a3 (by simp))]
      change 3 ^ 4 * (5 ^ 6 * (q1 ^ 4 * (q2 ^ 4 * (a1 ^ 2 * (a2 ^ 2 * a3 ^ 2))))) = _
      unfold N0_C; ring
    have hsig_eq : sigma N = S0_C * (q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1) *
        (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) *
        (a1 * a1 + a1 + 1) * (a2 * a2 + a2 + 1) * (a3 * a3 + a3 + 1) := by
      have hsig_prod : sigma N = ∏ p ∈ N.primeFactors, sigma (p ^ N.factorization p) := by
        unfold sigma
        rw [Nat.sum_divisors h_qpn.1.ne']
        refine Finset.prod_congr rfl fun p hp => ?_
        rw [Nat.divisors_prime_pow (Nat.prime_of_mem_primeFactors hp), Finset.sum_map]; rfl
      rw [hsig_prod, hset,
          Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
          Finset.prod_insert (by simp [hq1_ne1, hq1_ne2, hq1_ne3]; omega),
          Finset.prod_insert (by simp [hq2_ne1, hq2_ne2, hq2_ne3]),
          Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
          Finset.prod_singleton,
          hv3, hv5, hvq1, hvq2,
          hv_rest a1 (hp_mem a1 (by simp)), hv_rest a2 (hp_mem a2 (by simp)),
          hv_rest a3 (hp_mem a3 (by simp)),
          sigma_3_pow_4, sigma_5_pow_6, sigma_prime_pow4 hq1_p, sigma_prime_pow4 hq2_p,
          sigma_prime_sq ha1_p, sigma_prime_sq ha2_p, sigma_prime_sq ha3_p]
      unfold S0_C; ring
    have heq_main : S0_C * (q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1) *
        (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) *
        (a1 * a1 + a1 + 1) * (a2 * a2 + a2 + 1) * (a3 * a3 + a3 + 1) =
        2 * (N0_C * q1 ^ 4 * q2 ^ 4 * (a1 * a1) * (a2 * a2) * (a3 * a3)) + 1 := by
      rw [← hsig_eq, ← hN_eq]; exact h_qpn.2
    have h16_main : (S0_C * (q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1) *
        (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) *
        (a1 * a1 + a1 + 1) * (a2 * a2 + a2 + 1) * (a3 * a3 + a3 + 1)) % 16 = 3 := by
      have h := Div15Mixed.two_mul_odd_sq_add_one_mod_16 h_qpn
      rw [← h_qpn.2, hsig_eq] at h; exact h
    have hmod3 : q2 % 3 = q1 % 3 := q1_mod3_eq_q2_mod3 hq1_3 hq2_3 hm1 hm2 hm3 heq_main
    by_cases ha1_17 : a1 = 17
    · subst ha1_17
      have heq3 : S3 * (q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1) *
          (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) * (a2 * a2 + a2 + 1) * (a3 * a3 + a3 + 1) =
          2 * (N3 * q1 ^ 4 * q2 ^ 4 * (a2 * a2) * (a3 * a3)) + 1 := by
        have hN3 : N3 = N0_C * (17 * 17) := by decide
        have hS3 : S3 = S0_C * (17 * 17 + 17 + 1) := by decide
        rw [hN3, hS3]; linarith
      have h16_3 : (S3 * (q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1) *
          (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) * (a2 * a2 + a2 + 1) * (a3 * a3 + a3 + 1)) % 16 =
          3 := by
        have hS3 : S3 = S0_C * (17 * 17 + 17 + 1) := by decide
        have : S3 * (q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1) * (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) *
            (a2 * a2 + a2 + 1) * (a3 * a3 + a3 + 1) =
            S0_C * (q1 ^ 4 + q1 ^ 3 + q1 ^ 2 + q1 + 1) * (q2 ^ 4 + q2 ^ 3 + q2 ^ 2 + q2 + 1) *
            (17 * 17 + 17 + 1) * (a2 * a2 + a2 + 1) * (a3 * a3 + a3 + 1) := by
          rw [hS3]; ring
        rw [this]; exact h16_main
      exact refute_configF_with17 hq1_gt5 hq1_4 hq1_3 hq1_5 hadm_q1 h12 hq2_4 hmod3 hq2_5
        hadm_q2 hq1_ne2 hq1_ne3 hq2_ne2 hq2_ne3 hp12 hp23 hm2 ha2_p hcat2 hadm2 hm3 hadm3
        h16_3 heq3 hq1_cov hp2_cov (checkO0List_append q1SpecsF_127 q1SpecsF_rest ho0_127 ho0_rest)
        h127_ub3 ho1_127_0 ho1_127_1 ho1_127_2 ho1_127_3 ho1_rest
        ho2_127_0 ho2_127_1 ho2_127_2 ho2_127_3 ho2_rest ho3 ho4 ho5
    · exact refute_configF_no17 hq1_gt5 hq1_4 hadm_q1 h12 hq2_4 hmod3 hq2_5 hadm_q2
        ha1_17 hp12 hp23 hq2_ne1 hq2_ne2 hq2_ne3 ha1_p hm1 ht1 hadm1 ha2_p hm2 ht2 hadm2 hcat2
        ha3_p hm3 ht3 h16_main heq_main hno17_cov hno17_q23 hno17_q43 hno17_ge67
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hL_len

theorem qpn_div15_config_f_refuted_of_cert
    (h_floor : UALBF.QPN.ValuationOrder.checkFloorTable UALBF.QPN.ValuationOrder.improvedPrimeFloorTable = true)
    (hcert : checkDiv15ConfigF .full = true) {N q1 q2 : ℕ}
    (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N) (h5 : 5 ∣ N)
    (hcard : N.primeFactors.card = 7)
    (hv3 : N.factorization 3 = 4) (hv5 : N.factorization 5 = 6)
    (hq1 : q1 ∈ (N.primeFactors.erase 3).erase 5)
    (hq2 : q2 ∈ (N.primeFactors.erase 3).erase 5)
    (hq12 : q1 ≠ q2)
    (hvq1 : N.factorization q1 = 4) (hvq2 : N.factorization q2 = 4)
    (hv_rest : ∀ p ∈ (((N.primeFactors.erase 3).erase 5).erase q1).erase q2,
      N.factorization p = 2) :
    False := by
  rcases lt_or_gt_of_ne hq12 with hlt | hgt
  · exact qpn_div15_config_f_refuted_ordered h_floor hcert h_qpn h3 h5 hcard hv3 hv5 hq1 hq2 hlt
      hvq1 hvq2 hv_rest
  · exact qpn_div15_config_f_refuted_ordered h_floor hcert h_qpn h3 h5 hcard hv3 hv5 hq2 hq1 hgt
      hvq2 hvq1 (fun p hp => hv_rest p (by rw [Finset.erase_right_comm] at hp; exact hp))

/-- Soundness of `Div15ConfigFCheck.omegaCeiling` backed by `qpn_prefix_upper_bound_le`. -/
@[ualbf_core_theorem]
theorem checkDiv15ConfigF_omegaCeiling_sound
    {N rem : ℕ} {es : List UALBF.QPN.ReflectiveCertCore.Entry}
    (h_qpn : IsQuasiperfect N)
    (hv : UALBF.QPN.ReflectiveCertSoundness.ValidEntries N es)
    (hrem : (N.primeFactors \ (es.map (·.p)).toFinset).card ≤ rem)
    (hcheck : checkDiv15ConfigF (.omegaCeiling es rem) = true) :
    False :=
  UALBF.QPN.ReflectiveCertSoundness.checkOmegaCeilingEntries_sound h_qpn hv hrem hcheck

/-- Soundness of `Div15ConfigFCheck.cofactorPowDvd` backed by `qpn_cofactor_pow_dvd`. -/
@[ualbf_core_theorem]
theorem checkDiv15ConfigF_cofactorPowDvd_sound
    {N rem idx : ℕ} {es : List UALBF.QPN.ReflectiveCertCore.Entry}
    (h_qpn : IsQuasiperfect N)
    (hv : UALBF.QPN.ReflectiveCertSoundness.ValidEntries N es)
    (hrem : (N.primeFactors \ (es.map (·.p)).toFinset).card ≤ rem)
    (hcheck : checkDiv15ConfigF (.cofactorPowDvd es rem idx) = true) :
    False :=
  UALBF.QPN.ReflectiveCertSoundness.checkCofactorPowDvdEntries_sound h_qpn hv hrem hcheck

end UALBF.QPN.Div15ConfigF
