import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import NumberTheory.Attributes
import Quasiperfect.Kernel.ReflectiveCertSoundness.OmegaCofactor
import Quasiperfect.Kernel.Div15ConfigBVerifier.Helpers
import Quasiperfect.Kernel.Div15ConfigBVerifier.Sweeps
import Quasiperfect.Kernel.Div15ConfigBVerifier.SubcaseNo17
import Quasiperfect.Kernel.Div15ConfigBVerifier.SubcaseWith17Pos01
import Quasiperfect.Kernel.Div15ConfigBVerifier.SubcaseWith17Pos23
/-!
# Master Pure-Kernel Refutation of `15 ∣ N` Config B (`τ(N) = 14,175`)

Wired into polymorphic `RefutationTree` via `Div15ConfigBCheck` / `Div15ConfigBTree`
(`Quasiperfect/Kernel/Div15ConfigBCore.lean`). All 73 `by decide` certificate sweeps
are isolated in zero-Mathlib Layer 3 shards (`QuasiperfectCerts/Div15ConfigBCertShard*.lean`).

Proves `theorem qpn_div15_config_b_refuted_of_cert`:
parameterized by `checkDiv15ConfigB .full = true` (instantiated unconditionally in
`QuasiperfectCerts/Div15ConfigBCert.lean`), no quasiperfect number `N` with `15 ∣ N`
and `ω(N) = 7` can have prime factorization
`N = 3^4 * 5^6 * q^4 * p_1^2 * p_2^2 * p_3^2 * p_4^2`.

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.Div15ConfigB

open Finset Nat
open UALBF
open NumberTheory.Arithmetic
open UALBF.QPN.Div15Omega20

private lemma swap_pos1 {N S a b c d na nb nc nd : ℕ}
    (h : S * a * b * c * d = 2 * (N * na * nb * nc * nd) + 1) :
    S * b * a * c * d = 2 * (N * nb * na * nc * nd) + 1 := by
  rw [show S * b * a * c * d = S * a * b * c * d by ring, h]; ring

private lemma swap_pos2 {N S a b c d na nb nc nd : ℕ}
    (h : S * a * b * c * d = 2 * (N * na * nb * nc * nd) + 1) :
    S * b * c * a * d = 2 * (N * nb * nc * na * nd) + 1 := by
  rw [show S * b * c * a * d = S * a * b * c * d by ring, h]; ring

private lemma swap_pos3 {N S a b c d na nb nc nd : ℕ}
    (h : S * a * b * c * d = 2 * (N * na * nb * nc * nd) + 1) :
    S * b * c * d * a = 2 * (N * nb * nc * nd * na) + 1 := by
  rw [show S * b * c * d * a = S * a * b * c * d by ring, h]; ring

/-- Master refutation of `15 ∣ N` Config B (`3^4 * 5^6 * q^4 * p_1^2 * p_2^2 * p_3^2 * p_4^2`),
    parameterized by `h_cert : checkDiv15ConfigB .full = true` (instantiated unconditionally in
    `QuasiperfectCerts/Div15ConfigBCert.lean`). -/
theorem qpn_div15_config_b_refuted_of_cert
    (h_floor : UALBF.QPN.ValuationOrder.checkFloorTable UALBF.QPN.ValuationOrder.improvedPrimeFloorTable = true)
    (h_cert : checkDiv15ConfigB .full = true) {N q : ℕ}
    (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N) (h5 : 5 ∣ N)
    (hcard : N.primeFactors.card = 7)
    (hv3 : N.factorization 3 = 4) (hv5 : N.factorization 5 = 6)
    (hq : q ∈ (N.primeFactors.erase 3).erase 5)
    (hvq : N.factorization q = 4)
    (hv_rest : ∀ p ∈ ((N.primeFactors.erase 3).erase 5).erase q, N.factorization p = 2) :
    False := by
  unfold checkDiv15ConfigB at h_cert
  simp only [Bool.and_eq_true] at h_cert
  obtain ⟨⟨⟨⟨h_no17, h_pos0⟩, h_pos1⟩, h_pos2⟩, h_pos3⟩ := h_cert
  have h3_mem : 3 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, h_qpn.1.ne'⟩
  have h5_mem : 5 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h5, h_qpn.1.ne'⟩
  have h5_e3 : 5 ∈ N.primeFactors.erase 3 := Finset.mem_erase.mpr ⟨by decide, h5_mem⟩
  have hq_ne5 : q ≠ 5 := (Finset.mem_erase.mp hq).1
  have hq_e3 : q ∈ N.primeFactors.erase 3 := (Finset.mem_erase.mp hq).2
  have hq_ne3 : q ≠ 3 := (Finset.mem_erase.mp hq_e3).1
  have hq_pf : q ∈ N.primeFactors := (Finset.mem_erase.mp hq_e3).2
  have hq_p : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
  set R := ((N.primeFactors.erase 3).erase 5).erase q
  have hR_card : R.card = 4 := by
    rw [Finset.card_erase_of_mem hq, Finset.card_erase_of_mem h5_e3,
        Finset.card_erase_of_mem h3_mem]; omega
  have hR_adm : ∀ p ∈ R, p.Prime ∧ (p % 24 = 17 ∨ p % 24 = 23) ∧ isTableExcluded p = false := by
    intro p hp
    have hp_e5 := Finset.mem_of_mem_erase hp
    have hp_e3 := Finset.mem_of_mem_erase hp_e5
    exact qpn_admissible_of_val_eq_2 h_floor h_qpn h3 (Finset.mem_erase.mp hp_e3).2
      (Finset.mem_erase.mp hp_e3).1 (hv_rest p hp)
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
    have ha1_R : a1 ∈ R := (hmem_R a1).mpr (by simp)
    have ha2_R : a2 ∈ R := (hmem_R a2).mpr (by simp)
    have ha3_R : a3 ∈ R := (hmem_R a3).mpr (by simp)
    have ha4_R : a4 ∈ R := (hmem_R a4).mpr (by simp)
    obtain ⟨ha1_p, hmod1, htab1⟩ := hR_adm a1 ha1_R
    obtain ⟨ha2_p, hmod2, htab2⟩ := hR_adm a2 ha2_R
    obtain ⟨ha3_p, hmod3, htab3⟩ := hR_adm a3 ha3_R
    obtain ⟨ha4_p, hmod4, _⟩ := hR_adm a4 ha4_R
    have hq_ne1 : q ≠ a1 := (Finset.mem_erase.mp ha1_R).1.symm
    have hq_ne2 : q ≠ a2 := (Finset.mem_erase.mp ha2_R).1.symm
    have hq_ne3' : q ≠ a3 := (Finset.mem_erase.mp ha3_R).1.symm
    have hq_ne4 : q ≠ a4 := (Finset.mem_erase.mp ha4_R).1.symm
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
    have hN_eq : N = 3 ^ 4 * 5 ^ 6 * q ^ 4 * a1 ^ 2 * a2 ^ 2 * a3 ^ 2 * a4 ^ 2 := by
      have hN_prod : N = ∏ p ∈ N.primeFactors, p ^ N.factorization p :=
        (Nat.prod_factorization_pow_eq_self h_qpn.1.ne').symm
      rw [hN_prod, hset,
          Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
          Finset.prod_insert (by simp [hq_ne1, hq_ne2, hq_ne3', hq_ne4]),
          Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
          Finset.prod_insert (by simp; omega), Finset.prod_singleton,
          hv3, hv5, hvq, hv_rest a1 ha1_R, hv_rest a2 ha2_R, hv_rest a3 ha3_R, hv_rest a4 ha4_R]
      ring
    have hsig_eq : sigma N = 121 * 19531 * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) *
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
          hv3, hv5, hvq, hv_rest a1 ha1_R, hv_rest a2 ha2_R, hv_rest a3 ha3_R, hv_rest a4 ha4_R,
          sigma_3_pow_4, sigma_5_pow_6, sigma_prime_pow4 hq_p,
          sigma_prime_sq ha1_p, sigma_prime_sq ha2_p, sigma_prime_sq ha3_p, sigma_prime_sq ha4_p]
      ring
    -- Prove q % 3 = 2 via σ(N) ≡ 1 (mod 3), hence q % 24 ∈ {11, 23}
    have hq_mod3 : q % 3 = 2 := by
      have hq_ne0 : q % 3 ≠ 0 := fun h0 => by
        have h3q : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
        rcases (Nat.prime_dvd_prime_iff_eq (by decide) hq_p).mp h3q with rfl; exact hq_ne3 rfl
      by_contra hne2
      have hq_m1 : q % 3 = 1 := by omega
      have hq4_m3 : (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) % 3 = 2 := by
        have h4 : q ^ 4 % 3 = 1 := by rw [Nat.pow_mod, hq_m1]
        have h3' : q ^ 3 % 3 = 1 := by rw [Nat.pow_mod, hq_m1]
        have h2 : q ^ 2 % 3 = 1 := by rw [Nat.pow_mod, hq_m1]
        omega
      have hm1 := sigma_sq_mod_3 (by omega : a1 % 3 = 2)
      have hm2 := sigma_sq_mod_3 (by omega : a2 % 3 = 2)
      have hm3 := sigma_sq_mod_3 (by omega : a3 % 3 = 2)
      have hm4 := sigma_sq_mod_3 (by omega : a4 % 3 = 2)
      have hsig_m3 : sigma N % 3 = 2 := by
        rw [hsig_eq]
        have hstep : ∀ a b : ℕ, a % 3 = 2 → b % 3 = 1 → (a * b) % 3 = 2 := by
          intro a b ha hb; rw [Nat.mul_mod, ha, hb]
        have hbase : (121 * 19531 * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1)) % 3 = 2 := by
          rw [Nat.mul_mod, hq4_m3]
        exact hstep _ _ (hstep _ _ (hstep _ _ (hstep _ _ hbase hm1) hm2) hm3) hm4
      have h2N1_m3 : (2 * N + 1) % 3 = 1 := by obtain ⟨k, hk⟩ := h3; omega
      rw [h_qpn.2] at hsig_m3; omega
    have hq_mod8 := qpn_v4_mod8_3_or_7 h_qpn hq_pf hvq
    have hq_mod24 : q % 24 = 11 ∨ q % 24 = 23 := by omega
    have hq_gt6 : 6 < q := by omega
    -- Case split on a1 = 17 vs 17 < a1
    by_cases ha1_17 : a1 = 17
    · subst ha1_17
      have hq_mod5 := qpn_v4_mod5_ne_1 h_qpn h5 hq_pf hvq
      have hq_ne167 : q ≠ 167 := fun h => qpn_not_val4_167 h_qpn (h ▸ hq_pf) (h ▸ hvq)
      have hq_tab := isTableExcludedV4_false_of_val_eq_4 h_floor h_qpn hq_pf hvq
      have hN3_eq : N3 = 3 ^ 4 * 5 ^ 6 * 17 ^ 2 := by decide
      have hS3_eq : S3 = 121 * 19531 * (17 * 17 + 17 + 1) := by decide
      have hbase :
          S3 * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) * (a2 * a2 + a2 + 1) *
              (a3 * a3 + a3 + 1) * (a4 * a4 + a4 + 1) =
            2 * (N3 * q ^ 4 * (a2 * a2) * (a3 * a3) * (a4 * a4)) + 1 := by
        rw [hS3_eq, hN3_eq]
        have := h_qpn.2; rw [hsig_eq, hN_eq] at this; linarith
      by_cases h0 : q < a2
      · exact config_b_with17_pos0_refuted h_pos0 hq_p ha2_p hq_mod24 hq_mod5 hq_ne167 hq_tab
          hmod2 hmod3 htab2 hq_gt6 h0 h23 h34 hbase
      by_cases h1 : q < a3
      · exact config_b_with17_pos1_refuted h_pos1 ha2_p hq_p hmod2 htab2 hq_mod24 hq_mod5 hq_ne167 hq_tab
          hmod3 h12 (lt_of_le_of_ne (not_lt.mp h0) hq_ne2.symm) h1 h34 (swap_pos1 hbase)
      by_cases h2 : q < a4
      · exact config_b_with17_pos2_refuted h_pos2 ha2_p ha3_p hmod2 hmod3 htab2 htab3 hq_mod24
          h12 h23 (lt_of_le_of_ne (not_lt.mp h1) hq_ne3'.symm) h2 (swap_pos2 hbase)
      · exact config_b_with17_pos3_refuted h_pos3 ha2_p ha3_p hmod2 hmod3 hmod4 htab2 htab3
          h12 h23 h34 (lt_of_le_of_ne (not_lt.mp h2) hq_ne4.symm) (swap_pos3 hbase)
    · exact config_b_no17_refuted h_floor h_no17 h_qpn h3 h5 hset (by omega) ⟨hq_ne1, hq_ne2, hq_ne3', hq_ne4⟩
        (by omega) h12 h23 h34 hv3 hv5 hvq
        (hv_rest a1 ha1_R) (hv_rest a2 ha2_R) (hv_rest a3 ha3_R) (hv_rest a4 ha4_R)
        hq_mod24 hN_eq hsig_eq
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hL_len

/-! ### Polymorphic `RefutationTree` Leaf Soundness Bridges -/

/-- Soundness bridge for the `.quadNoRoot` leaf of `Div15ConfigBCheck`. -/
theorem checkDiv15ConfigB_quadNoRoot_sound {N6 S6 p5 : ℕ}
    (hN6 : 1 ≤ N6) (hS6 : 2 ≤ S6) (hp5 : 2 ≤ p5)
    (heq : S6 * (p5 * p5 + p5 + 1) = 2 * (N6 * (p5 * p5)) + 1)
    (hchk : checkDiv15ConfigB (.quadNoRoot N6 S6) = true) : False :=
  checkQuadNoRoot_sound hN6 hS6 hp5 heq hchk

/-- Soundness bridge for the `.quarticNoRoot` leaf of `Div15ConfigBCheck`. -/
theorem checkDiv15ConfigB_quarticNoRoot_sound {N6 S6 q : ℕ}
    (hN6 : 1 ≤ N6) (hS6 : 2 ≤ S6) (hq : 2 ≤ q)
    (heq : S6 * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) = 2 * (N6 * q ^ 4) + 1)
    (hchk : checkDiv15ConfigB (.quarticNoRoot N6 S6) = true) : False :=
  checkQuarticNoRoot_sound hN6 hS6 hq heq hchk

/-- Soundness of `Div15ConfigBCheck.omegaCeiling` backed by `qpn_prefix_upper_bound_le`. -/
@[ualbf_core_theorem]
theorem checkDiv15ConfigB_omegaCeiling_sound
    {N rem : ℕ} {es : List UALBF.QPN.ReflectiveCertCore.Entry}
    (h_qpn : IsQuasiperfect N)
    (hv : UALBF.QPN.ReflectiveCertSoundness.ValidEntries N es)
    (hrem : (N.primeFactors \ (es.map (·.p)).toFinset).card ≤ rem)
    (hcheck : checkDiv15ConfigB (.omegaCeiling es rem) = true) :
    False :=
  UALBF.QPN.ReflectiveCertSoundness.checkOmegaCeilingEntries_sound h_qpn hv hrem hcheck

/-- Soundness of `Div15ConfigBCheck.cofactorPowDvd` backed by `qpn_cofactor_pow_dvd`. -/
@[ualbf_core_theorem]
theorem checkDiv15ConfigB_cofactorPowDvd_sound
    {N rem idx : ℕ} {es : List UALBF.QPN.ReflectiveCertCore.Entry}
    (h_qpn : IsQuasiperfect N)
    (hv : UALBF.QPN.ReflectiveCertSoundness.ValidEntries N es)
    (hrem : (N.primeFactors \ (es.map (·.p)).toFinset).card ≤ rem)
    (hcheck : checkDiv15ConfigB (.cofactorPowDvd es rem idx) = true) :
    False :=
  UALBF.QPN.ReflectiveCertSoundness.checkCofactorPowDvdEntries_sound h_qpn hv hrem hcheck

end UALBF.QPN.Div15ConfigB
