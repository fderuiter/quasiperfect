import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Ring
import Quasiperfect.Kernel.Div15Omega20Verifier.EulerExclusion
import Quasiperfect.Kernel.Div15Omega20Verifier.PairRefutation
import Quasiperfect.Kernel.QuadFormNeg2BottleneckCerts
import Quasiperfect.Kernel.ReflectiveCertSoundness.OmegaCofactor
/-!
# Parameterized Master Soundness Theorem for `15 ∣ N, Ω(N) = 20`

Proves `qpn_div15_omega20_refuted_of_cert`, parameterized on the pure-kernel
checker hypothesis `checkDiv15Omega20 .full = true` (discharged in Layer 3
under `QuasiperfectCerts/Div15Omega20Cert.lean`).

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.Div15Omega20

open Finset Nat
open UALBF
open NumberTheory.ReflectivePrimitives hiding cond_eq_ite

/-- Parameterized pure-kernel soundness theorem for the sole residual `15 ∣ N`
    configuration with `Ω(N) = 20`: given `checkDiv15Omega20 .full = true`,
    no quasiperfect number has `3 ∣ N`, `5 ∣ N`, `ω(N) = 7`, `v_3(N) = 4`,
    `v_5(N) = 6`, and `v_p(N) = 2` for all five remaining prime factors. -/
@[ualbf_core_theorem]
theorem qpn_div15_omega20_refuted_of_cert
    (h_floor : UALBF.QPN.ValuationOrder.checkFloorTable UALBF.QPN.ValuationOrder.improvedPrimeFloorTable = true)
    (hcert : checkDiv15Omega20 .full = true)
    {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : 3 ∈ N.primeFactors) (h5 : 5 ∈ N.primeFactors)
    (hcard : N.primeFactors.card = 7)
    (hv3 : N.factorization 3 = 4) (hv5 : N.factorization 5 = 6)
    (hv_rest : ∀ p ∈ (N.primeFactors.erase 3).erase 5, N.factorization p = 2) :
    False := by
  unfold checkDiv15Omega20 at hcert
  simp only [Bool.and_eq_true] at hcert
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨p2_all_valid, p3_specs_all_valid⟩, p3_specs_cover_valid⟩,
    other_pairs_valid⟩, pair_167_449_ub_valid⟩, pair_167_449_chunk0⟩,
    pair_167_449_chunk1⟩, pair_167_449_chunk2⟩, pair_167_449_chunk3⟩,
    pair_167_449_chunk4⟩, pair_167_449_chunk5⟩, pair_167_449_chunk6⟩,
    pair_167_449_chunk7⟩, pair_167_449_chunk8⟩ := hcert
  have h3_dvd : 3 ∣ N := Nat.dvd_of_mem_primeFactors h3
  have h17_mem_R : 17 ∈ (N.primeFactors.erase 3).erase 5 :=
    div15_omega20_has_17 h_floor h_qpn h3 h5 hcard hv_rest
  have h5_mem_e3 : 5 ∈ N.primeFactors.erase 3 := Finset.mem_erase.mpr ⟨by decide, h5⟩
  set Q := ((N.primeFactors.erase 3).erase 5).erase 17
  have hQ_card : Q.card = 4 := by
    rw [Finset.card_erase_of_mem h17_mem_R,
        Finset.card_erase_of_mem h5_mem_e3,
        Finset.card_erase_of_mem h3]
    omega
  set L := Q.sort (· ≤ ·)
  have hL_len : L.length = 4 := by rw [Finset.length_sort, hQ_card]
  have hL_sorted : L.Pairwise (· ≤ ·) := Q.pairwise_sort (· ≤ ·)
  have hL_nodup : L.Nodup := Q.sort_nodup (· ≤ ·)
  match hL_eq : L with
  | [p2, p3, p4, p5] =>
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hL_sorted
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hL_nodup
    obtain ⟨⟨h23_le, _, _⟩, ⟨h34_le, _⟩, h45_le, _⟩ := hL_sorted
    obtain ⟨⟨h23_ne, _, _⟩, ⟨h34_ne, _⟩, h45_ne, _⟩ := hL_nodup
    have h23 : p2 < p3 := lt_of_le_of_ne h23_le h23_ne
    have h34 : p3 < p4 := lt_of_le_of_ne h34_le h34_ne
    have h45 : p4 < p5 := lt_of_le_of_ne h45_le h45_ne
    have hmem_Q : ∀ x, x ∈ Q ↔ x = p2 ∨ x = p3 ∨ x = p4 ∨ x = p5 := by
      intro x
      rw [← Finset.mem_sort (r := (· ≤ ·))]
      change x ∈ L ↔ _
      rw [hL_eq]
      simp
    have hQ_eq : Q = {p2, p3, p4, p5} := by
      ext x; rw [hmem_Q]; simp
    have hset : N.primeFactors = {3, 5, 17, p2, p3, p4, p5} := by
      ext x
      have hxQ := hmem_Q x
      simp only [Q, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton] at hxQ ⊢
      constructor
      · intro hx
        by_cases hx3 : x = 3
        · exact Or.inl hx3
        · by_cases hx5 : x = 5
          · exact Or.inr (Or.inl hx5)
          · by_cases hx17 : x = 17
            · exact Or.inr (Or.inr (Or.inl hx17))
            · exact Or.inr (Or.inr (Or.inr (hxQ.mp ⟨hx17, hx5, hx3, hx⟩)))
      · rintro (rfl | rfl | rfl | hrest)
        · exact h3
        · exact h5
        · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h17_mem_R)
        · exact (hxQ.mpr hrest).2.2.2
    have hmem_R : ∀ x ∈ ({p2, p3, p4, p5} : Finset ℕ), x ∈ (N.primeFactors.erase 3).erase 5 := by
      intro x hx
      have hxQ : x ∈ Q := hQ_eq.symm ▸ hx
      exact Finset.mem_of_mem_erase hxQ
    have hp2_R := hmem_R p2 (by simp)
    have hp3_R := hmem_R p3 (by simp)
    have hp4_R := hmem_R p4 (by simp)
    have hp5_R := hmem_R p5 (by simp)
    have hp2_pf : p2 ∈ N.primeFactors := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp2_R)
    have hp3_pf : p3 ∈ N.primeFactors := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp3_R)
    have hp4_pf : p4 ∈ N.primeFactors := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp4_R)
    have hp5_pf : p5 ∈ N.primeFactors := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hp5_R)
    have hp2_ne3 : p2 ≠ 3 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hp2_R)).1
    have hp3_ne3 : p3 ≠ 3 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hp3_R)).1
    have hp4_ne3 : p4 ≠ 3 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hp4_R)).1
    have hp2_ne17 : p2 ≠ 17 :=
      (Finset.mem_erase.mp (hQ_eq.symm ▸ (by simp : p2 ∈ ({p2, p3, p4, p5} : Finset ℕ)))).1
    obtain ⟨hp2_prime, hmod2, htab2⟩ :=
      qpn_admissible_of_val_eq_2 h_floor h_qpn h3_dvd hp2_pf hp2_ne3 (hv_rest p2 hp2_R)
    obtain ⟨hp3_prime, hmod3, htab3⟩ :=
      qpn_admissible_of_val_eq_2 h_floor h_qpn h3_dvd hp3_pf hp3_ne3 (hv_rest p3 hp3_R)
    obtain ⟨_, hmod4, _⟩ :=
      qpn_admissible_of_val_eq_2 h_floor h_qpn h3_dvd hp4_pf hp4_ne3 (hv_rest p4 hp4_R)
    have h17_2 : 17 < p2 := by omega
    obtain ⟨hN_eq, hsig_eq⟩ := div15_omega20_exact_decomp h_qpn hset h17_2 h23 h34 h45
      hv3 hv5 (hv_rest 17 h17_mem_R) (hv_rest p2 hp2_R) (hv_rest p3 hp3_R)
      (hv_rest p4 hp4_R) (hv_rest p5 hp5_R)
    have hmain_eq :
        S3 * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) * (p4 * p4 + p4 + 1) *
            (p5 * p5 + p5 + 1) =
          2 * (N3 * (p2 * p2) * (p3 * p3) * (p4 * p4) * (p5 * p5)) + 1 := by
      rw [← hsig_eq, h_qpn.2, hN_eq]
    -- Step 1: Bound and filter `p2`
    have hp2_chk := p2_all_valid
    unfold checkP2All at hp2_chk
    simp only [Bool.and_eq_true] at hp2_chk
    have hp2_le : p2 ≤ 485 :=
      checkP2UpperBound_sound h23 h34 h45 hmain_eq hp2_chk.1
    set m2 := p2 / 24
    have hstep2 := checkP2Range_sound 21 0 hp2_chk.2 m2 (by omega) (by omega)
    have hcand2 := checkP2Mod24Step_sound hstep2 h17_2 hp2_le (by omega)
    unfold checkP2Cand at hcand2
    simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_mul_eq, nat_add_eq,
      Nat.ble_eq] at hcand2
    have hnot_comp2 : isComposite p2 = false := by
      cases hc : isComposite p2 with
      | false => rfl
      | true => exact absurd hp2_prime (not_prime_of_isComposite hc)
    simp only [hnot_comp2, htab2, Bool.false_eq_true, ↓reduceIte] at hcand2
    by_cases hov2 : 2 * (N3 * (p2 * p2)) ≤ S3 * (p2 * p2 + p2 + 1)
    · have hM_eq : N3 * (p2 * p2) = 3 ^ 4 * 5 ^ 6 * 17 ^ 2 * p2 ^ 2 := by
        change 365765625 * (p2 * p2) = 3 ^ 4 * 5 ^ 6 * 17 ^ 2 * p2 ^ 2; ring
      have hcop4 : Nat.Coprime (N3 * (p2 * p2)) ((p3 * p3) * (p4 * p4) * (p5 * p5)) := by
        rw [hM_eq]
        have hcop_one : ∀ q : ℕ, q.Prime → 17 < q → q ≠ p2 →
            Nat.Coprime (3 ^ 4 * 5 ^ 6 * 17 ^ 2 * p2 ^ 2) (q * q) := by
          intro q hq hq17 hqp2
          have hqsq : q * q = q ^ 2 := by ring
          rw [hqsq]
          refine Nat.Coprime.mul_left ?_ (((Nat.coprime_primes hp2_prime hq).mpr hqp2.symm).pow 2 2)
          refine Nat.Coprime.mul_left ?_
            (((Nat.coprime_primes (by decide : Nat.Prime 17) hq).mpr (by omega)).pow 2 2)
          refine Nat.Coprime.mul_left
            (((Nat.coprime_primes (by decide : Nat.Prime 3) hq).mpr (by omega)).pow 4 2)
            (((Nat.coprime_primes (by decide : Nat.Prime 5) hq).mpr (by omega)).pow 6 2)
        have hp4_prime : p4.Prime := Nat.prime_of_mem_primeFactors hp4_pf
        have hp5_prime : p5.Prime := Nat.prime_of_mem_primeFactors hp5_pf
        exact Nat.Coprime.mul_right
          (Nat.Coprime.mul_right (hcop_one p3 hp3_prime (by omega) (by omega))
            (hcop_one p4 hp4_prime (by omega) (by omega)))
          (hcop_one p5 hp5_prime (by omega) (by omega))
      have hsig_M : sigma (N3 * (p2 * p2)) = S3 * (p2 * p2 + p2 + 1) := by
        rw [hM_eq]
        have hmul : ∀ a b : ℕ, Nat.Coprime a b → sigma (a * b) = sigma a * sigma b :=
          fun a b hc => Nat.Coprime.sum_divisors_mul hc
        have h3p : Nat.Prime 3 := by decide
        have h5p : Nat.Prime 5 := by decide
        have h17p : Nat.Prime 17 := by decide
        rw [hmul _ (p2 ^ 2) (by
              refine Nat.Coprime.mul_left ?_
                (((Nat.coprime_primes h17p hp2_prime).mpr (by omega)).pow 2 2)
              exact Nat.Coprime.mul_left
                (((Nat.coprime_primes h3p hp2_prime).mpr (by omega)).pow 4 2)
                (((Nat.coprime_primes h5p hp2_prime).mpr (by omega)).pow 6 2)),
            hmul _ (17 ^ 2) (Nat.Coprime.mul_left
              (((Nat.coprime_primes h3p h17p).mpr (by decide)).pow 4 2)
              (((Nat.coprime_primes h5p h17p).mpr (by decide)).pow 6 2)),
            hmul (3 ^ 4) (5 ^ 6) (((Nat.coprime_primes h3p h5p).mpr (by decide)).pow 4 6)]
        rw [sigma_3_pow_4, sigma_5_pow_6, sigma_17_pow_2, sigma_prime_sq hp2_prime]
        change 121 * 19531 * 307 * (p2 * p2 + p2 + 1) = 725518057 * (p2 * p2 + p2 + 1)
        ring
      have hN_split : N = (N3 * (p2 * p2)) * ((p3 * p3) * (p4 * p4) * (p5 * p5)) := by
        rw [hN_eq]; ring
      have hM_pos : 1 ≤ N3 * (p2 * p2) :=
        Nat.mul_pos (by decide : 0 < N3) (Nat.mul_pos (by omega) (by omega))
      have hR_ge2 : 2 ≤ p3 * p3 * (p4 * p4) * (p5 * p5) := by
        have h1 : 2 ≤ p3 := by omega
        have h2 : 1 ≤ p3 * (p4 * p4) * (p5 * p5) :=
          Nat.mul_pos (Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega)))
            (Nat.mul_pos (by omega) (by omega))
        calc 2 ≤ p3 := h1
          _ = p3 * 1 := by ring
          _ ≤ p3 * (p3 * (p4 * p4) * (p5 * p5)) := Nat.mul_le_mul_left p3 h2
          _ = p3 * p3 * (p4 * p4) * (p5 * p5) := by ring
      exact overflow_contra h_qpn hN_split hcop4 hM_pos hR_ge2 (hsig_M.symm ▸ hov2)
    · simp only [hov2, ↓reduceIte] at hcand2
      have hp2_mem : p2 ∈ p2Candidates := (memNatList_iff p2Candidates).mp hcand2
      -- Step 2: Find the matching `(p2, p3_hi, allowed)` entry in `p3Specs`
      have hspec_exists : ∃ hi allowed, (p2, hi, allowed) ∈ p3Specs := by
        have hall : ∀ q ∈ p2Candidates, ∃ hi allowed, (q, hi, allowed) ∈ p3Specs := by
          intro q hq
          have hmem : q ∈ p3Specs.map Prod.fst := by
            have hsub : ∀ x ∈ p2Candidates, x ∈ p3Specs.map Prod.fst := by decide
            exact hsub q hq
          rcases List.mem_map.mp hmem with ⟨⟨a, hi, allowed⟩, hmem', rfl⟩
          exact ⟨hi, allowed, hmem'⟩
        exact hall p2 hp2_mem
      obtain ⟨p3_hi, allowed, hspec_mem⟩ := hspec_exists
      have hspec_ok := checkP3SpecsAll_sound p3Specs p3_specs_all_valid (p2, p3_hi, allowed) hspec_mem
      unfold checkP3SpecEntry at hspec_ok
      simp only [nat_mul_eq, nat_add_eq, nat_div_eq, nat_sub_eq, Bool.and_eq_true] at hspec_ok
      set N4 := N3 * (p2 * p2)
      set S4 := S3 * (p2 * p2 + p2 + 1)
      have hp3_le : p3 ≤ p3_hi :=
        checkP3UpperBound_sound h34 h45 hmain_eq hspec_ok.1
      set m3 := p3 / 24
      have hstep3 := checkP3Range_sound (p3_hi / 24 - p2 / 24 + 1) (p2 / 24) hspec_ok.2
        m3 (by omega) (by omega)
      have hcand3 := checkP3Mod24Step_sound hstep3 h23 hp3_le (by omega)
      unfold checkP3Cand at hcand3
      simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_mul_eq, nat_add_eq,
        Nat.ble_eq] at hcand3
      have hnot_comp3 : isComposite p3 = false := by
        cases hc : isComposite p3 with
        | false => rfl
        | true => exact absurd hp3_prime (not_prime_of_isComposite hc)
      simp only [hnot_comp3, htab3, Bool.false_eq_true, ↓reduceIte] at hcand3
      by_cases hov3 : 2 * (N4 * (p3 * p3)) ≤ S4 * (p3 * p3 + p3 + 1)
      · have hM_eq : N4 * (p3 * p3) = 3 ^ 4 * 5 ^ 6 * 17 ^ 2 * p2 ^ 2 * p3 ^ 2 := by
          change 365765625 * (p2 * p2) * (p3 * p3) = 3 ^ 4 * 5 ^ 6 * 17 ^ 2 * p2 ^ 2 * p3 ^ 2
          ring
        have hcop5 : Nat.Coprime (N4 * (p3 * p3)) ((p4 * p4) * (p5 * p5)) := by
          rw [hM_eq]
          have hcop_one : ∀ q : ℕ, q.Prime → 17 < q → q ≠ p2 → q ≠ p3 →
              Nat.Coprime (3 ^ 4 * 5 ^ 6 * 17 ^ 2 * p2 ^ 2 * p3 ^ 2) (q * q) := by
            intro q hq hq17 hqp2 hqp3
            have hqsq : q * q = q ^ 2 := by ring
            rw [hqsq]
            refine Nat.Coprime.mul_left ?_
              (((Nat.coprime_primes hp3_prime hq).mpr hqp3.symm).pow 2 2)
            refine Nat.Coprime.mul_left ?_
              (((Nat.coprime_primes hp2_prime hq).mpr hqp2.symm).pow 2 2)
            refine Nat.Coprime.mul_left ?_
              (((Nat.coprime_primes (by decide : Nat.Prime 17) hq).mpr (by omega)).pow 2 2)
            refine Nat.Coprime.mul_left
              (((Nat.coprime_primes (by decide : Nat.Prime 3) hq).mpr (by omega)).pow 4 2)
              (((Nat.coprime_primes (by decide : Nat.Prime 5) hq).mpr (by omega)).pow 6 2)
          have hp4_prime : p4.Prime := Nat.prime_of_mem_primeFactors hp4_pf
          have hp5_prime : p5.Prime := Nat.prime_of_mem_primeFactors hp5_pf
          exact Nat.Coprime.mul_right
            (hcop_one p4 hp4_prime (by omega) (by omega) (by omega))
            (hcop_one p5 hp5_prime (by omega) (by omega) (by omega))
        have hsig_M : sigma (N4 * (p3 * p3)) = S4 * (p3 * p3 + p3 + 1) := by
          rw [hM_eq]
          have hmul : ∀ a b : ℕ, Nat.Coprime a b → sigma (a * b) = sigma a * sigma b :=
            fun a b hc => Nat.Coprime.sum_divisors_mul hc
          have h3p : Nat.Prime 3 := by decide
          have h5p : Nat.Prime 5 := by decide
          have h17p : Nat.Prime 17 := by decide
          rw [hmul _ (p3 ^ 2) (by
                refine Nat.Coprime.mul_left ?_
                  (((Nat.coprime_primes hp2_prime hp3_prime).mpr (by omega)).pow 2 2)
                refine Nat.Coprime.mul_left ?_
                  (((Nat.coprime_primes h17p hp3_prime).mpr (by omega)).pow 2 2)
                exact Nat.Coprime.mul_left
                  (((Nat.coprime_primes h3p hp3_prime).mpr (by omega)).pow 4 2)
                  (((Nat.coprime_primes h5p hp3_prime).mpr (by omega)).pow 6 2)),
              hmul _ (p2 ^ 2) (by
                refine Nat.Coprime.mul_left ?_
                  (((Nat.coprime_primes h17p hp2_prime).mpr (by omega)).pow 2 2)
                exact Nat.Coprime.mul_left
                  (((Nat.coprime_primes h3p hp2_prime).mpr (by omega)).pow 4 2)
                  (((Nat.coprime_primes h5p hp2_prime).mpr (by omega)).pow 6 2)),
              hmul _ (17 ^ 2) (Nat.Coprime.mul_left
                (((Nat.coprime_primes h3p h17p).mpr (by decide)).pow 4 2)
                (((Nat.coprime_primes h5p h17p).mpr (by decide)).pow 6 2)),
              hmul (3 ^ 4) (5 ^ 6) (((Nat.coprime_primes h3p h5p).mpr (by decide)).pow 4 6)]
          rw [sigma_3_pow_4, sigma_5_pow_6, sigma_17_pow_2, sigma_prime_sq hp2_prime,
              sigma_prime_sq hp3_prime]
          change 121 * 19531 * 307 * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) =
            725518057 * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1)
          ring
        have hN_split : N = (N4 * (p3 * p3)) * ((p4 * p4) * (p5 * p5)) := by
          rw [hN_eq]; ring
        have hM_pos : 1 ≤ N4 * (p3 * p3) :=
          Nat.mul_pos
            (Nat.mul_pos (by decide : 0 < N3) (Nat.mul_pos (by omega) (by omega)))
            (Nat.mul_pos (by omega) (by omega))
        have hR_ge2 : 2 ≤ p4 * p4 * (p5 * p5) := by
          have h1 : 2 ≤ p4 := by omega
          have h2 : 1 ≤ p4 * (p5 * p5) :=
            Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
          calc 2 ≤ p4 := h1
            _ = p4 * 1 := by ring
            _ ≤ p4 * (p4 * (p5 * p5)) := Nat.mul_le_mul_left p4 h2
            _ = p4 * p4 * (p5 * p5) := by ring
        exact overflow_contra h_qpn hN_split hcop5 hM_pos hR_ge2 (hsig_M.symm ▸ hov3)
      · simp only [hov3, ↓reduceIte] at hcand3
        have hp3_mem : p3 ∈ allowed := (memNatList_iff allowed).mp hcand3
        have hcov := checkP3SpecsCover_sound p3Specs p3_specs_cover_valid
          p2 p3_hi allowed hspec_mem p3 hp3_mem
        rcases hcov with ⟨rfl, rfl⟩ | ⟨p4_hi, hpair_mem⟩
        · exact pair_167_449_refuted pair_167_449_ub_valid
            pair_167_449_chunk0 pair_167_449_chunk1 pair_167_449_chunk2
            pair_167_449_chunk3 pair_167_449_chunk4 pair_167_449_chunk5
            pair_167_449_chunk6 pair_167_449_chunk7 pair_167_449_chunk8
            h34 h45 hmod4 hmain_eq
        · exact other_pair_refuted other_pairs_valid hpair_mem (by omega)
            h23 h34 h45 hmod4 hmain_eq
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hL_len

/-- Soundness of `Div15Omega20Check.omegaCeiling` backed by `qpn_prefix_upper_bound_le`
    and `qpn_upper_bound_by_omega`. -/
@[ualbf_core_theorem]
theorem checkDiv15Omega20_omegaCeiling_sound
    {N rem : ℕ} {es : List UALBF.QPN.ReflectiveCertCore.Entry}
    (h_qpn : IsQuasiperfect N)
    (hv : UALBF.QPN.ReflectiveCertSoundness.ValidEntries N es)
    (hrem : (N.primeFactors \ (es.map (·.p)).toFinset).card ≤ rem)
    (hcheck : checkDiv15Omega20 (.omegaCeiling es rem) = true) :
    False :=
  UALBF.QPN.ReflectiveCertSoundness.checkOmegaCeilingEntries_sound h_qpn hv hrem hcheck

/-- Soundness of `Div15Omega20Check.cofactorPowDvd` backed by `qpn_cofactor_pow_dvd`
    and `qpn_cofactor_pow_sq_bound` (with `qpn_prefix_upper_bound_le`). -/
@[ualbf_core_theorem]
theorem checkDiv15Omega20_cofactorPowDvd_sound
    {N rem idx : ℕ} {es : List UALBF.QPN.ReflectiveCertCore.Entry}
    (h_qpn : IsQuasiperfect N)
    (hv : UALBF.QPN.ReflectiveCertSoundness.ValidEntries N es)
    (hrem : (N.primeFactors \ (es.map (·.p)).toFinset).card ≤ rem)
    (hcheck : checkDiv15Omega20 (.cofactorPowDvd es rem idx) = true) :
    False :=
  UALBF.QPN.ReflectiveCertSoundness.checkCofactorPowDvdEntries_sound h_qpn hv hrem hcheck

/-- Soundness of `Div15Omega20Check.quadFormNeg2` (mod-8 local obstruction). -/
theorem checkDiv15Omega20_quadFormNeg2_obstruction_sound
    {m0 D q : ℕ} {m0Cert : NumberTheory.PrimalityCert.FactorCert}
    {qCert : UALBF.Certificate.QuadFormNeg2Cert.PrimeCert}
    (hcheck : checkDiv15Omega20 (.quadFormNeg2 (.mod8Obstruction m0 D m0Cert q qCert)) = true) :
    ∀ n : ℕ, IsQuasiperfect n → m0 ^ 2 ∣ n → Nat.Coprime m0 (n / m0 ^ 2) → False :=
  UALBF.Certificate.QuadFormNeg2Cert.checkQuadFormNeg2Cert_obstruction_sound hcheck

/-- Soundness of `Div15Omega20Check.quadFormNeg2` (coprimality obstruction). -/
theorem checkDiv15Omega20_quadFormNeg2_coprime_sound
    {m0 D p : ℕ} {m0Cert : NumberTheory.PrimalityCert.FactorCert}
    {pCert : UALBF.Certificate.QuadFormNeg2Cert.PrimeCert}
    (hcheck : checkDiv15Omega20 (.quadFormNeg2 (.coprimeObstruction m0 D m0Cert p pCert)) = true) :
    ∀ n : ℕ, IsQuasiperfect n → m0 ^ 2 ∣ n → Nat.Coprime m0 (n / m0 ^ 2) → False :=
  UALBF.Certificate.QuadFormNeg2Cert.checkQuadFormNeg2Cert_coprime_obstruction_sound hcheck

private lemma exactVal_of_factorization {N p k : ℕ} (hN : N ≠ 0) (hp : p.Prime)
    (hfac : N.factorization p = k) :
    ExactValuation p k N := by
  refine ⟨?_, ?_⟩
  · rw [← hfac]; exact Nat.ordProj_dvd N p
  · intro hnext
    have hle : k + 1 ≤ N.factorization p := (hp.pow_dvd_iff_le_factorization hN).mp hnext
    omega

/-- Direct `QuadFormNeg2` exclusion of all nine obstructed small primes
    `q ∈ {7, 11, 13, 19, 23, 29, 31, 37, 43}` from any `15 ∣ N` minimal-valuation
    configuration (`v_3(N) = 4`, `v_5(N) = 6`, `v_q(N) = 2`). -/
theorem div15_omega20_not_dvd_obstructed_prime
    (h_obs : UALBF.Certificate.QuadFormNeg2BottleneckCerts.QuadFormNeg2ObstructedPrimesRefuted)
    {N q : ℕ} (h_qpn : IsQuasiperfect N)
    (hv3 : N.factorization 3 = 4) (hv5 : N.factorization 5 = 6)
    (hvq : N.factorization q = 2)
    (hq_mem : q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 19 ∨ q = 23 ∨ q = 29 ∨ q = 31 ∨ q = 37 ∨
      q = 42 + 1) :
    False := by
  have hN : N ≠ 0 := h_qpn.1.ne'
  have h3e : ExactValuation 3 4 N := exactVal_of_factorization hN (by decide) hv3
  have h5e : ExactValuation 5 6 N := exactVal_of_factorization hN (by decide) hv5
  obtain ⟨h7875, h12375, h14625, h21375, h25875, h32625, h34875, h41625, h48375⟩ := h_obs
  open UALBF.Certificate.QuadFormNeg2BottleneckCerts in
  rcases hq_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hq := exact_prefix_1125_mul_of_exactVal (by decide : Nat.Prime 7) (by decide)
      h3e h5e (exactVal_of_factorization hN (by decide) hvq)
    exact h7875 h_qpn hq.1 hq.2
  · have hq := exact_prefix_1125_mul_of_exactVal (by decide : Nat.Prime 11) (by decide)
      h3e h5e (exactVal_of_factorization hN (by decide) hvq)
    exact h12375 h_qpn hq.1 hq.2
  · have hq := exact_prefix_1125_mul_of_exactVal (by decide : Nat.Prime 13) (by decide)
      h3e h5e (exactVal_of_factorization hN (by decide) hvq)
    exact h14625 h_qpn hq.1 hq.2
  · have hq := exact_prefix_1125_mul_of_exactVal (by decide : Nat.Prime 19) (by decide)
      h3e h5e (exactVal_of_factorization hN (by decide) hvq)
    exact h21375 h_qpn hq.1 hq.2
  · have hq := exact_prefix_1125_mul_of_exactVal (by decide : Nat.Prime 23) (by decide)
      h3e h5e (exactVal_of_factorization hN (by decide) hvq)
    exact h25875 h_qpn hq.1 hq.2
  · have hq := exact_prefix_1125_mul_of_exactVal (by decide : Nat.Prime 29) (by decide)
      h3e h5e (exactVal_of_factorization hN (by decide) hvq)
    exact h32625 h_qpn hq.1 hq.2
  · have hq := exact_prefix_1125_mul_of_exactVal (by decide : Nat.Prime 31) (by decide)
      h3e h5e (exactVal_of_factorization hN (by decide) hvq)
    exact h34875 h_qpn hq.1 hq.2
  · have hq := exact_prefix_1125_mul_of_exactVal (by decide : Nat.Prime 37) (by decide)
      h3e h5e (exactVal_of_factorization hN (by decide) hvq)
    exact h41625 h_qpn hq.1 hq.2
  · have hq := exact_prefix_1125_mul_of_exactVal (by decide : Nat.Prime (42 + 1)) (by decide)
      h3e h5e (exactVal_of_factorization hN (by decide) hvq)
    exact h48375 h_qpn hq.1 hq.2

end UALBF.QPN.Div15Omega20
