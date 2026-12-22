import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Quasiperfect.Kernel.Div15Omega20Verifier.Sweeps
/-!
# Pair Refutation and Exact Decomposition for `15 ∣ N, Ω(N) = 20`

Proves parameterized soundness of the `(167, 449)` 9-chunk refutation,
the 46-pair `otherPairs` refutation, and the exact factorization / divisor-sum
decomposition `div15_omega20_exact_decomp`.

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.Div15Omega20

open Finset Nat
open UALBF
open NumberTheory.ReflectivePrimitives hiding cond_eq_ite

lemma pair_167_449_refuted {p4 p5 : ℕ}
    (hub : checkP4UpperBound N5_167_449 S5_167_449 107960 = true)
    (hc0 : check167_449_Chunk 18 = true)
    (hc1 : check167_449_Chunk 530 = true)
    (hc2 : check167_449_Chunk 1042 = true)
    (hc3 : check167_449_Chunk 1554 = true)
    (hc4 : check167_449_Chunk 2066 = true)
    (hc5 : check167_449_Chunk 2578 = true)
    (hc6 : check167_449_Chunk 3090 = true)
    (hc7 : check167_449_Chunk 3602 = true)
    (hc8 : check167_449_Chunk 4114 = true)
    (hp4_gt : 449 < p4) (h45 : p4 < p5)
    (hmod4 : p4 % 24 = 17 ∨ p4 % 24 = 23)
    (heq : S5_167_449 * (p4 * p4 + p4 + 1) * (p5 * p5 + p5 + 1) =
      2 * (N5_167_449 * (p4 * p4) * (p5 * p5)) + 1) : False := by
  have hp4_le : p4 ≤ 107960 :=
    checkP4UpperBound_sound h45 heq hub
  set m := p4 / 24
  have hm_lo : 18 ≤ m := by omega
  have hm_hi : m ≤ 4498 := by omega
  have hm_24 : 24 * m + 17 ≤ 107960 := by omega
  have hmod_m : p4 = 24 * m + 17 ∨ p4 = 24 * m + 23 := by omega
  have hstep : checkP4Mod24Step N5_167_449 S5_167_449 449 107960 m = true := by
    by_cases h0 : m < 530
    · exact checkP4Tree_sound 9 18 hc0 m hm_lo (by omega) hm_24
    · by_cases h1 : m < 1042
      · exact checkP4Tree_sound 9 530 hc1 m (by omega) (by omega) hm_24
      · by_cases h2 : m < 1554
        · exact checkP4Tree_sound 9 1042 hc2 m (by omega) (by omega) hm_24
        · by_cases h3 : m < 2066
          · exact checkP4Tree_sound 9 1554 hc3 m (by omega) (by omega) hm_24
          · by_cases h4 : m < 2578
            · exact checkP4Tree_sound 9 2066 hc4 m (by omega) (by omega) hm_24
            · by_cases h5 : m < 3090
              · exact checkP4Tree_sound 9 2578 hc5 m (by omega) (by omega) hm_24
              · by_cases h6 : m < 3602
                · exact checkP4Tree_sound 9 3090 hc6 m (by omega) (by omega) hm_24
                · by_cases h7 : m < 4114
                  · exact checkP4Tree_sound 9 3602 hc7 m (by omega) (by omega) hm_24
                  · exact checkP4Tree_sound 9 4114 hc8 m (by omega) (by omega) hm_24
  have hval : checkP4Val N5_167_449 S5_167_449 p4 = true :=
    checkP4Mod24Step_sound hstep hp4_gt hp4_le hmod_m
  unfold checkP4Val at hval
  simp only [nat_mul_eq, nat_add_eq] at hval
  have hN6_pos : 1 ≤ N5_167_449 * (p4 * p4) := by
    have : 1 ≤ N5_167_449 := by decide
    nlinarith
  have hS6_ge2 : 2 ≤ S5_167_449 * (p4 * p4 + p4 + 1) := by
    have : 2 ≤ S5_167_449 := by decide
    nlinarith
  have heq' : (S5_167_449 * (p4 * p4 + p4 + 1)) * (p5 * p5 + p5 + 1) =
      2 * ((N5_167_449 * (p4 * p4)) * (p5 * p5)) + 1 := by
    linarith
  exact checkQuadNoRoot_sound hN6_pos hS6_ge2 (by omega) heq' hval

lemma other_pair_refuted {p2 p3 p4 p5 hi : ℕ}
    (hother : checkPairsList otherPairs = true)
    (hmem : (p2, p3, hi) ∈ otherPairs)
    (hp2 : 1 ≤ p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hmod4 : p4 % 24 = 17 ∨ p4 % 24 = 23)
    (heq : S3 * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) * (p4 * p4 + p4 + 1) *
        (p5 * p5 + p5 + 1) =
      2 * (N3 * (p2 * p2) * (p3 * p3) * (p4 * p4) * (p5 * p5)) + 1) : False := by
  have hfull := checkPairsList_sound otherPairs hother (p2, p3, hi) hmem
  unfold checkPairFull at hfull
  simp only [nat_mul_eq, nat_add_eq, nat_div_eq, Bool.and_eq_true, Nat.blt_eq] at hfull
  obtain ⟨⟨hspan, hub⟩, htree⟩ := hfull
  set N5 := N3 * (p2 * p2) * (p3 * p3)
  set S5 := S3 * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1)
  have hp4_le : p4 ≤ hi := checkP4UpperBound_sound h45 heq hub
  set m := p4 / 24
  have hm_lo : p3 / 24 ≤ m := by omega
  have hm_hi : m < p3 / 24 + 2 ^ 10 := by omega
  have hm_24 : 24 * m + 17 ≤ hi := by omega
  have hmod_m : p4 = 24 * m + 17 ∨ p4 = 24 * m + 23 := by omega
  have hstep := checkP4Tree_sound 10 (p3 / 24) htree m hm_lo hm_hi hm_24
  have hval := checkP4Mod24Step_sound hstep h34 hp4_le hmod_m
  unfold checkP4Val at hval
  simp only [nat_mul_eq, nat_add_eq] at hval
  have hN3_pos : 0 < N3 := by decide
  have hS3_ge2 : 2 ≤ S3 := by decide
  have hN5_pos : 0 < N5 :=
    Nat.mul_pos (Nat.mul_pos hN3_pos (Nat.mul_pos (by omega) (by omega)))
      (Nat.mul_pos (by omega) (by omega))
  have hS5_ge2 : 2 ≤ S5 := by
    have h1 : 1 ≤ p2 * p2 + p2 + 1 := by omega
    have h2 : 1 ≤ p3 * p3 + p3 + 1 := by omega
    calc 2 ≤ S3 := hS3_ge2
      _ = S3 * 1 * 1 := by ring
      _ ≤ S3 * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) := by gcongr
  have hN6_pos : 1 ≤ N5 * (p4 * p4) :=
    Nat.mul_pos hN5_pos (Nat.mul_pos (by omega) (by omega))
  have hS6_ge2 : 2 ≤ S5 * (p4 * p4 + p4 + 1) := by
    have h3 : 1 ≤ p4 * p4 + p4 + 1 := by omega
    calc 2 ≤ S5 := hS5_ge2
      _ = S5 * 1 := by ring
      _ ≤ S5 * (p4 * p4 + p4 + 1) := Nat.mul_le_mul_left S5 h3
  have heq' : (S5 * (p4 * p4 + p4 + 1)) * (p5 * p5 + p5 + 1) =
      2 * ((N5 * (p4 * p4)) * (p5 * p5)) + 1 := heq
  exact checkQuadNoRoot_sound hN6_pos hS6_ge2 (by omega) heq' hval

/-- Exact factorization and divisor-sum identity for a 7-prime quasiperfect number
    with `N = 3^4 * 5^6 * 17^2 * p_2^2 * p_3^2 * p_4^2 * p_5^2`. -/
lemma div15_omega20_exact_decomp {N p2 p3 p4 p5 : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hset : N.primeFactors = {3, 5, 17, p2, p3, p4, p5})
    (h17_2 : 17 < p2) (h23 : p2 < p3) (h34 : p3 < p4) (h45 : p4 < p5)
    (hv3 : N.factorization 3 = 4) (hv5 : N.factorization 5 = 6)
    (hv17 : N.factorization 17 = 2) (hv2 : N.factorization p2 = 2)
    (hv3' : N.factorization p3 = 2) (hv4 : N.factorization p4 = 2)
    (hv5' : N.factorization p5 = 2) :
    N = N3 * (p2 * p2) * (p3 * p3) * (p4 * p4) * (p5 * p5) ∧
    sigma N = S3 * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) *
      (p4 * p4 + p4 + 1) * (p5 * p5 + p5 + 1) := by
  have hp2 : p2.Prime := Nat.prime_of_mem_primeFactors (by rw [hset]; simp)
  have hp3 : p3.Prime := Nat.prime_of_mem_primeFactors (by rw [hset]; simp)
  have hp4 : p4.Prime := Nat.prime_of_mem_primeFactors (by rw [hset]; simp)
  have hp5 : p5.Prime := Nat.prime_of_mem_primeFactors (by rw [hset]; simp)
  have hN_prod : N = ∏ p ∈ N.primeFactors, p ^ (N.factorization p) :=
    (Nat.prod_factorization_pow_eq_self h_qpn.1.ne').symm
  have hN_eq : N = 3 ^ 4 * 5 ^ 6 * 17 ^ 2 * p2 ^ 2 * p3 ^ 2 * p4 ^ 2 * p5 ^ 2 := by
    rw [hN_prod, hset]
    rw [Finset.prod_insert (by simp; omega),
        Finset.prod_insert (by simp; omega),
        Finset.prod_insert (by simp; omega),
        Finset.prod_insert (by simp; omega),
        Finset.prod_insert (by simp; omega),
        Finset.prod_insert (by simp; omega),
        Finset.prod_singleton,
        hv3, hv5, hv17, hv2, hv3', hv4, hv5']
    ring
  have hN_eq' : N = N3 * (p2 * p2) * (p3 * p3) * (p4 * p4) * (p5 * p5) := by
    rw [hN_eq]
    change 3 ^ 4 * 5 ^ 6 * 17 ^ 2 * p2 ^ 2 * p3 ^ 2 * p4 ^ 2 * p5 ^ 2 =
      365765625 * (p2 * p2) * (p3 * p3) * (p4 * p4) * (p5 * p5)
    ring
  have hcop : ∀ a b : ℕ, a.Prime → b.Prime → a ≠ b → ∀ i j, Nat.Coprime (a ^ i) (b ^ j) :=
    fun a b ha hb hne i j => ((Nat.coprime_primes ha hb).mpr hne).pow i j
  have hcop_all :
      sigma (3 ^ 4 * 5 ^ 6 * 17 ^ 2 * p2 ^ 2 * p3 ^ 2 * p4 ^ 2 * p5 ^ 2) =
        sigma (3 ^ 4) * sigma (5 ^ 6) * sigma (17 ^ 2) *
          sigma (p2 ^ 2) * sigma (p3 ^ 2) * sigma (p4 ^ 2) * sigma (p5 ^ 2) := by
    have h3p : Nat.Prime 3 := by decide
    have h5p : Nat.Prime 5 := by decide
    have h17p : Nat.Prime 17 := by decide
    have hmul : ∀ a b : ℕ, Nat.Coprime a b → sigma (a * b) = sigma a * sigma b :=
      fun a b hc => Nat.Coprime.sum_divisors_mul hc
    rw [hmul _ (p5 ^ 2) (by
          refine Nat.Coprime.mul_left ?_ (hcop _ _ hp4 hp5 (by omega) 2 2)
          refine Nat.Coprime.mul_left ?_ (hcop _ _ hp3 hp5 (by omega) 2 2)
          refine Nat.Coprime.mul_left ?_ (hcop _ _ hp2 hp5 (by omega) 2 2)
          refine Nat.Coprime.mul_left ?_ (hcop _ _ h17p hp5 (by omega) 2 2)
          refine Nat.Coprime.mul_left (hcop _ _ h3p hp5 (by omega) 4 2)
            (hcop _ _ h5p hp5 (by omega) 6 2)),
        hmul _ (p4 ^ 2) (by
          refine Nat.Coprime.mul_left ?_ (hcop _ _ hp3 hp4 (by omega) 2 2)
          refine Nat.Coprime.mul_left ?_ (hcop _ _ hp2 hp4 (by omega) 2 2)
          refine Nat.Coprime.mul_left ?_ (hcop _ _ h17p hp4 (by omega) 2 2)
          refine Nat.Coprime.mul_left (hcop _ _ h3p hp4 (by omega) 4 2)
            (hcop _ _ h5p hp4 (by omega) 6 2)),
        hmul _ (p3 ^ 2) (by
          refine Nat.Coprime.mul_left ?_ (hcop _ _ hp2 hp3 (by omega) 2 2)
          refine Nat.Coprime.mul_left ?_ (hcop _ _ h17p hp3 (by omega) 2 2)
          refine Nat.Coprime.mul_left (hcop _ _ h3p hp3 (by omega) 4 2)
            (hcop _ _ h5p hp3 (by omega) 6 2)),
        hmul _ (p2 ^ 2) (by
          refine Nat.Coprime.mul_left ?_ (hcop _ _ h17p hp2 (by omega) 2 2)
          refine Nat.Coprime.mul_left (hcop _ _ h3p hp2 (by omega) 4 2)
            (hcop _ _ h5p hp2 (by omega) 6 2)),
        hmul _ (17 ^ 2) (by
          exact Nat.Coprime.mul_left (hcop _ _ h3p h17p (by decide) 4 2)
            (hcop _ _ h5p h17p (by decide) 6 2)),
        hmul (3 ^ 4) (5 ^ 6) (hcop _ _ h3p h5p (by decide) 4 6)]
  have hsig_eq :
      sigma N = S3 * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) *
        (p4 * p4 + p4 + 1) * (p5 * p5 + p5 + 1) := by
    rw [hN_eq, hcop_all, sigma_3_pow_4, sigma_5_pow_6, sigma_17_pow_2,
        sigma_prime_sq hp2, sigma_prime_sq hp3, sigma_prime_sq hp4, sigma_prime_sq hp5]
    change 121 * 19531 * 307 * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) *
        (p4 * p4 + p4 + 1) * (p5 * p5 + p5 + 1) =
      725518057 * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) *
        (p4 * p4 + p4 + 1) * (p5 * p5 + p5 + 1)
    ring
  exact ⟨hN_eq', hsig_eq⟩

end UALBF.QPN.Div15Omega20
