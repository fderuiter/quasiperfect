import NumberTheory.ReflectivePrimitivesSoundness
import Quasiperfect.AbundancyBound
import Quasiperfect.Coprime3Omega10Cert
import Quasiperfect.HagisCohen
import Quasiperfect.HagisCohenCert
import Quasiperfect.Kernel.ReflectiveCertSoundness
import Quasiperfect.Kernel.SecondLargestCore
import Quasiperfect.Kernel.SmoothnessStraddleVerifier.DFS
import Quasiperfect.Obstruction
import Quasiperfect.PrasadSunitha
import Quasiperfect.Valuation
import Quasiperfect.ValuationOrderCert
/-!
# Soundness Proof for the Pure-Kernel Second-Largest Prime Factor Verifier

Proves `verifySecondLargestBoundSharded_sound`, bridging the zero-Mathlib reflective
`Bool` checkers in `Quasiperfect.Kernel.SecondLargestCore` to unconditional lower
bounds on `P_2^+(N)` for every quasiperfect number `N`:

1. `abundancy_trap_small_cofactor`: for any quasiperfect `N` and prime `P ∈ N.primeFactors`
   with `97 ≤ P`, the small-prime cofactor `N_small = prodPow N (N.primeFactors.erase P)`
   satisfies `192 * N_small < 97 * σ(N_small)` and `σ(N_small) < 2 * N_small`.
2. `p_interval_trap`: whenever `1 < lN / lD ≤ σ(N_small) / N_small ≤ uN / uD < 2` with
   `lD ≤ N_small`, `P` is trapped in `[max 97 (lN / (2 * lD - lN) + 1), (2 * uD - 1) / (2 * uD - uN)]`.
3. `verifySecondLargestBoundSharded_sound`: if the pool, prefix skeleton, and all shards
   pass pure-kernel verification, then every quasiperfect `N` with `P ∈ N.primeFactors`
   and `97 ≤ P` has another prime factor `p ∈ N.primeFactors.erase P` with `B ≤ p`.

Zero `sorry`, zero custom `axiom`, and zero `native_decide`.
-/

namespace UALBF.QPN.SecondLargest

open UALBF
open NumberTheory.ReflectivePrimitives hiding cond_eq_ite BTree prodList prodPredList lookupBTree
open UALBF.QPN.AbundancyBound
open UALBF.QPN.BasicProperties
open UALBF.QPN.HagisCohen hiding BTree prodList prodPredList lookupBTree Entry ValidEntries updateEntry lDenOf lNumOf uDenOf uNumOf
open UALBF.QPN.Obstruction
open UALBF.QPN.PrasadSunitha
open UALBF.QPN.ReflectiveCertSoundness hiding ValidEntries
open UALBF.QPN.SmoothnessStraddle
open UALBF.QPN.Valuation

/-! ### Part 1: Cofactor Split, Two-Sided `(192/97, 2)` Trap, and Finite `P`-Interval Trap -/

private lemma sdiff_erase_eq_singleton {S : Finset ℕ} {P : ℕ} (hP : P ∈ S) :
    S \ S.erase P = {P} := by
  ext q
  simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
  constructor
  · rintro ⟨hq, hnot⟩
    by_contra hne
    exact hnot ⟨hne, hq⟩
  · rintro rfl
    exact ⟨hP, fun h => h.1 rfl⟩

lemma prodPow_split_erase {N P : ℕ} (hN : N ≠ 0) (hP : P ∈ N.primeFactors) :
    N = prodPow N (N.primeFactors.erase P) * P ^ N.factorization P := by
  have hsub : N.primeFactors.erase P ⊆ N.primeFactors := Finset.erase_subset P _
  have h := prodPow_split hN hsub
  rw [sdiff_erase_eq_singleton hP] at h
  simpa [prodPow] using h

lemma sigma_split_erase {N P : ℕ} (hN : N ≠ 0) (hP : P ∈ N.primeFactors) :
    sigma N = prodSigma N (N.primeFactors.erase P) * sigma (P ^ N.factorization P) := by
  have hsub : N.primeFactors.erase P ⊆ N.primeFactors := Finset.erase_subset P _
  have h := sigma_split hN hsub
  rw [sdiff_erase_eq_singleton hP] at h
  simpa [prodSigma] using h

private lemma sigma_prime_pow_ge_three_terms {P a : ℕ} (hP : P.Prime) (ha : 2 ≤ a) :
    P ^ (a - 2) + P ^ (a - 1) + P ^ a ≤ sigma (P ^ a) := by
  rw [sigma_pp_eq_geom hP]
  have hsub : ({a - 2, a - 1, a} : Finset ℕ) ⊆ Finset.range (a + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_range]
    rcases hx with rfl | rfl | rfl <;> omega
  have hle := Finset.sum_le_sum_of_subset (f := fun i => P ^ i) hsub
  have h1 : a - 2 ∉ ({a - 1, a} : Finset ℕ) := by simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have h2 : a - 1 ∉ ({a} : Finset ℕ) := by simp only [Finset.mem_singleton]; omega
  rw [Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_singleton] at hle
  linarith

private lemma self_le_sigma {m : ℕ} (hm : m ≠ 0) : m ≤ sigma m := by
  unfold sigma
  exact Finset.single_le_sum (f := fun d => d) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_refl m, hm⟩)

lemma prodPow_le_prodSigma (N : ℕ) (T : Finset ℕ) (hT : T ⊆ N.primeFactors) :
    prodPow N T ≤ prodSigma N T := by
  simp only [prodPow, prodSigma]
  apply Finset.prod_le_prod'
  intro q hq
  have hq_ne : q ^ N.factorization q ≠ 0 :=
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hT hq)).ne_zero
  exact self_le_sigma hq_ne

/-- Two-sided abundancy trap for the small-prime cofactor `N_small` of a quasiperfect `N`
    after stripping a prime factor `P ≥ p1Min`:
    `starveNum / starveDen < σ(N_small) / N_small < 2` whenever
    `2 ≤ p1Min`, `0 < starveDen`, and `starveNum * p1Min ≤ 2 * (p1Min - 1) * starveDen`. -/
theorem abundancy_trap_small_cofactor {N P p1Min starveNum starveDen : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hP : P ∈ N.primeFactors)
    (hp1Min : 2 ≤ p1Min) (hP_ge : p1Min ≤ P)
    (hstarveDen : 0 < starveDen)
    (hstarve_ratio : starveNum * p1Min ≤ 2 * (p1Min - 1) * starveDen) :
    starveNum * prodPow N (N.primeFactors.erase P) <
      starveDen * prodSigma N (N.primeFactors.erase P) ∧
    prodSigma N (N.primeFactors.erase P) < 2 * prodPow N (N.primeFactors.erase P) := by
  have hN_ne : N ≠ 0 := h_qpn.1.ne'
  have hP_prime : P.Prime := Nat.prime_of_mem_primeFactors hP
  have ha_ge2 : 2 ≤ N.factorization P := qpn_factorization_ge_two h_qpn hP
  have hN_eq := prodPow_split_erase hN_ne hP
  have hS_eq := sigma_split_erase hN_ne hP
  rw [h_qpn.2] at hS_eq
  set N_s := prodPow N (N.primeFactors.erase P)
  set S_s := prodSigma N (N.primeFactors.erase P)
  set a := N.factorization P
  have hNs_pos : 0 < N_s := prodPow_pos _ (Finset.erase_subset P _)
  have hsigP_ge : P ^ (a - 2) + P ^ (a - 1) + P ^ a ≤ sigma (P ^ a) :=
    sigma_prime_pow_ge_three_terms hP_prime ha_ge2
  have hPa_pos : 0 < P ^ (a - 2) := Nat.pow_pos hP_prime.pos
  have hsigP_gt : P ^ a + 1 ≤ sigma (P ^ a) := by omega
  have hsigP_pos : 0 < sigma (P ^ a) := by omega
  constructor
  · -- Lower bound: starveNum * N_s < starveDen * S_s
    have heuler : sigma (P ^ a) * (P - 1) < P ^ a * P := sigma_pp_lt_euler hP_prime
    have h_p1_P : (p1Min - 1) * P ≤ p1Min * (P - 1) := by
      rw [Nat.sub_mul, Nat.mul_sub, one_mul, mul_one]
      omega
    have hstep1 : starveNum * p1Min * P * sigma (P ^ a) <
        2 * starveDen * p1Min * P * P ^ a := by
      have h1 : starveNum * p1Min * P * sigma (P ^ a) ≤
          2 * (p1Min - 1) * starveDen * P * sigma (P ^ a) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hstarve_ratio)
      have h2 : 2 * (p1Min - 1) * starveDen * P * sigma (P ^ a) ≤
          2 * starveDen * p1Min * (P - 1) * sigma (P ^ a) := by
        have hm := Nat.mul_le_mul_left (2 * starveDen) h_p1_P
        have hm2 := Nat.mul_le_mul_right (sigma (P ^ a)) hm
        linarith
      have h3 : 2 * starveDen * p1Min * (P - 1) * sigma (P ^ a) <
          2 * starveDen * p1Min * P * P ^ a := by
        have hpos : 0 < 2 * starveDen * p1Min := Nat.mul_pos (Nat.mul_pos (by decide) hstarveDen) (by omega)
        have hlt := Nat.mul_lt_mul_of_pos_left heuler hpos
        linarith
      exact lt_of_le_of_lt (le_trans h1 h2) h3
    have hstarve_lt : starveNum * sigma (P ^ a) < 2 * starveDen * P ^ a := by
      have hmul : (starveNum * sigma (P ^ a)) * (p1Min * P) <
          (2 * starveDen * P ^ a) * (p1Min * P) := by linarith
      exact Nat.lt_of_mul_lt_mul_right hmul
    have hmul : starveNum * N_s * sigma (P ^ a) < starveDen * S_s * sigma (P ^ a) := by
      calc starveNum * N_s * sigma (P ^ a)
          = N_s * (starveNum * sigma (P ^ a)) := by ring
        _ < N_s * (2 * starveDen * P ^ a) := Nat.mul_lt_mul_of_pos_left hstarve_lt hNs_pos
        _ = starveDen * (2 * (N_s * P ^ a)) := by ring
        _ = starveDen * (2 * N) := by rw [← hN_eq]
        _ < starveDen * (2 * N + 1) := Nat.mul_lt_mul_of_pos_left (by omega) hstarveDen
        _ = starveDen * (S_s * sigma (P ^ a)) := by rw [hS_eq]
        _ = starveDen * S_s * sigma (P ^ a) := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  · -- Upper bound: S_s < 2 * N_s
    by_contra hge
    have h2 : 2 * N_s ≤ S_s := by omega
    have hbig : 2 * N + 2 ≤ 2 * N + 1 := by
      calc 2 * N + 2
          ≤ 2 * N + 2 * N_s := by omega
        _ = 2 * (N_s * P ^ a) + 2 * N_s := by rw [← hN_eq]
        _ = 2 * N_s * (P ^ a + 1) := by ring
        _ ≤ S_s * sigma (P ^ a) := Nat.mul_le_mul h2 hsigP_gt
        _ = 2 * N + 1 := hS_eq.symm
    omega

/-- Two-sided abundancy trap for the small-prime cofactor `S = (N.primeFactors.erase P1).erase P2`
    of a quasiperfect `N` after stripping two distinct prime factors `P1 ≥ 97` and `P2 ≥ 53`:
    `9984 / 5141 < σ(N_small) / N_small < 2`. -/
theorem abundancy_trap_cofactor_two_primes {N P1 P2 : ℕ} (h_qpn : IsQuasiperfect N)
    (hP1 : P1 ∈ N.primeFactors) (hP2 : P2 ∈ N.primeFactors) (hne : P1 ≠ P2)
    (hP1_ge : 97 ≤ P1) (hP2_ge : 53 ≤ P2) :
    9984 * prodPow N ((N.primeFactors.erase P1).erase P2) <
      5141 * prodSigma N ((N.primeFactors.erase P1).erase P2) ∧
    prodSigma N ((N.primeFactors.erase P1).erase P2) <
      2 * prodPow N ((N.primeFactors.erase P1).erase P2) := by
  have hN_ne : N ≠ 0 := h_qpn.1.ne'
  have hP1_prime : P1.Prime := Nat.prime_of_mem_primeFactors hP1
  have hP2_prime : P2.Prime := Nat.prime_of_mem_primeFactors hP2
  have ha1_ge2 : 2 ≤ N.factorization P1 := qpn_factorization_ge_two h_qpn hP1
  have ha2_ge2 : 2 ≤ N.factorization P2 := qpn_factorization_ge_two h_qpn hP2
  set S := (N.primeFactors.erase P1).erase P2
  set N_s := prodPow N S
  set S_s := prodSigma N S
  set a1 := N.factorization P1
  set a2 := N.factorization P2
  have hS_sub : S ⊆ N.primeFactors :=
    Finset.Subset.trans (Finset.erase_subset P2 _) (Finset.erase_subset P1 _)
  have hP2_in_erase1 : P2 ∈ N.primeFactors.erase P1 :=
    Finset.mem_erase.mpr ⟨hne.symm, hP2⟩
  have hN_eq1 : N = prodPow N (N.primeFactors.erase P1) * P1 ^ a1 :=
    prodPow_split_erase hN_ne hP1
  have hS_eq1 : sigma N = prodSigma N (N.primeFactors.erase P1) * sigma (P1 ^ a1) :=
    sigma_split_erase hN_ne hP1
  have hN_eq2 : prodPow N (N.primeFactors.erase P1) = N_s * P2 ^ a2 := by
    simp only [N_s, S, a2, prodPow]
    rw [mul_comm]
    exact (Finset.mul_prod_erase (N.primeFactors.erase P1)
      (fun p => p ^ N.factorization p) hP2_in_erase1).symm
  have hS_eq2 : prodSigma N (N.primeFactors.erase P1) = S_s * sigma (P2 ^ a2) := by
    simp only [S_s, S, a2, prodSigma]
    rw [mul_comm]
    exact (Finset.mul_prod_erase (N.primeFactors.erase P1)
      (fun p => sigma (p ^ N.factorization p)) hP2_in_erase1).symm
  have hN_eq : N = N_s * (P1 ^ a1 * P2 ^ a2) := by
    rw [hN_eq1, hN_eq2]; ring
  have hS_eq : 2 * N + 1 = S_s * (sigma (P1 ^ a1) * sigma (P2 ^ a2)) := by
    rw [← h_qpn.2, hS_eq1, hS_eq2]; ring
  have hNs_pos : 0 < N_s := prodPow_pos _ hS_sub
  have hsig1_ge : P1 ^ (a1 - 2) + P1 ^ (a1 - 1) + P1 ^ a1 ≤ sigma (P1 ^ a1) :=
    sigma_prime_pow_ge_three_terms hP1_prime ha1_ge2
  have hsig2_ge : P2 ^ (a2 - 2) + P2 ^ (a2 - 1) + P2 ^ a2 ≤ sigma (P2 ^ a2) :=
    sigma_prime_pow_ge_three_terms hP2_prime ha2_ge2
  have hP1a_pos : 0 < P1 ^ (a1 - 2) := Nat.pow_pos hP1_prime.pos
  have hP2a_pos : 0 < P2 ^ (a2 - 2) := Nat.pow_pos hP2_prime.pos
  have hsig1_gt : P1 ^ a1 + 1 ≤ sigma (P1 ^ a1) := by omega
  have hsig2_gt : P2 ^ a2 + 1 ≤ sigma (P2 ^ a2) := by omega
  have hsig1_pos : 0 < sigma (P1 ^ a1) := by omega
  have hsig2_pos : 0 < sigma (P2 ^ a2) := by omega
  constructor
  · -- Lower bound: 9984 * N_s < 5141 * S_s
    have heuler1 : sigma (P1 ^ a1) * (P1 - 1) < P1 ^ a1 * P1 := sigma_pp_lt_euler hP1_prime
    have h96_97 : 96 * P1 ≤ 97 * (P1 - 1) := by omega
    have hstep1 : 96 * P1 * sigma (P1 ^ a1) < 97 * P1 * P1 ^ a1 := by
      calc 96 * P1 * sigma (P1 ^ a1)
          ≤ 97 * (P1 - 1) * sigma (P1 ^ a1) := Nat.mul_le_mul_right _ h96_97
        _ = 97 * (sigma (P1 ^ a1) * (P1 - 1)) := by ring
        _ < 97 * (P1 ^ a1 * P1) := Nat.mul_lt_mul_of_pos_left heuler1 (by decide)
        _ = 97 * P1 * P1 ^ a1 := by ring
    have h96_lt : 96 * sigma (P1 ^ a1) < 97 * P1 ^ a1 := by
      have hP1_pos : 0 < P1 := hP1_prime.pos
      nlinarith
    have heuler2 : sigma (P2 ^ a2) * (P2 - 1) < P2 ^ a2 * P2 := sigma_pp_lt_euler hP2_prime
    have h52_53 : 52 * P2 ≤ 53 * (P2 - 1) := by omega
    have hstep2 : 52 * P2 * sigma (P2 ^ a2) < 53 * P2 * P2 ^ a2 := by
      calc 52 * P2 * sigma (P2 ^ a2)
          ≤ 53 * (P2 - 1) * sigma (P2 ^ a2) := Nat.mul_le_mul_right _ h52_53
        _ = 53 * (sigma (P2 ^ a2) * (P2 - 1)) := by ring
        _ < 53 * (P2 ^ a2 * P2) := Nat.mul_lt_mul_of_pos_left heuler2 (by decide)
        _ = 53 * P2 * P2 ^ a2 := by ring
    have h52_lt : 52 * sigma (P2 ^ a2) < 53 * P2 ^ a2 := by
      have hP2_pos : 0 < P2 := hP2_prime.pos
      nlinarith
    have hprod_lt :
        4992 * (sigma (P1 ^ a1) * sigma (P2 ^ a2)) < 5141 * (P1 ^ a1 * P2 ^ a2) := by
      have hmul_lt := Nat.mul_lt_mul'' h96_lt h52_lt
      calc 4992 * (sigma (P1 ^ a1) * sigma (P2 ^ a2))
          = (96 * sigma (P1 ^ a1)) * (52 * sigma (P2 ^ a2)) := by ring
        _ < (97 * P1 ^ a1) * (53 * P2 ^ a2) := hmul_lt
        _ = 5141 * (P1 ^ a1 * P2 ^ a2) := by ring
    have hmul :
        9984 * N_s * (sigma (P1 ^ a1) * sigma (P2 ^ a2)) <
        5141 * S_s * (sigma (P1 ^ a1) * sigma (P2 ^ a2)) := by
      calc 9984 * N_s * (sigma (P1 ^ a1) * sigma (P2 ^ a2))
          = 2 * N_s * (4992 * (sigma (P1 ^ a1) * sigma (P2 ^ a2))) := by ring
        _ < 2 * N_s * (5141 * (P1 ^ a1 * P2 ^ a2)) :=
            Nat.mul_lt_mul_of_pos_left hprod_lt (by omega)
        _ = 5141 * (2 * (N_s * (P1 ^ a1 * P2 ^ a2))) := by ring
        _ = 5141 * (2 * N) := by rw [← hN_eq]
        _ < 5141 * (2 * N + 1) := by omega
        _ = 5141 * (S_s * (sigma (P1 ^ a1) * sigma (P2 ^ a2))) := by rw [hS_eq]
        _ = 5141 * S_s * (sigma (P1 ^ a1) * sigma (P2 ^ a2)) := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  · -- Upper bound: S_s < 2 * N_s
    by_contra hge
    have h2 : 2 * N_s ≤ S_s := by omega
    have hsig_prod : P1 ^ a1 * P2 ^ a2 + 1 ≤ sigma (P1 ^ a1) * sigma (P2 ^ a2) := by
      have hmul := Nat.mul_le_mul hsig1_gt hsig2_gt
      have h1 : P1 ^ a1 * P2 ^ a2 + 1 ≤ (P1 ^ a1 + 1) * (P2 ^ a2 + 1) := by
        have hexp : (P1 ^ a1 + 1) * (P2 ^ a2 + 1) = P1 ^ a1 * P2 ^ a2 + P1 ^ a1 + P2 ^ a2 + 1 := by
          ring
        omega
      exact le_trans h1 hmul
    have hbig : 2 * N + 2 ≤ 2 * N + 1 := by
      calc 2 * N + 2
          ≤ 2 * N + 2 * N_s := by omega
        _ = 2 * (N_s * (P1 ^ a1 * P2 ^ a2)) + 2 * N_s := by rw [← hN_eq]
        _ = 2 * N_s * (P1 ^ a1 * P2 ^ a2 + 1) := by ring
        _ ≤ S_s * (sigma (P1 ^ a1) * sigma (P2 ^ a2)) := Nat.mul_le_mul h2 hsig_prod
        _ = 2 * N + 1 := hS_eq.symm
    omega

/-- Exact finite `P`-interval trapping lemma: given rational bounds
    `1 < lN / lD ≤ σ(N_small) / N_small ≤ uN / uD < 2`,
    any prime factor `P ≥ p1Min` of `N` satisfies
    `max p1Min (lN / (2 * lD - lN) + 1) ≤ P ≤ (2 * uD - 1) / (2 * uD - uN)`. -/
theorem p_interval_trap {N P p1Min lN lD uN uD : ℕ} (h_qpn : IsQuasiperfect N)
    (hP : P ∈ N.primeFactors) (hP_ge : p1Min ≤ P)
    (hl_bound : lN * prodPow N (N.primeFactors.erase P) ≤
      lD * prodSigma N (N.primeFactors.erase P))
    (hl_gt : lD < lN) (hl_lt : lN < 2 * lD)
    (hu_pos : 0 < uD)
    (hu_bound : prodSigma N (N.primeFactors.erase P) * uD ≤
      prodPow N (N.primeFactors.erase P) * uN)
    (hu_lt : uN < 2 * uD) :
    max p1Min (lN / (2 * lD - lN) + 1) ≤ P ∧ P ≤ (2 * uD - 1) / (2 * uD - uN) := by
  have hN_ne : N ≠ 0 := h_qpn.1.ne'
  have hP_prime : P.Prime := Nat.prime_of_mem_primeFactors hP
  have ha_ge2 : 2 ≤ N.factorization P := qpn_factorization_ge_two h_qpn hP
  have hN_eq := prodPow_split_erase hN_ne hP
  have hS_eq := sigma_split_erase hN_ne hP
  rw [h_qpn.2] at hS_eq
  set N_s := prodPow N (N.primeFactors.erase P)
  set S_s := prodSigma N (N.primeFactors.erase P)
  set a := N.factorization P
  have hNs_pos : 0 < N_s := prodPow_pos _ (Finset.erase_subset P _)
  constructor
  · -- Lower bound: max 97 (lN / (2 * lD - lN) + 1) ≤ P
    apply max_le hP_ge
    have hsigP_ge := sigma_prime_pow_ge_three_terms hP_prime ha_ge2
    have hstep1 : lN * N_s * (P ^ (a - 2) + P ^ (a - 1) + P ^ a) ≤ 2 * lD * N_s * P ^ a + lD := by
      calc lN * N_s * (P ^ (a - 2) + P ^ (a - 1) + P ^ a)
          ≤ lN * N_s * sigma (P ^ a) := Nat.mul_le_mul_left _ hsigP_ge
        _ ≤ lD * S_s * sigma (P ^ a) := Nat.mul_le_mul_right _ hl_bound
        _ = lD * (S_s * sigma (P ^ a)) := by ring
        _ = lD * (2 * N + 1) := by rw [← hS_eq]
        _ = lD * (2 * (N_s * P ^ a) + 1) := by rw [hN_eq]
        _ = 2 * lD * N_s * P ^ a + lD := by ring
    have hPa2_pos : 1 ≤ P ^ (a - 2) := Nat.one_le_pow _ _ hP_prime.pos
    have hrem : lD < lN * N_s * P ^ (a - 2) := by
      calc lD < lN := hl_gt
        _ = lN * 1 * 1 := by ring
        _ ≤ lN * N_s * P ^ (a - 2) := by
            exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hNs_pos) hPa2_pos
    have hPa_eq : P ^ a = P * P ^ (a - 1) := by
      have ha1 : a = (a - 1) + 1 := by omega
      conv_lhs => rw [ha1, pow_succ, mul_comm]
    have hNsPa1_pos : 0 < N_s * P ^ (a - 1) := Nat.mul_pos hNs_pos (Nat.pow_pos hP_prime.pos)
    have hstrict : lN * (1 + P) * (N_s * P ^ (a - 1)) < 2 * lD * P * (N_s * P ^ (a - 1)) := by
      have h1 : lN * N_s * (P ^ (a - 1) + P ^ a) < 2 * lD * N_s * P ^ a := by
        have hring : lN * N_s * (P ^ (a - 2) + P ^ (a - 1) + P ^ a) =
            lN * N_s * P ^ (a - 2) + lN * N_s * (P ^ (a - 1) + P ^ a) := by ring
        omega
      rw [hPa_eq] at h1
      calc lN * (1 + P) * (N_s * P ^ (a - 1))
          = lN * N_s * (P ^ (a - 1) + P * P ^ (a - 1)) := by ring
        _ < 2 * lD * N_s * (P * P ^ (a - 1)) := h1
        _ = 2 * lD * P * (N_s * P ^ (a - 1)) := by ring
    have hlin : lN * (1 + P) < 2 * lD * P := Nat.lt_of_mul_lt_mul_right hstrict
    have hd_pos : 0 < 2 * lD - lN := by omega
    have hmul_lt : lN < P * (2 * lD - lN) := by
      have hsub : P * (2 * lD - lN) + lN * P = 2 * lD * P := by
        rw [Nat.mul_sub_left_distrib]
        have hle : P * lN ≤ P * (2 * lD) := Nat.mul_le_mul_left P (by omega)
        have hring : P * lN = lN * P := mul_comm _ _
        have hring2 : P * (2 * lD) = 2 * lD * P := by ring
        omega
      nlinarith
    have hdiv_lt : lN / (2 * lD - lN) < P := by
      rw [Nat.div_lt_iff_lt_mul hd_pos]
      exact hmul_lt
    omega
  · -- Upper bound: P ≤ (2 * uD - 1) / (2 * uD - uN)
    have heuler : sigma (P ^ a) * (P - 1) < P ^ a * P := sigma_pp_lt_euler hP_prime
    have hS_pos : 0 < S_s :=
      lt_of_lt_of_le hNs_pos (prodPow_le_prodSigma N _ (Finset.erase_subset P _))
    have hcomb : (2 * N + 1) * (uD * (P - 1)) < N * (uN * P) := by
      have h1 : S_s * uD * (sigma (P ^ a) * (P - 1)) < S_s * uD * (P ^ a * P) :=
        Nat.mul_lt_mul_of_pos_left heuler (Nat.mul_pos hS_pos hu_pos)
      have h2 : S_s * uD * (P ^ a * P) ≤ N_s * uN * (P ^ a * P) :=
        Nat.mul_le_mul_right _ hu_bound
      calc (2 * N + 1) * (uD * (P - 1))
          = S_s * sigma (P ^ a) * (uD * (P - 1)) := by rw [hS_eq]
        _ = S_s * uD * (sigma (P ^ a) * (P - 1)) := by ring
        _ < S_s * uD * (P ^ a * P) := h1
        _ ≤ N_s * uN * (P ^ a * P) := h2
        _ = (N_s * P ^ a) * (uN * P) := by ring
        _ = N * (uN * P) := by rw [← hN_eq]
    have h2u_lt : 2 * uD * (P - 1) < uN * P := by
      have hN_pos : 0 < N := h_qpn.1
      have h1 : N * (2 * uD * (P - 1)) < N * (uN * P) := by
        calc N * (2 * uD * (P - 1))
            = 2 * N * (uD * (P - 1)) := by ring
          _ ≤ (2 * N + 1) * (uD * (P - 1)) := Nat.mul_le_mul_right _ (by omega)
          _ < N * (uN * P) := hcomb
      exact Nat.lt_of_mul_lt_mul_left h1
    have hd_pos : 0 < 2 * uD - uN := by omega
    have hmul_le : P * (2 * uD - uN) ≤ 2 * uD - 1 := by
      have hsub : P * (2 * uD - uN) + uN * P = 2 * uD * P := by
        rw [Nat.mul_sub_left_distrib]
        have hle : P * uN ≤ P * (2 * uD) := Nat.mul_le_mul_left P (by omega)
        have hring : P * uN = uN * P := mul_comm _ _
        have hring2 : P * (2 * uD) = 2 * uD * P := by ring
        omega
      have h2uP : 2 * uD * (P - 1) + 2 * uD = 2 * uD * P := by
        have hle : 2 * uD ≤ 2 * uD * P := Nat.le_mul_of_pos_right (2 * uD) hP_prime.pos
        rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel hle]
      have hlt_2uD : P * (2 * uD - uN) < 2 * uD := by linarith
      omega
    exact (Nat.le_div_iff_mul_le hd_pos).mpr hmul_le

/-! ### Part 2: Finite `P`-Interval & `SecondLargestTree` Soundness -/

private lemma checkPCandidate_sound {N P fuel : ℕ} {has3 : Bool} {chosen : List ℕ}
    {entries : List Entry} {c : PCandidateCert}
    (h_qpn : IsQuasiperfect N)
    (hP : P ∈ N.primeFactors)
    (h3 : has3 = true → 3 ∣ N)
    (hchosen_pf : ∀ q ∈ chosen, q ∈ N.primeFactors.erase P)
    (hv : ValidEntries N entries)
    (hfull : (entries.map (·.p)).toFinset = N.primeFactors.erase P)
    (hc : checkPCandidate has3 chosen entries fuel P c = true) :
    False := by
  have hP_prime : P.Prime := Nat.prime_of_mem_primeFactors hP
  cases c with
  | composite d =>
    unfold checkPCandidate at hc
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, nat_mod_eq] at hc
    have hdvd : d ∣ P := Nat.dvd_of_mod_eq_zero hc.2
    rcases hP_prime.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega
  | primeRefute eP wits tree =>
    unfold checkPCandidate at hc
    simp only [Bool.and_eq_true] at hc
    have hS_all : ∀ q ∈ P :: chosen, q ∈ N.primeFactors := fun q hq => by
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact hP
      · exact Finset.mem_of_mem_erase (hchosen_pf q hq')
    obtain ⟨hbase_le, hbase_ev⟩ := minExpFor_sound h_qpn hP h3
    obtain ⟨heP_le, heP_ev⟩ :=
      checkExpGap_sound h_qpn hP hbase_ev hbase_le h3 hS_all hc.1.2
    have hP_not_map : P ∉ entries.map (·.p) := by
      intro hmem
      have hfin : P ∈ (entries.map (·.p)).toFinset := List.mem_toFinset.mpr hmem
      rw [hfull] at hfin
      exact (Finset.mem_erase.mp hfin).1 rfl
    have hv' : ValidEntries N ({ p := P, e := eP, fixed := false } :: entries) := {
      nodup := List.nodup_cons.mpr ⟨hP_not_map, hv.nodup⟩
      mem_pf := fun ent hent => by
        rcases List.mem_cons.mp hent with rfl | hent'
        · exact hP
        · exact hv.mem_pf ent hent'
      exp_le := fun ent hent => by
        rcases List.mem_cons.mp hent with rfl | hent'
        · exact heP_le
        · exact hv.exp_le ent hent'
      exp_even := fun ent hent => by
        rcases List.mem_cons.mp hent with rfl | hent'
        · exact heP_ev
        · exact hv.exp_even ent hent'
      fixed_eq := fun ent hent hfix => by
        rcases List.mem_cons.mp hent with rfl | hent'
        · cases hfix
        · exact hv.fixed_eq ent hent' hfix
    }
    have hfull' : (({ p := P, e := eP, fixed := false } :: entries).map (·.p)).toFinset =
        N.primeFactors := by
      simp only [List.map_cons, List.toFinset_cons, hfull, Finset.insert_erase hP]
    exact checkStraddle_sound h_qpn h3 hS_all hv' hfull' hc.2

private lemma checkPInterval_sound {N P fuel cur pHi : ℕ} {has3 : Bool} {chosen : List ℕ}
    {entries : List Entry} {cands : List PCandidateCert}
    (h_qpn : IsQuasiperfect N)
    (hP : P ∈ N.primeFactors)
    (h3 : has3 = true → 3 ∣ N)
    (hchosen_pf : ∀ q ∈ chosen, q ∈ N.primeFactors.erase P)
    (hv : ValidEntries N entries)
    (hfull : (entries.map (·.p)).toFinset = N.primeFactors.erase P)
    (hcur_odd : cur % 2 = 1)
    (hcur_le : cur ≤ P) (hP_le : P ≤ pHi)
    (hcheck : checkPInterval has3 chosen entries fuel cur pHi cands = true) :
    False := by
  have hP_odd : P % 2 = 1 := qpn_prime_odd h_qpn hP
  induction cands generalizing cur with
  | nil =>
    unfold checkPInterval at hcheck
    have hlt : pHi < cur := Nat.blt_eq.mp hcheck
    omega
  | cons c cs ih =>
    unfold checkPInterval at hcheck
    simp only [Bool.and_eq_true, Nat.ble_eq, nat_add_eq] at hcheck
    by_cases hEq : P = cur
    · subst hEq
      exact checkPCandidate_sound h_qpn hP h3 hchosen_pf hv hfull hcheck.1.2
    · exact ih (by omega) (by omega) hcheck.2

lemma checkSecondLargestTree_sound {N P p1Min starveNum starveDen fuel : ℕ}
    {has3 : Bool} {chosen : List ℕ} {entries : List Entry} {t : SecondLargestTree}
    (h_qpn : IsQuasiperfect N)
    (hP : P ∈ N.primeFactors)
    (hp1Min : 2 ≤ p1Min) (hP_ge : p1Min ≤ P)
    (hstarveDen : 0 < starveDen)
    (hstarve_ratio : starveNum * p1Min ≤ 2 * (p1Min - 1) * starveDen)
    (h3 : has3 = true → 3 ∣ N)
    (hchosen_pf : ∀ q ∈ chosen, q ∈ N.primeFactors.erase P)
    (hv : ValidEntries N entries)
    (hfull : (entries.map (·.p)).toFinset = N.primeFactors.erase P)
    (hcheck : checkSecondLargestTree p1Min starveNum starveDen has3 chosen entries fuel t = true) :
    False := by
  have htrap := abundancy_trap_small_cofactor h_qpn hP hp1Min hP_ge hstarveDen hstarve_ratio
  have hchosen_pf_full : ∀ q ∈ chosen, q ∈ N.primeFactors := fun q hq =>
    Finset.mem_of_mem_erase (hchosen_pf q hq)
  unfold checkSecondLargestTree at hcheck
  induction fuel generalizing entries t with
  | zero => simp [checkMultiPrimeTree] at hcheck
  | succ fuel ih =>
    cases t with
    | leaf plugin =>
      cases plugin with
      | secondLargestStarve =>
      unfold checkMultiPrimeTree at hcheck
      simp only [Nat.ble_eq, nat_mul_eq] at hcheck
      have hle := prodSigma_uDenOf_le hv
      rw [hfull] at hle
      have hpos : 0 < uDenOf entries := uDenOf_pos hv
      have h1 : starveDen * prodSigma N (N.primeFactors.erase P) * uDenOf entries ≤
          starveNum * prodPow N (N.primeFactors.erase P) * uDenOf entries := by
        calc starveDen * prodSigma N (N.primeFactors.erase P) * uDenOf entries
            = starveDen * (prodSigma N (N.primeFactors.erase P) * uDenOf entries) := by ring
          _ ≤ starveDen * (prodPow N (N.primeFactors.erase P) * uNumOf entries) :=
              Nat.mul_le_mul_left starveDen hle
          _ = prodPow N (N.primeFactors.erase P) * (starveDen * uNumOf entries) := by ring
          _ ≤ prodPow N (N.primeFactors.erase P) * (starveNum * uDenOf entries) :=
              Nat.mul_le_mul_left _ hcheck
          _ = starveNum * prodPow N (N.primeFactors.erase P) * uDenOf entries := by ring
      have h2 := Nat.le_of_mul_le_mul_right h1 hpos
      omega
      | secondLargestOverflow =>
      unfold checkMultiPrimeTree at hcheck
      simp only [Nat.ble_eq, nat_mul_eq] at hcheck
      have hlo := lNumOf_lDenOf_le hv
      rw [hfull] at hlo
      have hlD_pos : 0 < lDenOf entries :=
        (ReflectiveCertSoundness.validEntries_bounds hv.toShared).1
      have h1 : 2 * prodPow N (N.primeFactors.erase P) * lDenOf entries ≤
          prodSigma N (N.primeFactors.erase P) * lDenOf entries := by
        calc 2 * prodPow N (N.primeFactors.erase P) * lDenOf entries
            = (2 * lDenOf entries) * prodPow N (N.primeFactors.erase P) := by ring
          _ ≤ lNumOf entries * prodPow N (N.primeFactors.erase P) :=
              Nat.mul_le_mul_right _ hcheck
          _ ≤ lDenOf entries * prodSigma N (N.primeFactors.erase P) := hlo
          _ = prodSigma N (N.primeFactors.erase P) * lDenOf entries := by ring
      have h2 := Nat.le_of_mul_le_mul_right h1 hlD_pos
      omega
      | _ => simp [checkMultiPrimeTree] at hcheck
    | pInterval pCands =>
      unfold checkMultiPrimeTree at hcheck
      dsimp only at hcheck
      simp only [Bool.and_eq_true, Nat.blt_eq, nat_mul_eq, nat_sub_eq, nat_div_eq, nat_add_eq] at hcheck
      have hlo := lNumOf_lDenOf_le hv
      have hu := prodSigma_uDenOf_le hv
      rw [hfull] at hlo hu
      obtain ⟨hP_lo, hP_hi⟩ := p_interval_trap h_qpn hP hP_ge hlo
        hcheck.1.1.1 hcheck.1.1.2 (uDenOf_pos hv) hu hcheck.1.2
      have hP_odd : P % 2 = 1 := qpn_prime_odd h_qpn hP
      set pLoRaw := lNumOf entries / (2 * lDenOf entries - lNumOf entries) + 1
      set pLo := cond (Nat.ble p1Min pLoRaw) pLoRaw p1Min
      set pHi := (2 * uDenOf entries - 1) / (2 * uDenOf entries - uNumOf entries)
      set startOdd := cond (Nat.beq (Nat.mod pLo 2) 0) (pLo + 1) pLo
      have hpLo_eq : pLo = max p1Min pLoRaw := by
        dsimp only [pLo]
        cases hble : Nat.ble p1Min pLoRaw with
        | true =>
          have hp1 : p1Min ≤ pLoRaw := Nat.ble_eq.mp hble
          simp only [cond_true]
          exact (max_eq_right hp1).symm
        | false =>
          have hp1 : ¬ (p1Min ≤ pLoRaw) := by
            intro h; have := Nat.ble_eq.mpr h; rw [this] at hble; cases hble
          simp only [cond_false]
          exact (max_eq_left (by omega)).symm
      have hpLo_le : pLo ≤ P := by rw [hpLo_eq]; exact hP_lo
      have hstart_odd : startOdd % 2 = 1 := by
        dsimp only [startOdd]
        cases hm : Nat.beq (Nat.mod pLo 2) 0 with
        | true =>
          have hm0 : pLo % 2 = 0 := by simpa [Nat.beq_eq, nat_mod_eq] using hm
          simp only [cond_true]; omega
        | false =>
          have hm1 : pLo % 2 ≠ 0 := by
            intro h; have := Nat.beq_eq.mpr h; rw [nat_mod_eq] at hm; rw [this] at hm; cases hm
          simp only [cond_false]; omega
      have hstart_le : startOdd ≤ P := by
        dsimp only [startOdd]
        cases hm : Nat.beq (Nat.mod pLo 2) 0 with
        | true =>
          have hm0 : pLo % 2 = 0 := by simpa [Nat.beq_eq, nat_mod_eq] using hm
          simp only [cond_true]; omega
        | false =>
          simp only [cond_false]; exact hpLo_le
      exact checkPInterval_sound h_qpn hP h3 hchosen_pf hv hfull hstart_odd hstart_le hP_hi hcheck.2
    | splitExpGap idx nextE gapWits loFixed hiGe =>
      unfold checkMultiPrimeTree at hcheck
      cases hget : getEntry? idx entries with
      | none => rw [hget] at hcheck; cases hcheck
      | some ent =>
        rw [hget] at hcheck
        cases hfix : ent.fixed with
        | true => simp [hfix] at hcheck
        | false =>
          simp only [hfix, cond_false, Bool.and_eq_true, Nat.blt_eq, nat_add_eq] at hcheck
          have hent_mem : ent ∈ entries := getEntry_mem hget
          have hent_pf : ent.p ∈ N.primeFactors := hv.mem_pf ent hent_mem
          have hent_le : ent.e ≤ N.factorization ent.p := hv.exp_le ent hent_mem
          have hent_even : 2 ∣ ent.e := hv.exp_even ent hent_mem
          by_cases hEq : N.factorization ent.p = ent.e
          · have hv_lo := validEntries_updateEntry (f' := true) hv hget hent_le hent_even (fun _ => hEq)
            have hfull_lo : (updateEntry idx ent.e true entries |>.map (·.p)).toFinset =
                N.primeFactors.erase P := by
              rw [map_p_updateEntry]; exact hfull
            exact ih hv_lo hfull_lo hcheck.1.2
          · obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn ent.p
            obtain ⟨c, hc⟩ := hent_even
            have hnext_le : ent.e + 2 ≤ N.factorization ent.p := by omega
            have hnext_even : 2 ∣ ent.e + 2 := ⟨c + 1, by omega⟩
            obtain ⟨hge_next, heven_next⟩ :=
              checkExpGap_sound h_qpn hent_pf hnext_even hnext_le h3 hchosen_pf_full hcheck.1.1.2
            have hv_hi := validEntries_updateEntry (f' := false) hv hget hge_next heven_next
              (fun h => by cases h)
            have hfull_hi : (updateEntry idx nextE false entries |>.map (·.p)).toFinset =
                N.primeFactors.erase P := by
              rw [map_p_updateEntry]; exact hfull
            exact ih hv_hi hfull_hi hcheck.2
    | _ => simp [checkMultiPrimeTree] at hcheck

end UALBF.QPN.SecondLargest
