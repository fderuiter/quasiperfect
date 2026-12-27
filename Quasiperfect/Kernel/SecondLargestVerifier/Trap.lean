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

/-- Generalized `k`-prime cofactor abundancy trap: for any quasiperfect `N`, any nonempty
    stripped prime subset `stripped ⊆ N.primeFactors`, and any lower-bound map `lb : ℕ → ℕ`
    satisfying `2 ≤ lb q ≤ q` on `stripped`, if `0 < starveDen` and
    `starveNum * (∏ q ∈ stripped, lb q) ≤ 2 * (∏ q ∈ stripped, (lb q - 1)) * starveDen`,
    then the cofactor `N_small = prodPow N (N.primeFactors \ stripped)` satisfies
    `starveNum / starveDen < σ(N_small) / N_small < 2`. -/
theorem abundancy_trap_cofactor_stripped {N starveNum starveDen : ℕ}
    {stripped : Finset ℕ} (lb : ℕ → ℕ)
    (h_qpn : IsQuasiperfect N)
    (hsub : stripped ⊆ N.primeFactors)
    (hne : stripped.Nonempty)
    (hlb_ge2 : ∀ q ∈ stripped, 2 ≤ lb q)
    (hlb_le : ∀ q ∈ stripped, lb q ≤ q)
    (hstarveDen : 0 < starveDen)
    (hstarve_ratio : starveNum * (∏ q ∈ stripped, lb q) ≤
      2 * (∏ q ∈ stripped, (lb q - 1)) * starveDen) :
    starveNum * prodPow N (N.primeFactors \ stripped) <
      starveDen * prodSigma N (N.primeFactors \ stripped) ∧
    prodSigma N (N.primeFactors \ stripped) <
      2 * prodPow N (N.primeFactors \ stripped) := by
  have hN_ne : N ≠ 0 := h_qpn.1.ne'
  set S := N.primeFactors \ stripped
  set N_s := prodPow N S
  set S_s := prodSigma N S
  have hS_sub : S ⊆ N.primeFactors := Finset.sdiff_subset
  have hsdiff_sdiff : N.primeFactors \ S = stripped := Finset.sdiff_sdiff_eq_self hsub
  have hN_eq : N = N_s * prodPow N stripped := by
    have h := prodPow_split hN_ne hS_sub
    rwa [hsdiff_sdiff] at h
  have hS_eq : 2 * N + 1 = S_s * prodSigma N stripped := by
    have h := sigma_split hN_ne hS_sub
    rw [hsdiff_sdiff, h_qpn.2] at h
    exact h
  have hNs_pos : 0 < N_s := prodPow_pos _ hS_sub
  have hprod_pow_pos : 0 < prodPow N stripped := prodPow_pos _ hsub
  have hprod_sig_pos : 0 < prodSigma N stripped :=
    lt_of_lt_of_le hprod_pow_pos (prodPow_le_prodSigma N stripped hsub)
  constructor
  · -- Lower bound: starveNum * N_s < starveDen * S_s
    have hfactor_lt : ∀ q ∈ stripped,
        (lb q - 1) * sigma (q ^ N.factorization q) < lb q * q ^ N.factorization q := by
      intro q hq
      have hq_pf : q ∈ N.primeFactors := hsub hq
      have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
      have heuler : sigma (q ^ N.factorization q) * (q - 1) < q ^ N.factorization q * q :=
        sigma_pp_lt_euler hq_pr
      have hlb2 : 2 ≤ lb q := hlb_ge2 q hq
      have hlbq : lb q ≤ q := hlb_le q hq
      have h_ineq : (lb q - 1) * q ≤ lb q * (q - 1) := by
        rw [Nat.sub_mul, Nat.mul_sub, one_mul, mul_one]
        omega
      have hstep : (lb q - 1) * q * sigma (q ^ N.factorization q) <
          lb q * q * q ^ N.factorization q := by
        calc (lb q - 1) * q * sigma (q ^ N.factorization q)
            ≤ lb q * (q - 1) * sigma (q ^ N.factorization q) :=
              Nat.mul_le_mul_right _ h_ineq
          _ = lb q * (sigma (q ^ N.factorization q) * (q - 1)) := by ring
          _ < lb q * (q ^ N.factorization q * q) :=
              Nat.mul_lt_mul_of_pos_left heuler (by omega)
          _ = lb q * q * q ^ N.factorization q := by ring
      have hmul : ((lb q - 1) * sigma (q ^ N.factorization q)) * q <
          (lb q * q ^ N.factorization q) * q := by linarith
      exact Nat.lt_of_mul_lt_mul_right hmul
    have hprod_lt :
        (∏ q ∈ stripped, (lb q - 1)) * prodSigma N stripped <
        (∏ q ∈ stripped, lb q) * prodPow N stripped := by
      simp only [prodSigma, prodPow, ← Finset.prod_mul_distrib]
      obtain ⟨p0, hp0⟩ := hne
      rw [← Finset.mul_prod_erase stripped _ hp0, ← Finset.mul_prod_erase stripped _ hp0]
      have hle_rest :
          ∏ q ∈ stripped.erase p0, (lb q - 1) * sigma (q ^ N.factorization q) ≤
          ∏ q ∈ stripped.erase p0, lb q * q ^ N.factorization q :=
        Finset.prod_le_prod' (fun q hq => le_of_lt (hfactor_lt q (Finset.mem_of_mem_erase hq)))
      have hpos_rest : 0 < ∏ q ∈ stripped.erase p0, lb q * q ^ N.factorization q :=
        Finset.prod_pos (fun q hq => by
          have hqm := Finset.mem_of_mem_erase hq
          have hlb2 := hlb_ge2 q hqm
          have hq_pr := Nat.prime_of_mem_primeFactors (hsub hqm)
          exact Nat.mul_pos (by omega) (Nat.pow_pos hq_pr.pos))
      exact lt_of_le_of_lt
        (Nat.mul_le_mul_left _ hle_rest)
        (Nat.mul_lt_mul_of_pos_right (hfactor_lt p0 hp0) hpos_rest)
    have hlb_prod_pos : 0 < ∏ q ∈ stripped, lb q :=
      Finset.prod_pos (fun q hq => by have := hlb_ge2 q hq; omega)
    have hstarve_lt : starveNum * prodSigma N stripped < 2 * starveDen * prodPow N stripped := by
      have hstep : starveNum * (∏ q ∈ stripped, lb q) * prodSigma N stripped <
          2 * starveDen * (∏ q ∈ stripped, lb q) * prodPow N stripped := by
        calc starveNum * (∏ q ∈ stripped, lb q) * prodSigma N stripped
            ≤ 2 * (∏ q ∈ stripped, (lb q - 1)) * starveDen * prodSigma N stripped :=
              Nat.mul_le_mul_right _ hstarve_ratio
          _ = 2 * starveDen * ((∏ q ∈ stripped, (lb q - 1)) * prodSigma N stripped) := by ring
          _ < 2 * starveDen * ((∏ q ∈ stripped, lb q) * prodPow N stripped) :=
              Nat.mul_lt_mul_of_pos_left hprod_lt (by omega)
          _ = 2 * starveDen * (∏ q ∈ stripped, lb q) * prodPow N stripped := by ring
      have hmul : (starveNum * prodSigma N stripped) * (∏ q ∈ stripped, lb q) <
          (2 * starveDen * prodPow N stripped) * (∏ q ∈ stripped, lb q) := by linarith
      exact Nat.lt_of_mul_lt_mul_right hmul
    have hmul : starveNum * N_s * prodSigma N stripped <
        starveDen * S_s * prodSigma N stripped := by
      calc starveNum * N_s * prodSigma N stripped
          = N_s * (starveNum * prodSigma N stripped) := by ring
        _ < N_s * (2 * starveDen * prodPow N stripped) :=
            Nat.mul_lt_mul_of_pos_left hstarve_lt hNs_pos
        _ = starveDen * (2 * (N_s * prodPow N stripped)) := by ring
        _ = starveDen * (2 * N) := by rw [← hN_eq]
        _ < starveDen * (2 * N + 1) := Nat.mul_lt_mul_of_pos_left (by omega) hstarveDen
        _ = starveDen * (S_s * prodSigma N stripped) := by rw [hS_eq]
        _ = starveDen * S_s * prodSigma N stripped := by ring
    exact Nat.lt_of_mul_lt_mul_right hmul
  · -- Upper bound: S_s < 2 * N_s
    obtain ⟨P, hP⟩ := hne
    have hP_pf : P ∈ N.primeFactors := hsub hP
    have hP_pr : P.Prime := Nat.prime_of_mem_primeFactors hP_pf
    have ha_ge2 : 2 ≤ N.factorization P := qpn_factorization_ge_two h_qpn hP_pf
    have hsigP_ge := sigma_prime_pow_ge_three_terms hP_pr ha_ge2
    have hPa2_pos : 0 < P ^ (N.factorization P - 2) := Nat.pow_pos hP_pr.pos
    have hsigP_gt : P ^ N.factorization P + 1 ≤ sigma (P ^ N.factorization P) := by omega
    have herase_sub : stripped.erase P ⊆ N.primeFactors :=
      Finset.Subset.trans (Finset.erase_subset P _) hsub
    have herase_pos : 1 ≤ prodPow N (stripped.erase P) := prodPow_pos _ herase_sub
    have herase_le : prodPow N (stripped.erase P) ≤ prodSigma N (stripped.erase P) :=
      prodPow_le_prodSigma N _ herase_sub
    have hpow_split : prodPow N stripped = P ^ N.factorization P * prodPow N (stripped.erase P) := by
      simp only [prodPow]
      exact (Finset.mul_prod_erase stripped (fun q => q ^ N.factorization q) hP).symm
    have hsig_split : prodSigma N stripped =
        sigma (P ^ N.factorization P) * prodSigma N (stripped.erase P) := by
      simp only [prodSigma]
      exact (Finset.mul_prod_erase stripped (fun q => sigma (q ^ N.factorization q)) hP).symm
    have hsig_prod : prodPow N stripped + 1 ≤ prodSigma N stripped := by
      rw [hpow_split, hsig_split]
      calc P ^ N.factorization P * prodPow N (stripped.erase P) + 1
          ≤ P ^ N.factorization P * prodPow N (stripped.erase P) + prodPow N (stripped.erase P) := by
            omega
        _ = (P ^ N.factorization P + 1) * prodPow N (stripped.erase P) := by ring
        _ ≤ sigma (P ^ N.factorization P) * prodSigma N (stripped.erase P) :=
            Nat.mul_le_mul hsigP_gt herase_le
    by_contra hge
    have h2 : 2 * N_s ≤ S_s := by omega
    have hbig : 2 * N + 2 ≤ 2 * N + 1 := by
      calc 2 * N + 2
          ≤ 2 * N + 2 * N_s := by omega
        _ = 2 * (N_s * prodPow N stripped) + 2 * N_s := by rw [← hN_eq]
        _ = 2 * N_s * (prodPow N stripped + 1) := by ring
        _ ≤ S_s * prodSigma N stripped := Nat.mul_le_mul h2 hsig_prod
        _ = 2 * N + 1 := hS_eq.symm
    omega

/-- Parameterized two-prime cofactor abundancy trap: stripping two distinct prime factors
    `P1 ≥ p1Min` and `P2 ≥ p2Min` with `starveNum * (p1Min * p2Min) ≤ 2 * ((p1Min - 1) * (p2Min - 1)) * starveDen`
    traps `N_small = prodPow N (N.primeFactors \ {P1, P2})` in `(starveNum / starveDen, 2)`. -/
theorem abundancy_trap_cofactor_two_primes {N P1 P2 p1Min p2Min starveNum starveDen : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hP1 : P1 ∈ N.primeFactors) (hP2 : P2 ∈ N.primeFactors) (hne : P1 ≠ P2)
    (hp1Min : 2 ≤ p1Min) (hp2Min : 2 ≤ p2Min)
    (hP1_ge : p1Min ≤ P1) (hP2_ge : p2Min ≤ P2)
    (hstarveDen : 0 < starveDen)
    (hstarve_ratio : starveNum * (p1Min * p2Min) ≤
      2 * ((p1Min - 1) * (p2Min - 1)) * starveDen) :
    starveNum * prodPow N (N.primeFactors \ {P1, P2}) <
      starveDen * prodSigma N (N.primeFactors \ {P1, P2}) ∧
    prodSigma N (N.primeFactors \ {P1, P2}) <
      2 * prodPow N (N.primeFactors \ {P1, P2}) := by
  let lb : ℕ → ℕ := fun q => if q = P1 then p1Min else p2Min
  have hsub : ({P1, P2} : Finset ℕ) ⊆ N.primeFactors := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> assumption
  have hprod_lb : ∏ q ∈ ({P1, P2} : Finset ℕ), lb q = p1Min * p2Min := by
    rw [Finset.prod_pair hne]; simp [lb, hne.symm]
  have hprod_lb1 : ∏ q ∈ ({P1, P2} : Finset ℕ), (lb q - 1) = (p1Min - 1) * (p2Min - 1) := by
    rw [Finset.prod_pair hne]; simp [lb, hne.symm]
  exact abundancy_trap_cofactor_stripped lb h_qpn hsub (Finset.insert_nonempty P1 {P2})
    (fun q hq => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> simp [lb, hne.symm, hp1Min, hp2Min])
    (fun q hq => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> simp [lb, hne.symm, hP1_ge, hP2_ge])
    hstarveDen (by rw [hprod_lb, hprod_lb1]; exact hstarve_ratio)

/-- Parameterized three-prime cofactor abundancy trap: stripping three pairwise distinct prime
    factors `P1 ≥ p1Min`, `P2 ≥ p2Min`, `P3 ≥ p3Min` traps
    `N_small = prodPow N (N.primeFactors \ {P1, P2, P3})` in `(starveNum / starveDen, 2)`. -/
theorem abundancy_trap_cofactor_three_primes
    {N P1 P2 P3 p1Min p2Min p3Min starveNum starveDen : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hP1 : P1 ∈ N.primeFactors) (hP2 : P2 ∈ N.primeFactors) (hP3 : P3 ∈ N.primeFactors)
    (h12 : P1 ≠ P2) (h13 : P1 ≠ P3) (h23 : P2 ≠ P3)
    (hp1Min : 2 ≤ p1Min) (hp2Min : 2 ≤ p2Min) (hp3Min : 2 ≤ p3Min)
    (hP1_ge : p1Min ≤ P1) (hP2_ge : p2Min ≤ P2) (hP3_ge : p3Min ≤ P3)
    (hstarveDen : 0 < starveDen)
    (hstarve_ratio : starveNum * (p1Min * (p2Min * p3Min)) ≤
      2 * ((p1Min - 1) * ((p2Min - 1) * (p3Min - 1))) * starveDen) :
    starveNum * prodPow N (N.primeFactors \ {P1, P2, P3}) <
      starveDen * prodSigma N (N.primeFactors \ {P1, P2, P3}) ∧
    prodSigma N (N.primeFactors \ {P1, P2, P3}) <
      2 * prodPow N (N.primeFactors \ {P1, P2, P3}) := by
  let lb : ℕ → ℕ := fun q => if q = P1 then p1Min else if q = P2 then p2Min else p3Min
  have hsub : ({P1, P2, P3} : Finset ℕ) ⊆ N.primeFactors := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  have h1_not : P1 ∉ ({P2, P3} : Finset ℕ) := by simp [h12, h13]
  have hprod_lb : ∏ q ∈ ({P1, P2, P3} : Finset ℕ), lb q = p1Min * (p2Min * p3Min) := by
    rw [Finset.prod_insert h1_not, Finset.prod_pair h23]
    simp [lb, h12.symm, h13.symm, h23.symm]
  have hprod_lb1 :
      ∏ q ∈ ({P1, P2, P3} : Finset ℕ), (lb q - 1) =
        (p1Min - 1) * ((p2Min - 1) * (p3Min - 1)) := by
    rw [Finset.prod_insert h1_not, Finset.prod_pair h23]
    simp [lb, h12.symm, h13.symm, h23.symm]
  exact abundancy_trap_cofactor_stripped lb h_qpn hsub (Finset.insert_nonempty P1 {P2, P3})
    (fun q hq => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl <;> simp [lb, h12.symm, h13.symm, h23.symm, hp1Min, hp2Min, hp3Min])
    (fun q hq => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl <;> simp [lb, h12.symm, h13.symm, h23.symm, hP1_ge, hP2_ge, hP3_ge])
    hstarveDen (by rw [hprod_lb, hprod_lb1]; exact hstarve_ratio)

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
  induction fuel generalizing entries t with
  | zero => simp [checkSecondLargestTree] at hcheck
  | succ fuel ih =>
    cases t with
    | leaf plugin =>
      cases plugin with
      | secondLargestStarve =>
      unfold checkSecondLargestTree at hcheck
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
      unfold checkSecondLargestTree at hcheck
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
      | omegaCeiling =>
        have hrem : (N.primeFactors \ (entries.map (·.p)).toFinset).card ≤ 1 := by
          rw [hfull, sdiff_erase_eq_singleton hP]; simp
        exact UALBF.QPN.ReflectiveCertSoundness.checkOmegaCeilingEntries_sound
          h_qpn hv.toShared hrem hcheck
      | cofactorPowDvd idx =>
        have hrem : (N.primeFactors \ (entries.map (·.p)).toFinset).card ≤ 1 := by
          rw [hfull, sdiff_erase_eq_singleton hP]; simp
        exact UALBF.QPN.ReflectiveCertSoundness.checkCofactorPowDvdEntries_sound
          h_qpn hv.toShared hrem hcheck
      | _ => simp [checkSecondLargestTree] at hcheck
    | pInterval pCands =>
      unfold checkSecondLargestTree at hcheck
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
      unfold checkSecondLargestTree at hcheck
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
    | _ => simp [checkSecondLargestTree] at hcheck

/-! ### Part 3: Two-Prime Pair Interval Trap (`.p2Interval`) Soundness -/

/-- Exact finite `P2`-interval upper bound for two stripped odd primes `P2 < P1`:
    if `S_s * uD ≤ N_s * uN` on `N.primeFactors \ {P1, P2}` and
    `uN * (p2Hi + 1) * (p2Hi + 3) ≤ 2 * uD * p2Hi * (p2Hi + 2)` with `0 < p2Hi`, `0 < uD`,
    then `P2 ≤ p2Hi`. -/
theorem p2_interval_trap {N P1 P2 p2Hi uN uD : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hP1 : P1 ∈ N.primeFactors) (hP2 : P2 ∈ N.primeFactors) (hlt : P2 < P1)
    (hp2Hi_pos : 0 < p2Hi) (hu_pos : 0 < uD)
    (hu_bound : prodSigma N (N.primeFactors \ {P1, P2}) * uD ≤
      prodPow N (N.primeFactors \ {P1, P2}) * uN)
    (hceil : uN * ((p2Hi + 1) * (p2Hi + 3)) ≤ 2 * (uD * (p2Hi * (p2Hi + 2)))) :
    P2 ≤ p2Hi := by
  by_contra hgt
  have hP2_ge : p2Hi + 1 ≤ P2 := by omega
  have hP1_odd : P1 % 2 = 1 := qpn_prime_odd h_qpn hP1
  have hP2_odd : P2 % 2 = 1 := qpn_prime_odd h_qpn hP2
  have hP1_ge : p2Hi + 3 ≤ P1 := by omega
  have hne : P1 ≠ P2 := by omega
  have hsub : ({P1, P2} : Finset ℕ) ⊆ N.primeFactors := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> assumption
  have hN_ne : N ≠ 0 := h_qpn.1.ne'
  have hS_sub : N.primeFactors \ {P1, P2} ⊆ N.primeFactors := Finset.sdiff_subset
  have hsdiff_sdiff : N.primeFactors \ (N.primeFactors \ ({P1, P2} : Finset ℕ)) = {P1, P2} :=
    Finset.sdiff_sdiff_eq_self hsub
  set N_s := prodPow N (N.primeFactors \ {P1, P2})
  set S_s := prodSigma N (N.primeFactors \ {P1, P2})
  set a1 := N.factorization P1
  set a2 := N.factorization P2
  have hN_eq : N = N_s * (P1 ^ a1 * P2 ^ a2) := by
    have h := prodPow_split hN_ne hS_sub
    rw [hsdiff_sdiff] at h
    simpa [N_s, a1, a2, prodPow, Finset.prod_pair hne] using h
  have hS_eq : 2 * N + 1 = S_s * (sigma (P1 ^ a1) * sigma (P2 ^ a2)) := by
    have h := sigma_split hN_ne hS_sub
    rw [hsdiff_sdiff, h_qpn.2] at h
    simpa [S_s, a1, a2, prodSigma, Finset.prod_pair hne] using h
  have hP1_pr : P1.Prime := Nat.prime_of_mem_primeFactors hP1
  have hP2_pr : P2.Prime := Nat.prime_of_mem_primeFactors hP2
  have h1_lt : (p2Hi + 2) * sigma (P1 ^ a1) < (p2Hi + 3) * P1 ^ a1 := by
    have heuler := sigma_pp_lt_euler hP1_pr (e := a1)
    have hineq : (p2Hi + 2) * P1 ≤ (p2Hi + 3) * (P1 - 1) := by
      have h1 : (p2Hi + 3) * P1 = (p2Hi + 2) * P1 + P1 := by ring
      rw [Nat.mul_sub, mul_one]; omega
    have hstep : (p2Hi + 2) * P1 * sigma (P1 ^ a1) < (p2Hi + 3) * P1 * P1 ^ a1 := by
      calc (p2Hi + 2) * P1 * sigma (P1 ^ a1)
          ≤ (p2Hi + 3) * (P1 - 1) * sigma (P1 ^ a1) := Nat.mul_le_mul_right _ hineq
        _ = (p2Hi + 3) * (sigma (P1 ^ a1) * (P1 - 1)) := by ring
        _ < (p2Hi + 3) * (P1 ^ a1 * P1) := Nat.mul_lt_mul_of_pos_left heuler (by omega)
        _ = (p2Hi + 3) * P1 * P1 ^ a1 := by ring
    have hmul : ((p2Hi + 2) * sigma (P1 ^ a1)) * P1 < ((p2Hi + 3) * P1 ^ a1) * P1 := by linarith
    exact Nat.lt_of_mul_lt_mul_right hmul
  have h2_lt : p2Hi * sigma (P2 ^ a2) < (p2Hi + 1) * P2 ^ a2 := by
    have heuler := sigma_pp_lt_euler hP2_pr (e := a2)
    have hineq : p2Hi * P2 ≤ (p2Hi + 1) * (P2 - 1) := by
      have h1 : (p2Hi + 1) * P2 = p2Hi * P2 + P2 := by ring
      rw [Nat.mul_sub, mul_one]; omega
    have hstep : p2Hi * P2 * sigma (P2 ^ a2) < (p2Hi + 1) * P2 * P2 ^ a2 := by
      calc p2Hi * P2 * sigma (P2 ^ a2)
          ≤ (p2Hi + 1) * (P2 - 1) * sigma (P2 ^ a2) := Nat.mul_le_mul_right _ hineq
        _ = (p2Hi + 1) * (sigma (P2 ^ a2) * (P2 - 1)) := by ring
        _ < (p2Hi + 1) * (P2 ^ a2 * P2) := Nat.mul_lt_mul_of_pos_left heuler (by omega)
        _ = (p2Hi + 1) * P2 * P2 ^ a2 := by ring
    have hmul : (p2Hi * sigma (P2 ^ a2)) * P2 < ((p2Hi + 1) * P2 ^ a2) * P2 := by linarith
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hprod_lt :
      p2Hi * (p2Hi + 2) * (sigma (P1 ^ a1) * sigma (P2 ^ a2)) <
      (p2Hi + 1) * (p2Hi + 3) * (P1 ^ a1 * P2 ^ a2) := by
    have hm := Nat.mul_lt_mul'' h2_lt h1_lt
    calc p2Hi * (p2Hi + 2) * (sigma (P1 ^ a1) * sigma (P2 ^ a2))
        = (p2Hi * sigma (P2 ^ a2)) * ((p2Hi + 2) * sigma (P1 ^ a1)) := by ring
      _ < ((p2Hi + 1) * P2 ^ a2) * ((p2Hi + 3) * P1 ^ a1) := hm
      _ = (p2Hi + 1) * (p2Hi + 3) * (P1 ^ a1 * P2 ^ a2) := by ring
  have hS_pos : 0 < S_s :=
    lt_of_lt_of_le (prodPow_pos _ hS_sub) (prodPow_le_prodSigma N _ hS_sub)
  have hcomb :
      uD * (p2Hi * (p2Hi + 2)) * (2 * N + 1) <
      2 * (uD * (p2Hi * (p2Hi + 2))) * N := by
    calc uD * (p2Hi * (p2Hi + 2)) * (2 * N + 1)
        = S_s * uD * (p2Hi * (p2Hi + 2) * (sigma (P1 ^ a1) * sigma (P2 ^ a2))) := by
          rw [hS_eq]; ring
      _ < S_s * uD * ((p2Hi + 1) * (p2Hi + 3) * (P1 ^ a1 * P2 ^ a2)) :=
          Nat.mul_lt_mul_of_pos_left hprod_lt (Nat.mul_pos hS_pos hu_pos)
      _ ≤ N_s * uN * ((p2Hi + 1) * (p2Hi + 3) * (P1 ^ a1 * P2 ^ a2)) :=
          Nat.mul_le_mul_right _ hu_bound
      _ = uN * ((p2Hi + 1) * (p2Hi + 3)) * (N_s * (P1 ^ a1 * P2 ^ a2)) := by ring
      _ = uN * ((p2Hi + 1) * (p2Hi + 3)) * N := by rw [← hN_eq]
      _ ≤ 2 * (uD * (p2Hi * (p2Hi + 2))) * N := Nat.mul_le_mul_right N hceil
  have hpos : 0 < uD * (p2Hi * (p2Hi + 2)) :=
    Nat.mul_pos hu_pos (Nat.mul_pos hp2Hi_pos (by omega))
  nlinarith

private lemma checkP2Candidate_sound {N P1 P2 fuel : ℕ} {has3 : Bool} {chosen : List ℕ}
    {entries : List Entry} {c : PCandidateCert}
    (h_qpn : IsQuasiperfect N)
    (hP1 : P1 ∈ N.primeFactors) (hP2 : P2 ∈ N.primeFactors) (hlt : P2 < P1)
    (h3 : has3 = true → 3 ∣ N)
    (hchosen_pf : ∀ q ∈ chosen, q ∈ N.primeFactors \ {P1, P2})
    (hv : ValidEntries N entries)
    (hfull : (entries.map (·.p)).toFinset = N.primeFactors \ {P1, P2})
    (hc : checkP2Candidate has3 chosen entries fuel P2 c = true) :
    False := by
  have hP2_prime : P2.Prime := Nat.prime_of_mem_primeFactors hP2
  cases c with
  | composite d =>
    unfold checkP2Candidate at hc
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, nat_mod_eq] at hc
    have hdvd : d ∣ P2 := Nat.dvd_of_mod_eq_zero hc.2
    rcases hP2_prime.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega
  | primeRefute eP2 wits subTree =>
    unfold checkP2Candidate at hc
    simp only [Bool.and_eq_true, nat_add_eq, nat_mul_eq] at hc
    have hS_all : ∀ q ∈ P2 :: chosen, q ∈ N.primeFactors := fun q hq => by
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact hP2
      · exact (Finset.mem_sdiff.mp (hchosen_pf q hq')).1
    have hS_erase : ∀ q ∈ P2 :: chosen, q ∈ N.primeFactors.erase P1 := fun q hq => by
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact Finset.mem_erase.mpr ⟨by omega, hP2⟩
      · have hm := Finset.mem_sdiff.mp (hchosen_pf q hq')
        have hne1 : q ≠ P1 := fun h => hm.2 (by simp [h])
        exact Finset.mem_erase.mpr ⟨hne1, hm.1⟩
    obtain ⟨hbase_le, hbase_ev⟩ := minExpFor_sound h_qpn hP2 h3
    obtain ⟨heP2_le, heP2_ev⟩ :=
      checkExpGap_sound h_qpn hP2 hbase_ev hbase_le h3 hS_all hc.1.2
    have hP2_not_map : P2 ∉ entries.map (·.p) := by
      intro hmem
      have hfin : P2 ∈ (entries.map (·.p)).toFinset := List.mem_toFinset.mpr hmem
      rw [hfull] at hfin
      exact (Finset.mem_sdiff.mp hfin).2 (by simp)
    have hv' : ValidEntries N ({ p := P2, e := eP2, fixed := false } :: entries) := {
      nodup := List.nodup_cons.mpr ⟨hP2_not_map, hv.nodup⟩
      mem_pf := fun ent hent => by
        rcases List.mem_cons.mp hent with rfl | hent'
        · exact hP2
        · exact hv.mem_pf ent hent'
      exp_le := fun ent hent => by
        rcases List.mem_cons.mp hent with rfl | hent'
        · exact heP2_le
        · exact hv.exp_le ent hent'
      exp_even := fun ent hent => by
        rcases List.mem_cons.mp hent with rfl | hent'
        · exact heP2_ev
        · exact hv.exp_even ent hent'
      fixed_eq := fun ent hent hfix => by
        rcases List.mem_cons.mp hent with rfl | hent'
        · cases hfix
        · exact hv.fixed_eq ent hent' hfix
    }
    have hfull' : (({ p := P2, e := eP2, fixed := false } :: entries).map (·.p)).toFinset =
        N.primeFactors.erase P1 := by
      simp only [List.map_cons, List.toFinset_cons, hfull]
      ext q
      simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨hq_pf, hnot⟩)
        · exact ⟨by omega, hP2⟩
        · exact ⟨fun h => hnot (Or.inl h), hq_pf⟩
      · rintro ⟨hq_ne1, hq_pf⟩
        by_cases hq2 : q = P2
        · exact Or.inl hq2
        · exact Or.inr ⟨hq_pf, fun h => h.elim hq_ne1 hq2⟩
    have hP1_odd : P1 % 2 = 1 := qpn_prime_odd h_qpn hP1
    have hP2_odd : P2 % 2 = 1 := qpn_prime_odd h_qpn hP2
    have hP1_ge : P2 + 2 ≤ P1 := by omega
    have hp1Min_ge2 : 2 ≤ P2 + 2 := by omega
    have hstarveDen_pos : 0 < P2 + 2 := by omega
    have hstarve_ratio : 2 * (P2 + 1) * (P2 + 2) ≤ 2 * (P2 + 2 - 1) * (P2 + 2) := by
      have hsub1 : P2 + 2 - 1 = P2 + 1 := by omega
      rw [hsub1]
    exact checkSecondLargestTree_sound h_qpn hP1 hp1Min_ge2 hP1_ge hstarveDen_pos hstarve_ratio
      h3 hS_erase hv' hfull' hc.2

private lemma checkP2Interval_sound {N P1 P2 fuel cur p2Hi : ℕ} {has3 : Bool} {chosen : List ℕ}
    {entries : List Entry} {cands : List PCandidateCert}
    (h_qpn : IsQuasiperfect N)
    (hP1 : P1 ∈ N.primeFactors) (hP2 : P2 ∈ N.primeFactors) (hlt : P2 < P1)
    (h3 : has3 = true → 3 ∣ N)
    (hchosen_pf : ∀ q ∈ chosen, q ∈ N.primeFactors \ {P1, P2})
    (hv : ValidEntries N entries)
    (hfull : (entries.map (·.p)).toFinset = N.primeFactors \ {P1, P2})
    (hcur_odd : cur % 2 = 1)
    (hcur_le : cur ≤ P2) (hP2_le : P2 ≤ p2Hi)
    (hcheck : checkP2Interval has3 chosen entries fuel cur p2Hi cands = true) :
    False := by
  have hP2_odd : P2 % 2 = 1 := qpn_prime_odd h_qpn hP2
  induction cands generalizing cur with
  | nil =>
    unfold checkP2Interval at hcheck
    have hlt' : p2Hi < cur := Nat.blt_eq.mp hcheck
    omega
  | cons c cs ih =>
    unfold checkP2Interval at hcheck
    simp only [Bool.and_eq_true, Nat.ble_eq, nat_add_eq] at hcheck
    by_cases hEq : P2 = cur
    · subst hEq
      exact checkP2Candidate_sound h_qpn hP1 hP2 hlt h3 hchosen_pf hv hfull hcheck.1.2
    · exact ih (by omega) (by omega) hcheck.2

/-- Soundness of `checkMultiPrimeTree 2` for a two-prime stripped cofactor
    `N.primeFactors \ {P1, P2}` with `p2Min ≤ P2 < P1`, supporting `.secondLargestStarve`,
    `.secondLargestOverflow`, `.splitExpGap`, and `.p2Interval`. -/
lemma checkTwoPrimeTree_sound {N P1 P2 p2Min starveNum starveDen fuel : ℕ}
    {has3 : Bool} {chosen : List ℕ} {entries : List Entry} {t : SecondLargestTree}
    (h_qpn : IsQuasiperfect N)
    (hP1 : P1 ∈ N.primeFactors) (hP2 : P2 ∈ N.primeFactors) (hlt : P2 < P1)
    (hP2_ge : p2Min ≤ P2)
    (hstarve : starveNum * prodPow N (N.primeFactors \ {P1, P2}) <
      starveDen * prodSigma N (N.primeFactors \ {P1, P2}))
    (hovf : prodSigma N (N.primeFactors \ {P1, P2}) <
      2 * prodPow N (N.primeFactors \ {P1, P2}))
    (h3 : has3 = true → 3 ∣ N)
    (hchosen_pf : ∀ q ∈ chosen, q ∈ N.primeFactors \ {P1, P2})
    (hv : ValidEntries N entries)
    (hfull : (entries.map (·.p)).toFinset = N.primeFactors \ {P1, P2})
    (hcheck : checkMultiPrimeTree 2 p2Min starveNum starveDen has3 chosen entries fuel t = true) :
    False := by
  have hchosen_pf_full : ∀ q ∈ chosen, q ∈ N.primeFactors := fun q hq =>
    (Finset.mem_sdiff.mp (hchosen_pf q hq)).1
  unfold checkMultiPrimeTree at hcheck
  induction fuel generalizing entries t with
  | zero => simp [checkTwoPrimeTree] at hcheck
  | succ fuel ih =>
    cases t with
    | leaf plugin =>
      cases plugin with
      | secondLargestStarve =>
        unfold checkTwoPrimeTree at hcheck
        simp only [Nat.ble_eq, nat_mul_eq] at hcheck
        have hle := prodSigma_uDenOf_le hv
        rw [hfull] at hle
        have hpos : 0 < uDenOf entries := uDenOf_pos hv
        have h1 : starveDen * prodSigma N (N.primeFactors \ {P1, P2}) * uDenOf entries ≤
            starveNum * prodPow N (N.primeFactors \ {P1, P2}) * uDenOf entries := by
          calc starveDen * prodSigma N (N.primeFactors \ {P1, P2}) * uDenOf entries
              = starveDen * (prodSigma N (N.primeFactors \ {P1, P2}) * uDenOf entries) := by ring
            _ ≤ starveDen * (prodPow N (N.primeFactors \ {P1, P2}) * uNumOf entries) :=
                Nat.mul_le_mul_left starveDen hle
            _ = prodPow N (N.primeFactors \ {P1, P2}) * (starveDen * uNumOf entries) := by ring
            _ ≤ prodPow N (N.primeFactors \ {P1, P2}) * (starveNum * uDenOf entries) :=
                Nat.mul_le_mul_left _ hcheck
            _ = starveNum * prodPow N (N.primeFactors \ {P1, P2}) * uDenOf entries := by ring
        have h2 := Nat.le_of_mul_le_mul_right h1 hpos
        omega
      | secondLargestOverflow =>
        unfold checkTwoPrimeTree at hcheck
        simp only [Nat.ble_eq, nat_mul_eq] at hcheck
        have hlo := lNumOf_lDenOf_le hv
        rw [hfull] at hlo
        have hlD_pos : 0 < lDenOf entries :=
          (ReflectiveCertSoundness.validEntries_bounds hv.toShared).1
        have h1 : 2 * prodPow N (N.primeFactors \ {P1, P2}) * lDenOf entries ≤
            prodSigma N (N.primeFactors \ {P1, P2}) * lDenOf entries := by
          calc 2 * prodPow N (N.primeFactors \ {P1, P2}) * lDenOf entries
              = (2 * lDenOf entries) * prodPow N (N.primeFactors \ {P1, P2}) := by ring
            _ ≤ lNumOf entries * prodPow N (N.primeFactors \ {P1, P2}) :=
                Nat.mul_le_mul_right _ hcheck
            _ ≤ lDenOf entries * prodSigma N (N.primeFactors \ {P1, P2}) := hlo
            _ = prodSigma N (N.primeFactors \ {P1, P2}) * lDenOf entries := by ring
        have h2 := Nat.le_of_mul_le_mul_right h1 hlD_pos
        omega
      | omegaCeiling =>
        have hrem : (N.primeFactors \ (entries.map (·.p)).toFinset).card ≤ 2 := by
          rw [hfull]
          have hsub : N.primeFactors \ (N.primeFactors \ {P1, P2}) ⊆ ({P1, P2} : Finset ℕ) := by
            intro q hq
            simp only [Finset.mem_sdiff, not_and, not_not] at hq
            exact hq.2 hq.1
          exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
        exact UALBF.QPN.ReflectiveCertSoundness.checkOmegaCeilingEntries_sound
          h_qpn hv.toShared hrem hcheck
      | cofactorPowDvd idx =>
        have hrem : (N.primeFactors \ (entries.map (·.p)).toFinset).card ≤ 2 := by
          rw [hfull]
          have hsub : N.primeFactors \ (N.primeFactors \ {P1, P2}) ⊆ ({P1, P2} : Finset ℕ) := by
            intro q hq
            simp only [Finset.mem_sdiff, not_and, not_not] at hq
            exact hq.2 hq.1
          exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
        exact UALBF.QPN.ReflectiveCertSoundness.checkCofactorPowDvdEntries_sound
          h_qpn hv.toShared hrem hcheck
      | _ => simp [checkTwoPrimeTree] at hcheck
    | p2Interval p2Hi p2Cands =>
      unfold checkTwoPrimeTree at hcheck
      dsimp only at hcheck
      simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, nat_mul_eq, nat_add_eq] at hcheck
      have hu := prodSigma_uDenOf_le hv
      rw [hfull] at hu
      have hP2_le : P2 ≤ p2Hi :=
        p2_interval_trap h_qpn hP1 hP2 hlt hcheck.1.1 (uDenOf_pos hv) hu hcheck.1.2
      have hP2_odd : P2 % 2 = 1 := qpn_prime_odd h_qpn hP2
      set startOdd := cond (Nat.beq (Nat.mod p2Min 2) 0) (p2Min + 1) p2Min
      have hstart_odd : startOdd % 2 = 1 := by
        dsimp only [startOdd]
        cases hm : Nat.beq (Nat.mod p2Min 2) 0 with
        | true =>
          have hm0 : p2Min % 2 = 0 := by simpa [Nat.beq_eq, nat_mod_eq] using hm
          simp only [cond_true]; omega
        | false =>
          have hm1 : p2Min % 2 ≠ 0 := by
            intro h; have := Nat.beq_eq.mpr h; rw [nat_mod_eq] at hm; rw [this] at hm; cases hm
          simp only [cond_false]; omega
      have hstart_le : startOdd ≤ P2 := by
        dsimp only [startOdd]
        cases hm : Nat.beq (Nat.mod p2Min 2) 0 with
        | true =>
          have hm0 : p2Min % 2 = 0 := by simpa [Nat.beq_eq, nat_mod_eq] using hm
          simp only [cond_true]; omega
        | false =>
          simp only [cond_false]; exact hP2_ge
      exact checkP2Interval_sound h_qpn hP1 hP2 hlt h3 hchosen_pf hv hfull hstart_odd hstart_le
        hP2_le hcheck.2
    | sweepRange _ _ _ _ lo hi depth exceptions =>
      unfold checkTwoPrimeTree at hcheck
      dsimp only at hcheck
      simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq,
        nat_mul_eq, nat_sub_eq, nat_div_eq, nat_add_eq] at hcheck
      obtain ⟨⟨⟨⟨⟨hlo_ge7, hloOk⟩, hhi_pos⟩, hhi_ceil⟩, hhi_lt_end⟩, hsweep⟩ := hcheck
      have hlo := lNumOf_lDenOf_le hv
      have hu := prodSigma_uDenOf_le hv
      rw [hfull] at hlo hu
      have hlD_pos : 0 < lDenOf entries :=
        (ReflectiveCertSoundness.validEntries_bounds hv.toShared).1
      have hP2_prime : P2.Prime := Nat.prime_of_mem_primeFactors hP2
      have hP1_prime : P1.Prime := Nat.prime_of_mem_primeFactors hP1
      have hP2_not_T4 : P2 ∉ N.primeFactors \ {P1, P2} := by simp
      have hT5_eq : insert P2 (N.primeFactors \ {P1, P2}) = N.primeFactors.erase P1 := by
        ext q
        simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨hq, hne⟩)
          · exact ⟨by omega, hP2⟩
          · exact ⟨by intro h; exact hne (Or.inl h), hq⟩
        · rintro ⟨hne1, hq⟩
          by_cases hq2 : q = P2
          · exact Or.inl hq2
          · exact Or.inr ⟨hq, by intro h; rcases h with rfl | rfl <;> contradiction⟩
      have hT5_sub : N.primeFactors.erase P1 ⊆ N.primeFactors := Finset.erase_subset _ _
      have hP2_ge2 := qpn_factorization_ge_two h_qpn hP2
      have hmono_P2 : (P2 * P2 + P2 + 1) * P2 ^ (N.factorization P2) ≤
          (P2 * P2) * sigma (P2 ^ (N.factorization P2)) := by
        have := sigma_pp_mono hP2_prime hP2_ge2
        rw [sigma_pp_eq_two hP2_prime, sq] at this
        exact this
      have hlo5 : (lNumOf entries * (P2 * P2 + P2 + 1)) * prodPow N (N.primeFactors.erase P1) ≤
          (lDenOf entries * (P2 * P2)) * prodSigma N (N.primeFactors.erase P1) := by
        rw [← hT5_eq, prodPow, Finset.prod_insert hP2_not_T4, prodSigma, Finset.prod_insert hP2_not_T4]
        calc lNumOf entries * (P2 * P2 + P2 + 1) * (P2 ^ (N.factorization P2) * prodPow N (N.primeFactors \ {P1, P2}))
            = ((P2 * P2 + P2 + 1) * P2 ^ (N.factorization P2)) * (lNumOf entries * prodPow N (N.primeFactors \ {P1, P2})) := by ring
          _ ≤ ((P2 * P2) * sigma (P2 ^ (N.factorization P2))) * (lDenOf entries * prodSigma N (N.primeFactors \ {P1, P2})) :=
              Nat.mul_le_mul hmono_P2 hlo
          _ = lDenOf entries * (P2 * P2) * (sigma (P2 ^ (N.factorization P2)) * prodSigma N (N.primeFactors \ {P1, P2})) := by ring
      have hlo_le_P2 : lo ≤ P2 := by
        rcases hloOk with hle | hlt_lo
        · exact le_trans hle hP2_ge
        · by_contra hgt_lo
          have hP2_le_lo1 : P2 ≤ lo - 1 := by omega
          have hquad := UALBF.QPN.ReflectiveCertSoundness.quad_ratio_decreasing hP2_le_lo1
          have hP2sq_pos : 0 < P2 * P2 := Nat.mul_pos hP2_prime.pos hP2_prime.pos
          have hlo1sq_pos : 0 < (lo - 1) * (lo - 1) := by nlinarith
          have h_strict : 2 * prodPow N (N.primeFactors.erase P1) < prodSigma N (N.primeFactors.erase P1) := by
            have hmul : 2 * prodPow N (N.primeFactors.erase P1) * (lDenOf entries * (P2 * P2) * ((lo - 1) * (lo - 1))) <
                prodSigma N (N.primeFactors.erase P1) * (lDenOf entries * (P2 * P2) * ((lo - 1) * (lo - 1))) := by
              calc 2 * prodPow N (N.primeFactors.erase P1) * (lDenOf entries * (P2 * P2) * ((lo - 1) * (lo - 1)))
                  = (2 * lDenOf entries * ((lo - 1) * (lo - 1))) * (P2 * P2 * prodPow N (N.primeFactors.erase P1)) := by ring
                _ < (lNumOf entries * ((lo - 1) * (lo - 1) + (lo - 1) + 1)) * (P2 * P2 * prodPow N (N.primeFactors.erase P1)) :=
                    Nat.mul_lt_mul_of_pos_right hlt_lo (Nat.mul_pos hP2sq_pos (prodPow_pos _ hT5_sub))
                _ = lNumOf entries * (((lo - 1) * (lo - 1) + (lo - 1) + 1) * (P2 * P2)) * prodPow N (N.primeFactors.erase P1) := by ring
                _ ≤ lNumOf entries * ((P2 * P2 + P2 + 1) * ((lo - 1) * (lo - 1))) * prodPow N (N.primeFactors.erase P1) :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hquad)
                _ = ((lNumOf entries * (P2 * P2 + P2 + 1)) * prodPow N (N.primeFactors.erase P1)) * ((lo - 1) * (lo - 1)) := by ring
                _ ≤ ((lDenOf entries * (P2 * P2)) * prodSigma N (N.primeFactors.erase P1)) * ((lo - 1) * (lo - 1)) :=
                    Nat.mul_le_mul_right _ hlo5
                _ = prodSigma N (N.primeFactors.erase P1) * (lDenOf entries * (P2 * P2) * ((lo - 1) * (lo - 1))) := by ring
            exact Nat.lt_of_mul_lt_mul_right hmul
          have hP1_ge2 : 2 ≤ P1 := hP1_prime.two_le
          have hlt2 := (abundancy_trap_small_cofactor h_qpn hP1 hP1_ge2 le_rfl (by omega : (0 : ℕ) < 1) (by omega : 0 * P1 ≤ 2 * (P1 - 1) * 1)).2
          omega
      have hP2_le_hi : P2 ≤ hi :=
        p2_interval_trap h_qpn hP1 hP2 hlt hhi_pos (uDenOf_pos hv) hu hhi_ceil
      have hP2_ge7 : 7 ≤ P2 := le_trans hlo_ge7 hlo_le_P2
      have hbase0_mod : 30 * (lo / 30) % 30 = 0 := Nat.mul_mod_right 30 (lo / 30)
      have hbase0_le : 30 * (lo / 30) ≤ P2 := le_trans (Nat.mul_div_le lo 30) hlo_le_P2
      have hP2_lt_end : P2 < 30 * (lo / 30) + 30 * Nat.shiftLeft 1 depth := lt_of_le_of_lt hP2_le_hi hhi_lt_end
      have hpt := UALBF.QPN.ReflectiveCertSoundness.sweepWheel_sound
        hP2_prime hP2_ge7 hP2_le_hi depth (30 * (lo / 30)) hsweep hbase0_mod hbase0_le hP2_lt_end
      unfold checkP2SweepPt at hpt
      simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_mul_eq, nat_sub_eq, nat_add_eq] at hpt
      have hblt1 : Nat.blt P2 lo = false := by rw [Bool.eq_false_iff]; simp [Nat.blt_eq]; omega
      have hblt2 : Nat.blt hi P2 = false := by rw [Bool.eq_false_iff]; simp [Nat.blt_eq]; omega
      have hsc : NumberTheory.ReflectivePrimitives.isSmallComp P2 = false := by
        rw [Bool.eq_false_iff]; intro h; exact NumberTheory.ReflectivePrimitives.not_prime_of_isSmallComp h hP2_prime
      simp only [hblt1, hblt2, hsc, Bool.false_eq_true, ↓reduceIte] at hpt
      by_cases hrlu : UALBF.QPN.ReflectiveCertCore.checkRangeLU
          (lNumOf entries * (P2 * P2 + P2 + 1)) (lDenOf entries * (P2 * P2))
          (uNumOf entries * P2) (uDenOf entries * (P2 - 1)) (lDenOf entries * (P2 * P2) * (P2 * P2)) P2 = true
      · have hhi5 : prodSigma N (N.primeFactors.erase P1) * (uDenOf entries * (P2 - 1)) ≤
            prodPow N (N.primeFactors.erase P1) * (uNumOf entries * P2) := by
          rw [← hT5_eq, prodPow, Finset.prod_insert hP2_not_T4, prodSigma, Finset.prod_insert hP2_not_T4]
          have heul := le_of_lt (sigma_pp_lt_euler hP2_prime (e := N.factorization P2))
          calc sigma (P2 ^ (N.factorization P2)) * prodSigma N (N.primeFactors \ {P1, P2}) * (uDenOf entries * (P2 - 1))
              = (sigma (P2 ^ (N.factorization P2)) * (P2 - 1)) * (prodSigma N (N.primeFactors \ {P1, P2}) * uDenOf entries) := by ring
            _ ≤ (P2 ^ (N.factorization P2) * P2) * (prodPow N (N.primeFactors \ {P1, P2}) * uNumOf entries) :=
                Nat.mul_le_mul heul hu
            _ = P2 ^ (N.factorization P2) * prodPow N (N.primeFactors \ {P1, P2}) * (uNumOf entries * P2) := by ring
        have hrem_eq : N.primeFactors \ N.primeFactors.erase P1 = {P1} := sdiff_erase_eq_singleton hP1
        have hcard1 : (N.primeFactors \ N.primeFactors.erase P1).card ≤ 1 := by rw [hrem_eq]; simp
        have hgt1 : ∀ q ∈ N.primeFactors \ N.primeFactors.erase P1, P2 < q := by
          rw [hrem_eq]; intro q hq; rw [Finset.mem_singleton.mp hq]; exact hlt
        have hpMin_le : lDenOf entries * (P2 * P2) * (P2 * P2) ≤ N := by
          have hlD_le : lDenOf entries ≤ prodPow N (N.primeFactors \ {P1, P2}) := by
            rw [← hfull]; exact (ReflectiveCertSoundness.validEntries_bounds hv.toShared).2.2.1
          have hP2_sq_le : P2 * P2 ≤ P2 ^ (N.factorization P2) := by
            rw [← sq]; exact Nat.pow_le_pow_right hP2_prime.pos hP2_ge2
          have hP1_ge2 := qpn_factorization_ge_two h_qpn hP1
          have hP1_sq_le : P2 * P2 ≤ P1 ^ (N.factorization P1) := by
            calc P2 * P2 ≤ P1 * P1 := Nat.mul_le_mul (le_of_lt hlt) (le_of_lt hlt)
              _ = P1 ^ 2 := (sq P1).symm
              _ ≤ P1 ^ (N.factorization P1) := Nat.pow_le_pow_right hP1_prime.pos hP1_ge2
          have hN_split : N = prodPow N (N.primeFactors.erase P1) * P1 ^ (N.factorization P1) := by
            simpa [prodPow, hrem_eq] using prodPow_split h_qpn.1.ne' hT5_sub
          have hT5_prod : prodPow N (N.primeFactors.erase P1) =
              P2 ^ (N.factorization P2) * prodPow N (N.primeFactors \ {P1, P2}) := by
            rw [← hT5_eq, prodPow, Finset.prod_insert hP2_not_T4]; rfl
          rw [hN_split, hT5_prod]
          calc lDenOf entries * (P2 * P2) * (P2 * P2)
              = (P2 * P2 * lDenOf entries) * (P2 * P2) := by ring
            _ ≤ (P2 ^ (N.factorization P2) * prodPow N (N.primeFactors \ {P1, P2})) * P1 ^ (N.factorization P1) :=
                Nat.mul_le_mul (Nat.mul_le_mul hP2_sq_le hlD_le) hP1_sq_le
        exact UALBF.QPN.ReflectiveCertSoundness.checkRangeLU_sound h_qpn hT5_sub hlo5 hhi5
          (Nat.mul_pos (uDenOf_pos hv) (by omega)) hpMin_le hcard1 hgt1 hrlu
      · simp only [hrlu, Bool.false_eq_true, ↓reduceIte] at hpt
        cases hlook : lookupBTree P2 exceptions with
        | none => rw [hlook] at hpt; cases hpt
        | some entry =>
          rw [hlook] at hpt
          rcases entry with ⟨eP2, wits, sub⟩
          cases eP2 with
          | zero =>
            cases wits with
            | nil =>
              exact checkP2Candidate_sound h_qpn hP1 hP2 hlt h3 hchosen_pf hv hfull hpt
            | cons hd tl =>
              rcases hd with ⟨d, _⟩
              simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, nat_mod_eq] at hpt
              have hdvd : d ∣ P2 := Nat.dvd_of_mod_eq_zero hpt.2
              rcases hP2_prime.eq_one_or_self_of_dvd d hdvd with h1 | h2 <;> omega
          | succ eP2' =>
            exact checkP2Candidate_sound h_qpn hP1 hP2 hlt h3 hchosen_pf hv hfull hpt
    | splitExpGap idx nextE gapWits loFixed hiGe =>
      unfold checkTwoPrimeTree at hcheck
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
                N.primeFactors \ {P1, P2} := by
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
                N.primeFactors \ {P1, P2} := by
              rw [map_p_updateEntry]; exact hfull
            exact ih hv_hi hfull_hi hcheck.2
    | _ => simp [checkTwoPrimeTree] at hcheck

/-! ### Part 4: Three-Prime Triple Interval Trap (`.p3Interval`) Soundness -/

/-- Exact finite `P3`-interval upper bound for three stripped odd primes `P3 < P2 < P1`:
    if `S_s * uD ≤ N_s * uN` on `N.primeFactors \ {P1, P2, P3}` and
    `uN * ((p3Hi + 1) * ((p3Hi + 3) * (p3Hi + 5))) ≤ 2 * (uD * (p3Hi * ((p3Hi + 2) * (p3Hi + 4))))`
    with `0 < p3Hi`, `0 < uD`, then `P3 ≤ p3Hi`. -/
theorem p3_interval_trap {N P1 P2 P3 p3Hi uN uD : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hP1 : P1 ∈ N.primeFactors) (hP2 : P2 ∈ N.primeFactors) (hP3 : P3 ∈ N.primeFactors)
    (hlt21 : P2 < P1) (hlt32 : P3 < P2)
    (hp3Hi_pos : 0 < p3Hi) (hu_pos : 0 < uD)
    (hu_bound : prodSigma N (N.primeFactors \ {P1, P2, P3}) * uD ≤
      prodPow N (N.primeFactors \ {P1, P2, P3}) * uN)
    (hceil : uN * ((p3Hi + 1) * ((p3Hi + 3) * (p3Hi + 5))) ≤
      2 * (uD * (p3Hi * ((p3Hi + 2) * (p3Hi + 4))))) :
    P3 ≤ p3Hi := by
  by_contra hgt
  have hP3_ge : p3Hi + 1 ≤ P3 := by omega
  have hP1_odd : P1 % 2 = 1 := qpn_prime_odd h_qpn hP1
  have hP2_odd : P2 % 2 = 1 := qpn_prime_odd h_qpn hP2
  have hP3_odd : P3 % 2 = 1 := qpn_prime_odd h_qpn hP3
  have hP2_ge : p3Hi + 3 ≤ P2 := by omega
  have hP1_ge : p3Hi + 5 ≤ P1 := by omega
  have h12 : P1 ≠ P2 := by omega
  have h13 : P1 ≠ P3 := by omega
  have h23 : P2 ≠ P3 := by omega
  have hsub : ({P1, P2, P3} : Finset ℕ) ⊆ N.primeFactors := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  have hN_ne : N ≠ 0 := h_qpn.1.ne'
  have hS_sub : N.primeFactors \ {P1, P2, P3} ⊆ N.primeFactors := Finset.sdiff_subset
  have hsdiff_sdiff : N.primeFactors \ (N.primeFactors \ ({P1, P2, P3} : Finset ℕ)) = {P1, P2, P3} :=
    Finset.sdiff_sdiff_eq_self hsub
  set N_s := prodPow N (N.primeFactors \ {P1, P2, P3})
  set S_s := prodSigma N (N.primeFactors \ {P1, P2, P3})
  set a1 := N.factorization P1
  set a2 := N.factorization P2
  set a3 := N.factorization P3
  have hP1_not : P1 ∉ ({P2, P3} : Finset ℕ) := by simp [h12, h13]
  have hN_eq : N = N_s * (P1 ^ a1 * (P2 ^ a2 * P3 ^ a3)) := by
    have h := prodPow_split hN_ne hS_sub
    rw [hsdiff_sdiff] at h
    simpa [N_s, a1, a2, a3, prodPow, Finset.prod_insert hP1_not, Finset.prod_pair h23] using h
  have hS_eq : 2 * N + 1 = S_s * (sigma (P1 ^ a1) * (sigma (P2 ^ a2) * sigma (P3 ^ a3))) := by
    have h := sigma_split hN_ne hS_sub
    rw [hsdiff_sdiff, h_qpn.2] at h
    simpa [S_s, a1, a2, a3, prodSigma, Finset.prod_insert hP1_not, Finset.prod_pair h23] using h
  have h_euler_step : ∀ {P a k : ℕ}, P.Prime → 0 < k → k + 1 ≤ P →
      k * sigma (P ^ a) < (k + 1) * P ^ a := by
    intro P a k hP_pr hk hP_ge
    have heuler := sigma_pp_lt_euler hP_pr (e := a)
    have hineq : k * P ≤ (k + 1) * (P - 1) := by
      have h1 : (k + 1) * P = k * P + P := by ring
      rw [Nat.mul_sub, mul_one]; omega
    have hstep : k * P * sigma (P ^ a) < (k + 1) * P * P ^ a := by
      calc k * P * sigma (P ^ a)
          ≤ (k + 1) * (P - 1) * sigma (P ^ a) := Nat.mul_le_mul_right _ hineq
        _ = (k + 1) * (sigma (P ^ a) * (P - 1)) := by ring
        _ < (k + 1) * (P ^ a * P) := Nat.mul_lt_mul_of_pos_left heuler (by omega)
        _ = (k + 1) * P * P ^ a := by ring
    have hmul : (k * sigma (P ^ a)) * P < ((k + 1) * P ^ a) * P := by linarith
    exact Nat.lt_of_mul_lt_mul_right hmul
  have h1_lt : (p3Hi + 4) * sigma (P1 ^ a1) < (p3Hi + 5) * P1 ^ a1 :=
    h_euler_step (Nat.prime_of_mem_primeFactors hP1) (by omega) hP1_ge
  have h2_lt : (p3Hi + 2) * sigma (P2 ^ a2) < (p3Hi + 3) * P2 ^ a2 :=
    h_euler_step (Nat.prime_of_mem_primeFactors hP2) (by omega) hP2_ge
  have h3_lt : p3Hi * sigma (P3 ^ a3) < (p3Hi + 1) * P3 ^ a3 :=
    h_euler_step (Nat.prime_of_mem_primeFactors hP3) hp3Hi_pos hP3_ge
  have hprod_lt :
      p3Hi * ((p3Hi + 2) * (p3Hi + 4)) * (sigma (P1 ^ a1) * (sigma (P2 ^ a2) * sigma (P3 ^ a3))) <
      (p3Hi + 1) * ((p3Hi + 3) * (p3Hi + 5)) * (P1 ^ a1 * (P2 ^ a2 * P3 ^ a3)) := by
    have hm12 := Nat.mul_lt_mul'' h2_lt h1_lt
    have hm123 := Nat.mul_lt_mul'' h3_lt hm12
    calc p3Hi * ((p3Hi + 2) * (p3Hi + 4)) * (sigma (P1 ^ a1) * (sigma (P2 ^ a2) * sigma (P3 ^ a3)))
        = (p3Hi * sigma (P3 ^ a3)) * (((p3Hi + 2) * sigma (P2 ^ a2)) * ((p3Hi + 4) * sigma (P1 ^ a1))) := by ring
      _ < ((p3Hi + 1) * P3 ^ a3) * (((p3Hi + 3) * P2 ^ a2) * ((p3Hi + 5) * P1 ^ a1)) := hm123
      _ = (p3Hi + 1) * ((p3Hi + 3) * (p3Hi + 5)) * (P1 ^ a1 * (P2 ^ a2 * P3 ^ a3)) := by ring
  have hS_pos : 0 < S_s :=
    lt_of_lt_of_le (prodPow_pos _ hS_sub) (prodPow_le_prodSigma N _ hS_sub)
  have hcomb :
      uD * (p3Hi * ((p3Hi + 2) * (p3Hi + 4))) * (2 * N + 1) <
      2 * (uD * (p3Hi * ((p3Hi + 2) * (p3Hi + 4)))) * N := by
    calc uD * (p3Hi * ((p3Hi + 2) * (p3Hi + 4))) * (2 * N + 1)
        = S_s * uD * (p3Hi * ((p3Hi + 2) * (p3Hi + 4)) *
            (sigma (P1 ^ a1) * (sigma (P2 ^ a2) * sigma (P3 ^ a3)))) := by
          rw [hS_eq]; ring
      _ < S_s * uD * ((p3Hi + 1) * ((p3Hi + 3) * (p3Hi + 5)) * (P1 ^ a1 * (P2 ^ a2 * P3 ^ a3))) :=
          Nat.mul_lt_mul_of_pos_left hprod_lt (Nat.mul_pos hS_pos hu_pos)
      _ ≤ N_s * uN * ((p3Hi + 1) * ((p3Hi + 3) * (p3Hi + 5)) * (P1 ^ a1 * (P2 ^ a2 * P3 ^ a3))) :=
          Nat.mul_le_mul_right _ hu_bound
      _ = uN * ((p3Hi + 1) * ((p3Hi + 3) * (p3Hi + 5))) * (N_s * (P1 ^ a1 * (P2 ^ a2 * P3 ^ a3))) := by ring
      _ = uN * ((p3Hi + 1) * ((p3Hi + 3) * (p3Hi + 5))) * N := by rw [← hN_eq]
      _ ≤ 2 * (uD * (p3Hi * ((p3Hi + 2) * (p3Hi + 4)))) * N := Nat.mul_le_mul_right N hceil
  have hpos : 0 < uD * (p3Hi * ((p3Hi + 2) * (p3Hi + 4))) :=
    Nat.mul_pos hu_pos (Nat.mul_pos hp3Hi_pos (Nat.mul_pos (by omega) (by omega)))
  nlinarith

private lemma checkP3Candidate_sound {N P1 P2 P3 fuel : ℕ} {has3 : Bool} {chosen : List ℕ}
    {entries : List Entry} {c : PCandidateCert}
    (h_qpn : IsQuasiperfect N)
    (hP1 : P1 ∈ N.primeFactors) (hP2 : P2 ∈ N.primeFactors) (hP3 : P3 ∈ N.primeFactors)
    (hlt21 : P2 < P1) (hlt32 : P3 < P2)
    (h3 : has3 = true → 3 ∣ N)
    (hchosen_pf : ∀ q ∈ chosen, q ∈ N.primeFactors \ {P1, P2, P3})
    (hv : ValidEntries N entries)
    (hfull : (entries.map (·.p)).toFinset = N.primeFactors \ {P1, P2, P3})
    (hc : checkP3Candidate has3 chosen entries fuel P3 c = true) :
    False := by
  have hP3_prime : P3.Prime := Nat.prime_of_mem_primeFactors hP3
  cases c with
  | composite d =>
    unfold checkP3Candidate at hc
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, nat_mod_eq] at hc
    have hdvd : d ∣ P3 := Nat.dvd_of_mod_eq_zero hc.2
    rcases hP3_prime.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega
  | primeRefute eP3 wits subTree =>
    unfold checkP3Candidate at hc
    simp only [Bool.and_eq_true, nat_add_eq, nat_mul_eq] at hc
    have hS_all : ∀ q ∈ P3 :: chosen, q ∈ N.primeFactors := fun q hq => by
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact hP3
      · exact (Finset.mem_sdiff.mp (hchosen_pf q hq')).1
    have hS_sdiff2 : ∀ q ∈ P3 :: chosen, q ∈ N.primeFactors \ {P1, P2} := fun q hq => by
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact Finset.mem_sdiff.mpr ⟨hP3, by simp [show q ≠ P1 by omega, show q ≠ P2 by omega]⟩
      · have hm := Finset.mem_sdiff.mp (hchosen_pf q hq')
        exact Finset.mem_sdiff.mpr ⟨hm.1, fun h => hm.2 (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
          rcases h with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl))⟩
    obtain ⟨hbase_le, hbase_ev⟩ := minExpFor_sound h_qpn hP3 h3
    obtain ⟨heP3_le, heP3_ev⟩ :=
      checkExpGap_sound h_qpn hP3 hbase_ev hbase_le h3 hS_all hc.1.2
    have hP3_not_map : P3 ∉ entries.map (·.p) := by
      intro hmem
      have hfin : P3 ∈ (entries.map (·.p)).toFinset := List.mem_toFinset.mpr hmem
      rw [hfull] at hfin
      exact (Finset.mem_sdiff.mp hfin).2 (by simp)
    have hv' : ValidEntries N ({ p := P3, e := eP3, fixed := false } :: entries) := {
      nodup := List.nodup_cons.mpr ⟨hP3_not_map, hv.nodup⟩
      mem_pf := fun ent hent => by
        rcases List.mem_cons.mp hent with rfl | hent'
        · exact hP3
        · exact hv.mem_pf ent hent'
      exp_le := fun ent hent => by
        rcases List.mem_cons.mp hent with rfl | hent'
        · exact heP3_le
        · exact hv.exp_le ent hent'
      exp_even := fun ent hent => by
        rcases List.mem_cons.mp hent with rfl | hent'
        · exact heP3_ev
        · exact hv.exp_even ent hent'
      fixed_eq := fun ent hent hfix => by
        rcases List.mem_cons.mp hent with rfl | hent'
        · cases hfix
        · exact hv.fixed_eq ent hent' hfix
    }
    have hfull' : (({ p := P3, e := eP3, fixed := false } :: entries).map (·.p)).toFinset =
        N.primeFactors \ {P1, P2} := by
      simp only [List.map_cons, List.toFinset_cons, hfull]
      ext q
      simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro (rfl | ⟨hq_pf, hnot⟩)
        · exact ⟨hP3, by rintro (h | h) <;> omega⟩
        · exact ⟨hq_pf, fun h => hnot (h.elim Or.inl (fun h2 => Or.inr (Or.inl h2)))⟩
      · rintro ⟨hq_pf, hnot⟩
        by_cases hq3 : q = P3
        · exact Or.inl hq3
        · exact Or.inr ⟨hq_pf, by rintro (h | h | h); exact hnot (Or.inl h); exact hnot (Or.inr h); exact hq3 h⟩
    have hP1_odd : P1 % 2 = 1 := qpn_prime_odd h_qpn hP1
    have hP2_odd : P2 % 2 = 1 := qpn_prime_odd h_qpn hP2
    have hP3_odd : P3 % 2 = 1 := qpn_prime_odd h_qpn hP3
    have hP2_ge : P3 + 2 ≤ P2 := by omega
    have hP1_ge : P3 + 4 ≤ P1 := by omega
    have hratio : 2 * ((P3 + 1) * (P3 + 3)) * ((P3 + 4) * (P3 + 2)) ≤
        2 * ((P3 + 4 - 1) * (P3 + 2 - 1)) * ((P3 + 2) * (P3 + 4)) := by
      have hs1 : P3 + 4 - 1 = P3 + 3 := by omega
      have hs2 : P3 + 2 - 1 = P3 + 1 := by omega
      rw [hs1, hs2]; exact le_of_eq (by ring)
    obtain ⟨hstarve_in, hovf_in⟩ := abundancy_trap_cofactor_two_primes h_qpn hP1 hP2 (by omega)
      (by omega) (by omega) hP1_ge hP2_ge (Nat.mul_pos (by omega) (by omega)) hratio
    exact checkTwoPrimeTree_sound h_qpn hP1 hP2 hlt21 hP2_ge hstarve_in hovf_in
      h3 hS_sdiff2 hv' hfull' (by unfold checkMultiPrimeTree; exact hc.2)

private lemma checkP3Interval_sound {N P1 P2 P3 fuel cur p3Hi : ℕ} {has3 : Bool} {chosen : List ℕ}
    {entries : List Entry} {cands : List PCandidateCert}
    (h_qpn : IsQuasiperfect N)
    (hP1 : P1 ∈ N.primeFactors) (hP2 : P2 ∈ N.primeFactors) (hP3 : P3 ∈ N.primeFactors)
    (hlt21 : P2 < P1) (hlt32 : P3 < P2)
    (h3 : has3 = true → 3 ∣ N)
    (hchosen_pf : ∀ q ∈ chosen, q ∈ N.primeFactors \ {P1, P2, P3})
    (hv : ValidEntries N entries)
    (hfull : (entries.map (·.p)).toFinset = N.primeFactors \ {P1, P2, P3})
    (hcur_odd : cur % 2 = 1)
    (hcur_le : cur ≤ P3) (hP3_le : P3 ≤ p3Hi)
    (hcheck : checkP3Interval has3 chosen entries fuel cur p3Hi cands = true) :
    False := by
  have hP3_odd : P3 % 2 = 1 := qpn_prime_odd h_qpn hP3
  induction cands generalizing cur with
  | nil =>
    unfold checkP3Interval at hcheck
    have hlt' : p3Hi < cur := Nat.blt_eq.mp hcheck
    omega
  | cons c cs ih =>
    unfold checkP3Interval at hcheck
    simp only [Bool.and_eq_true, Nat.ble_eq, nat_add_eq] at hcheck
    by_cases hEq : P3 = cur
    · subst hEq
      exact checkP3Candidate_sound h_qpn hP1 hP2 hP3 hlt21 hlt32 h3 hchosen_pf hv hfull hcheck.1.2
    · exact ih (by omega) (by omega) hcheck.2

/-- Soundness of `checkMultiPrimeTree 3` for a three-prime stripped cofactor
    `N.primeFactors \ {P1, P2, P3}` with `p3Min ≤ P3 < P2 < P1`, supporting `.secondLargestStarve`,
    `.secondLargestOverflow`, `.omegaCeiling`, `.cofactorPowDvd`, `.splitExpGap`, and `.p3Interval`. -/
lemma checkThreePrimeTree_sound {N P1 P2 P3 p3Min starveNum starveDen fuel : ℕ}
    {has3 : Bool} {chosen : List ℕ} {entries : List Entry} {t : SecondLargestTree}
    (h_qpn : IsQuasiperfect N)
    (hP1 : P1 ∈ N.primeFactors) (hP2 : P2 ∈ N.primeFactors) (hP3 : P3 ∈ N.primeFactors)
    (hlt21 : P2 < P1) (hlt32 : P3 < P2)
    (hP3_ge : p3Min ≤ P3)
    (hstarve : starveNum * prodPow N (N.primeFactors \ {P1, P2, P3}) <
      starveDen * prodSigma N (N.primeFactors \ {P1, P2, P3}))
    (hovf : prodSigma N (N.primeFactors \ {P1, P2, P3}) <
      2 * prodPow N (N.primeFactors \ {P1, P2, P3}))
    (h3 : has3 = true → 3 ∣ N)
    (hchosen_pf : ∀ q ∈ chosen, q ∈ N.primeFactors \ {P1, P2, P3})
    (hv : ValidEntries N entries)
    (hfull : (entries.map (·.p)).toFinset = N.primeFactors \ {P1, P2, P3})
    (hcheck : checkMultiPrimeTree 3 p3Min starveNum starveDen has3 chosen entries fuel t = true) :
    False := by
  have hchosen_pf_full : ∀ q ∈ chosen, q ∈ N.primeFactors := fun q hq =>
    (Finset.mem_sdiff.mp (hchosen_pf q hq)).1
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
        have h1 : starveDen * prodSigma N (N.primeFactors \ {P1, P2, P3}) * uDenOf entries ≤
            starveNum * prodPow N (N.primeFactors \ {P1, P2, P3}) * uDenOf entries := by
          calc starveDen * prodSigma N (N.primeFactors \ {P1, P2, P3}) * uDenOf entries
              = starveDen * (prodSigma N (N.primeFactors \ {P1, P2, P3}) * uDenOf entries) := by ring
            _ ≤ starveDen * (prodPow N (N.primeFactors \ {P1, P2, P3}) * uNumOf entries) :=
                Nat.mul_le_mul_left starveDen hle
            _ = prodPow N (N.primeFactors \ {P1, P2, P3}) * (starveDen * uNumOf entries) := by ring
            _ ≤ prodPow N (N.primeFactors \ {P1, P2, P3}) * (starveNum * uDenOf entries) :=
                Nat.mul_le_mul_left _ hcheck
            _ = starveNum * prodPow N (N.primeFactors \ {P1, P2, P3}) * uDenOf entries := by ring
        have h2 := Nat.le_of_mul_le_mul_right h1 hpos
        omega
      | secondLargestOverflow =>
        unfold checkMultiPrimeTree at hcheck
        simp only [Nat.ble_eq, nat_mul_eq] at hcheck
        have hlo := lNumOf_lDenOf_le hv
        rw [hfull] at hlo
        have hlD_pos : 0 < lDenOf entries :=
          (ReflectiveCertSoundness.validEntries_bounds hv.toShared).1
        have h1 : 2 * prodPow N (N.primeFactors \ {P1, P2, P3}) * lDenOf entries ≤
            prodSigma N (N.primeFactors \ {P1, P2, P3}) * lDenOf entries := by
          calc 2 * prodPow N (N.primeFactors \ {P1, P2, P3}) * lDenOf entries
              = (2 * lDenOf entries) * prodPow N (N.primeFactors \ {P1, P2, P3}) := by ring
            _ ≤ lNumOf entries * prodPow N (N.primeFactors \ {P1, P2, P3}) :=
                Nat.mul_le_mul_right _ hcheck
            _ ≤ lDenOf entries * prodSigma N (N.primeFactors \ {P1, P2, P3}) := hlo
            _ = prodSigma N (N.primeFactors \ {P1, P2, P3}) * lDenOf entries := by ring
        have h2 := Nat.le_of_mul_le_mul_right h1 hlD_pos
        omega
      | omegaCeiling =>
        have hrem : (N.primeFactors \ (entries.map (·.p)).toFinset).card ≤ 3 := by
          rw [hfull]
          have hsub : N.primeFactors \ (N.primeFactors \ {P1, P2, P3}) ⊆ ({P1, P2, P3} : Finset ℕ) := by
            intro q hq
            simp only [Finset.mem_sdiff, not_and, not_not] at hq
            exact hq.2 hq.1
          have hle3 : ({P1, P2, P3} : Finset ℕ).card ≤ 3 :=
            le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ Finset.card_le_two)
          exact le_trans (Finset.card_le_card hsub) hle3
        exact UALBF.QPN.ReflectiveCertSoundness.checkOmegaCeilingEntries_sound
          h_qpn hv.toShared hrem hcheck
      | cofactorPowDvd idx =>
        have hrem : (N.primeFactors \ (entries.map (·.p)).toFinset).card ≤ 3 := by
          rw [hfull]
          have hsub : N.primeFactors \ (N.primeFactors \ {P1, P2, P3}) ⊆ ({P1, P2, P3} : Finset ℕ) := by
            intro q hq
            simp only [Finset.mem_sdiff, not_and, not_not] at hq
            exact hq.2 hq.1
          have hle3 : ({P1, P2, P3} : Finset ℕ).card ≤ 3 :=
            le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ Finset.card_le_two)
          exact le_trans (Finset.card_le_card hsub) hle3
        exact UALBF.QPN.ReflectiveCertSoundness.checkCofactorPowDvdEntries_sound
          h_qpn hv.toShared hrem hcheck
      | _ => simp [checkMultiPrimeTree] at hcheck
    | p3Interval p3Hi p3Cands =>
      unfold checkMultiPrimeTree at hcheck
      dsimp only at hcheck
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq, nat_mul_eq, nat_add_eq] at hcheck
      have hu := prodSigma_uDenOf_le hv
      rw [hfull] at hu
      have hP3_le : P3 ≤ p3Hi :=
        p3_interval_trap h_qpn hP1 hP2 hP3 hlt21 hlt32 hcheck.1.1.2 (uDenOf_pos hv) hu hcheck.1.2
      have hP3_odd : P3 % 2 = 1 := qpn_prime_odd h_qpn hP3
      set startOdd := cond (Nat.beq (Nat.mod p3Min 2) 0) (p3Min + 1) p3Min
      have hstart_odd : startOdd % 2 = 1 := by
        dsimp only [startOdd]
        cases hm : Nat.beq (Nat.mod p3Min 2) 0 with
        | true =>
          have hm0 : p3Min % 2 = 0 := by simpa [Nat.beq_eq, nat_mod_eq] using hm
          simp only [cond_true]; omega
        | false =>
          have hm1 : p3Min % 2 ≠ 0 := by
            intro h; have := Nat.beq_eq.mpr h; rw [nat_mod_eq] at hm; rw [this] at hm; cases hm
          simp only [cond_false]; omega
      have hstart_le : startOdd ≤ P3 := by
        dsimp only [startOdd]
        cases hm : Nat.beq (Nat.mod p3Min 2) 0 with
        | true =>
          have hm0 : p3Min % 2 = 0 := by simpa [Nat.beq_eq, nat_mod_eq] using hm
          simp only [cond_true]; omega
        | false =>
          simp only [cond_false]; exact hP3_ge
      exact checkP3Interval_sound h_qpn hP1 hP2 hP3 hlt21 hlt32 h3 hchosen_pf hv hfull
        hstart_odd hstart_le hP3_le hcheck.2
    | splitExpGap idx nextE gapWits loFixed hiGe =>
      unfold checkMultiPrimeTree at hcheck
      dsimp only at hcheck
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
                N.primeFactors \ {P1, P2, P3} := by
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
                N.primeFactors \ {P1, P2, P3} := by
              rw [map_p_updateEntry]; exact hfull
            exact ih hv_hi hfull_hi hcheck.2
    | _ => simp [checkMultiPrimeTree] at hcheck

end UALBF.QPN.SecondLargest
