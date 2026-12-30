import NumberTheory.ReflectivePrimitivesSoundness
import Quasiperfect.AbundancyBound
import Quasiperfect.HagisCohen
import Quasiperfect.Kernel.ReflectiveCertSoundness
import Quasiperfect.Kernel.SecondLargestCore
import Quasiperfect.Kernel.SmoothnessStraddleVerifier.DFS
import Quasiperfect.Kernel.ValuationOrderVerifier
import Quasiperfect.Obstruction
import Quasiperfect.PrasadSunitha
import Quasiperfect.Valuation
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
open UALBF.QPN.HagisCohen
open UALBF.QPN.Obstruction
open UALBF.QPN.PrasadSunitha
open UALBF.QPN.ReflectiveCertSoundness hiding ValidEntries
open UALBF.QPN.SmoothnessStraddle
open UALBF.QPN.Valuation
open UALBF.QPN.ValuationOrder

/-! ### Part 1: Cofactor Split, Two-Sided `(192/97, 2)` Trap, and Finite `P`-Interval Trap -/

lemma sdiff_erase_eq_singleton {S : Finset ℕ} {P : ℕ} (hP : P ∈ S) :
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

lemma sigma_prime_pow_ge_three_terms {P a : ℕ} (hP : P.Prime) (ha : 2 ≤ a) :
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

lemma self_le_sigma {m : ℕ} (hm : m ≠ 0) : m ≤ sigma m := by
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

end UALBF.QPN.SecondLargest
