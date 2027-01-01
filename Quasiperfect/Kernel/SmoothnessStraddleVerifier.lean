import Quasiperfect.Kernel.SmoothnessStraddleVerifier.DFS
import Quasiperfect.Kernel.SmoothnessStraddleVerifier.Incremental

namespace UALBF.QPN.SmoothnessStraddle

open UALBF
open NumberTheory.ReflectivePrimitives hiding cond_eq_ite
open UALBF.QPN.AbundancyBound
open UALBF.QPN.BasicProperties
open UALBF.QPN.HagisCohen
open UALBF.QPN.Obstruction
open UALBF.QPN.PrasadSunitha
open UALBF.QPN.ReflectiveCertSoundness
open UALBF.QPN.Valuation
open UALBF.QPN.ValuationOrder
open UALBF.QPN.ValuationOrderCert

/-! ### Part 7: Prefix-Sharded Skeleton Soundness -/

private lemma checkSmoothnessSkeletonAux_sound
    (h_omega : OmegaBoundsHyp)
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    {N fuel depth : ℕ} {specs : List SmoothnessShardSpec}
    {shardCerts : ℕ → BTree SubsetStraddleCert}
    {rest : List ℕ} {sufNum sufDen remLen : ℕ} {chosen : List ℕ}
    {has3 has5 v3Fixed4 v7Fixed2 : Bool}
    {count eNum eDen uNum uDen lNum lDen mask bit : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hshards : ∀ sp ∈ specs, checkSmoothnessShard fuel sp.state (shardCerts sp.shardId) = true)
    (hv : ValidDFSState N rest sufNum sufDen remLen chosen has3 has5 v3Fixed4 v7Fixed2
            count eNum eDen uNum uDen lNum lDen)
    (hskel : checkSmoothnessSkeletonAux specs depth rest sufNum sufDen remLen chosen
               has3 has5 v3Fixed4 v7Fixed2 count eNum eDen uNum uDen lNum lDen mask bit = true) :
    False := by
  induction depth generalizing rest sufNum sufDen remLen chosen has3 has5 v3Fixed4 v7Fixed2
      count eNum eDen uNum uDen lNum lDen mask bit with
  | zero =>
    unfold checkSmoothnessSkeletonAux at hskel
    dsimp only at hskel
    cases rest with
    | nil =>
      have hcontra := dfs_pruning_contra h_omega h_qpn hv
      dsimp only at hcontra
      cases h1 : cond has3 (isEulerCeilingExceeded true eNum eDen)
          (cond (!has3 && true) (isEulerCeilingExceeded false eNum eDen) false) with
      | true => exact hcontra (Or.inl h1)
      | false =>
        rw [h1, cond_false] at hskel
        cases h2 : Nat.ble (Nat.mul uNum sufNum) (Nat.mul 2 (Nat.mul uDen sufDen)) with
        | true => exact hcontra (Or.inr (Or.inl h2))
        | false =>
          rw [h2, cond_false] at hskel
          cases h3 : cond has3 (Nat.blt (Nat.add count remLen) UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND)
              (cond (!has3 && true)
                (cond (!has5 && true)
                  (Nat.blt (Nat.add count remLen) UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND)
                  (Nat.blt (Nat.add count remLen) UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND))
                false) with
          | true => exact hcontra (Or.inr (Or.inr (Or.inl h3)))
          | false =>
            rw [h3, cond_false] at hskel
            cases h4 : isEarlyOverflow lNum lDen with
            | true => exact hcontra (Or.inr (Or.inr (Or.inr h4)))
            | false =>
              rw [h4, cond_false] at hskel
              obtain ⟨sp, hsp_mem, hst_eq⟩ := memShardSpec_sound hskel
              have hsh := hshards sp hsp_mem
              unfold checkSmoothnessShard at hsh
              rw [← hst_eq] at hsh
              dsimp only at hsh
              rw [← hv.sufNum_eq, ← hv.sufDen_eq, ← hv.remLen_eq] at hsh
              exact checkSmoothnessDFS_sound h_omega h_floor h_qpn hv hsh
    | cons p ps =>
      have hcontra := dfs_pruning_contra h_omega h_qpn hv
      dsimp only at hcontra
      cases h1 : cond has3 (isEulerCeilingExceeded true eNum eDen)
          (cond (!has3 && Nat.blt 3 p) (isEulerCeilingExceeded false eNum eDen) false) with
      | true => exact hcontra (Or.inl h1)
      | false =>
        rw [h1, cond_false] at hskel
        cases h2 : Nat.ble (Nat.mul uNum sufNum) (Nat.mul 2 (Nat.mul uDen sufDen)) with
        | true => exact hcontra (Or.inr (Or.inl h2))
        | false =>
          rw [h2, cond_false] at hskel
          cases h3 : cond has3 (Nat.blt (Nat.add count remLen) UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND)
              (cond (!has3 && Nat.blt 3 p)
                (cond (!has5 && Nat.blt 5 p)
                  (Nat.blt (Nat.add count remLen) UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND)
                  (Nat.blt (Nat.add count remLen) UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND))
                false) with
          | true => exact hcontra (Or.inr (Or.inr (Or.inl h3)))
          | false =>
            rw [h3, cond_false] at hskel
            cases h4 : isEarlyOverflow lNum lDen with
            | true => exact hcontra (Or.inr (Or.inr (Or.inr h4)))
            | false =>
              rw [h4, cond_false] at hskel
              obtain ⟨sp, hsp_mem, hst_eq⟩ := memShardSpec_sound hskel
              have hsh := hshards sp hsp_mem
              unfold checkSmoothnessShard at hsh
              rw [← hst_eq] at hsh
              dsimp only at hsh
              rw [← hv.sufNum_eq, ← hv.sufDen_eq, ← hv.remLen_eq] at hsh
              exact checkSmoothnessDFS_sound h_omega h_floor h_qpn hv hsh
  | succ d ih =>
    unfold checkSmoothnessSkeletonAux at hskel
    dsimp only at hskel
    cases rest with
    | nil =>
      have hcontra := dfs_pruning_contra h_omega h_qpn hv
      dsimp only at hcontra
      cases h1 : cond has3 (isEulerCeilingExceeded true eNum eDen)
          (cond (!has3 && true) (isEulerCeilingExceeded false eNum eDen) false) with
      | true => exact hcontra (Or.inl h1)
      | false =>
        rw [h1, cond_false] at hskel
        cases h2 : Nat.ble (Nat.mul uNum sufNum) (Nat.mul 2 (Nat.mul uDen sufDen)) with
        | true => exact hcontra (Or.inr (Or.inl h2))
        | false =>
          rw [h2, cond_false] at hskel
          cases h3 : cond has3 (Nat.blt (Nat.add count remLen) UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND)
              (cond (!has3 && true)
                (cond (!has5 && true)
                  (Nat.blt (Nat.add count remLen) UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND)
                  (Nat.blt (Nat.add count remLen) UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND))
                false) with
          | true => exact hcontra (Or.inr (Or.inr (Or.inl h3)))
          | false =>
            rw [h3, cond_false] at hskel
            cases h4 : isEarlyOverflow lNum lDen with
            | true => exact hcontra (Or.inr (Or.inr (Or.inr h4)))
            | false =>
              rw [h4, cond_false] at hskel
              cases hskel
    | cons p ps =>
      have hcontra := dfs_pruning_contra h_omega h_qpn hv
      dsimp only at hcontra
      cases h1 : cond has3 (isEulerCeilingExceeded true eNum eDen)
          (cond (!has3 && Nat.blt 3 p) (isEulerCeilingExceeded false eNum eDen) false) with
      | true => exact hcontra (Or.inl h1)
      | false =>
        rw [h1, cond_false] at hskel
        cases h2 : Nat.ble (Nat.mul uNum sufNum) (Nat.mul 2 (Nat.mul uDen sufDen)) with
        | true => exact hcontra (Or.inr (Or.inl h2))
        | false =>
          rw [h2, cond_false] at hskel
          cases h3 : cond has3 (Nat.blt (Nat.add count remLen) UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND)
              (cond (!has3 && Nat.blt 3 p)
                (cond (!has5 && Nat.blt 5 p)
                  (Nat.blt (Nat.add count remLen) UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND)
                  (Nat.blt (Nat.add count remLen) UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND))
                false) with
          | true => exact hcontra (Or.inr (Or.inr (Or.inl h3)))
          | false =>
            rw [h3, cond_false] at hskel
            cases h4 : isEarlyOverflow lNum lDen with
            | true => exact hcontra (Or.inr (Or.inr (Or.inr h4)))
            | false =>
              rw [h4, cond_false] at hskel
              exact dfs_branch_step h_floor h_qpn hv (checkSmoothnessSkeletonAux specs d) hskel
                (fun hv' hrec => ih hv' hrec)

/-! ### Part 8: Main Soundness Theorems -/

private lemma validDFSState_root {N B : ℕ} {primes : List ℕ}
    (h_qpn : IsQuasiperfect N)
    (hpool : checkOddPrimePool B primes = true)
    (h_all_lt : ∀ p ∈ N.primeFactors, p < B) :
    ValidDFSState N primes (prodList primes) (prodPredList primes) primes.length
      [] false false false false 0 1 1 1 1 1 1 := by
  obtain ⟨hnd, hpw, hpr, hcov_pool⟩ := checkOddPrimePool_sound hpool
  refine {
    rest_nd := hnd
    rest_pw := hpw
    chosen_nd := List.nodup_nil
    chosen_lt_rest := by simp
    disj := by simp
    rest_pr := hpr
    chosen_pf := by simp
    cov := fun p hp =>
      Or.inr (hcov_pool p (Nat.prime_of_mem_primeFactors hp) (qpn_prime_odd h_qpn hp) (h_all_lt p hp))
    has3_iff := by simp
    has5_iff := by simp
    v3_spec := by simp
    v7_spec := by simp
    v3f_has3 := by simp
    v7f_has7 := by simp
    count_eq := rfl
    eNum_eq := rfl
    eDen_eq := rfl
    sufNum_eq := rfl
    sufDen_eq := rfl
    remLen_eq := rfl
    uDen_pos := Nat.one_pos
    u_bound := by simp [prodSigma, prodPow]
    lDen_le := by simp [prodPow]
    l_bound := by simp [prodSigma, prodPow]
  }

/-- Pure-kernel soundness theorem for `verifySmoothnessBound`:
    if `verifySmoothnessBound B primes fuel certs = true`, then every quasiperfect
    number `N` has a prime factor `p ≥ B`. -/
@[ualbf_core_theorem]
theorem verifySmoothnessBound_sound
    (h_omega : OmegaBoundsHyp)
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    (B : ℕ) (primes : List ℕ) (fuel : ℕ)
    (certs : BTree SubsetStraddleCert)
    (hcheck : verifySmoothnessBound B primes fuel certs = true) :
    ∀ N : ℕ, IsQuasiperfect N → ∃ p ∈ N.primeFactors, B ≤ p := by
  unfold verifySmoothnessBound at hcheck
  simp only [Bool.and_eq_true] at hcheck
  intro N h_qpn
  by_contra h_no
  push Not at h_no
  exact checkSmoothnessDFS_sound h_omega h_floor h_qpn (validDFSState_root h_qpn hcheck.1 h_no) hcheck.2

/-- Pure-kernel soundness theorem for prefix-sharded smoothness-straddle verification:
    if `checkOddPrimePool B primes = true`, `checkSmoothnessSkeleton primes splitDepth specs = true`,
    and every shard `sp ∈ specs` passes `checkSmoothnessShard`, then every quasiperfect
    number `N` has a prime factor `p ≥ B`. -/
@[ualbf_core_theorem]
theorem verifySmoothnessBoundSharded_sound
    (h_omega : OmegaBoundsHyp)
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    (B : ℕ) (primes : List ℕ) (fuel splitDepth : ℕ)
    (specs : List SmoothnessShardSpec)
    (shardCerts : ℕ → BTree SubsetStraddleCert)
    (hpool : checkOddPrimePool B primes = true)
    (hskel : checkSmoothnessSkeleton primes splitDepth specs = true)
    (hshards : ∀ sp ∈ specs, checkSmoothnessShard fuel sp.state (shardCerts sp.shardId) = true) :
    ∀ N : ℕ, IsQuasiperfect N → ∃ p ∈ N.primeFactors, B ≤ p := by
  intro N h_qpn
  by_contra h_no
  push Not at h_no
  exact checkSmoothnessSkeletonAux_sound h_omega h_floor h_qpn hshards
    (validDFSState_root h_qpn hpool h_no) hskel

/-- Pure-kernel soundness theorem for prefix-sharded incremental fixed-max-prime refutation:
    given explicit non-circular lower bounds `hP1 : pTarget ≤ largestPrimeFactor N` and
    `hP2 : p2Min ≤ secondLargestPrimeFactor N` (with `1 ≤ p2Min`), if
    `checkOddPrimePool pTarget primes = true`, `checkNoPrimesBetween pTarget pNext = true`,
    `checkFixedMaxPrimeSkeleton pTarget p2Min primes splitDepth specs = true`, and every
    shard `sp ∈ specs` passes `checkFixedMaxPrimeShard`, then `pNext ≤ largestPrimeFactor N`. -/
@[ualbf_core_theorem]
theorem verifyFixedMaxPrimeSharded_sound
    (h_omega : OmegaBoundsHyp)
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    (pTarget pNext p2Min : ℕ)
    (primes : List ℕ) (fuel splitDepth : ℕ)
    (specs : List SmoothnessShardSpec)
    (shardCerts : ℕ → BTree SubsetStraddleCert)
    {split17 split7 : Bool}
    (hp2Min_pos : 1 ≤ p2Min)
    (hpool : checkOddPrimePool pTarget primes = true)
    (hgap : checkNoPrimesBetween pTarget pNext = true)
    (hskel : checkFixedMaxPrimeSkeleton pTarget p2Min primes splitDepth specs split17 split7 = true)
    (hshards : ∀ sp ∈ specs,
      checkFixedMaxPrimeShard pTarget p2Min fuel sp.state (shardCerts sp.shardId) split17 split7 =
        true)
    (hdiv3no5 : ∀ N : ℕ, IsQuasiperfect N → 3 ∣ N → ¬(5 ∣ N) → 8 ≤ N.primeFactors.card) :
    ∀ N : ℕ, IsQuasiperfect N →
      pTarget ≤ UALBF.QPN.LargestPrimeFactor.largestPrimeFactor N →
      p2Min ≤ UALBF.QPN.LargestPrimeFactor.secondLargestPrimeFactor N →
      pNext ≤ UALBF.QPN.LargestPrimeFactor.largestPrimeFactor N := by
  unfold checkFixedMaxPrimeSkeleton at hskel
  simp only [Bool.and_eq_true, Nat.blt_eq] at hskel
  obtain ⟨⟨⟨hgt19, _⟩, _⟩, hskelAux⟩ := hskel
  obtain ⟨hgap_lt, hgap_comp⟩ := checkNoPrimesBetween_sound hgap
  intro N h_qpn hP1 hP2
  have hne : UALBF.QPN.LargestPrimeFactor.largestPrimeFactor N ≠ pTarget := by
    intro heq
    exact checkFixedMaxPrimeSkeletonAux_sound h_omega h_floor h_qpn heq hp2Min_pos hP2
      (hdiv3no5 N h_qpn) hshards (fun h => memShardSpec_sound h)
      (validIncDFSState_root h_floor h_qpn hgt19 heq hpool) hskelAux
  have hgt : pTarget < UALBF.QPN.LargestPrimeFactor.largestPrimeFactor N := by omega
  by_contra hlt
  push Not at hlt
  have hpos : 1 ≤ UALBF.QPN.LargestPrimeFactor.largestPrimeFactor N := by omega
  obtain ⟨q, hq_pf, hq_eq⟩ :=
    UALBF.QPN.LargestPrimeFactor.exists_mem_primeFactors_eq_largestPrimeFactor hpos
  have hq_pr : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
  rw [hq_eq] at hq_pr
  exact hgap_comp _ hgt hlt hq_pr

end UALBF.QPN.SmoothnessStraddle
