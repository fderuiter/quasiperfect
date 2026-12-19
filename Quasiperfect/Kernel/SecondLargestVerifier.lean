import Quasiperfect.Kernel.SecondLargestVerifier.DFS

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

private lemma checkSecondLargestSkeletonAux_sound
    {N P fuel depth : ℕ} {specs : List SmoothnessShardSpec}
    {shardCerts : ℕ → BTree SecondLargestSubsetCert}
    {rest : List ℕ} {sufNum sufDen remLen : ℕ} {chosen : List ℕ}
    {has3 has5 v3Fixed4 v7Fixed2 : Bool}
    {count eNum eDen uNum uDen lNum lDen mask bit : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hP : P ∈ N.primeFactors)
    (hP_ge : 97 ≤ P)
    (hshards : ∀ sp ∈ specs, checkSecondLargestShard fuel sp.state (shardCerts sp.shardId) = true)
    (hv : ValidSLState N P rest sufNum sufDen remLen chosen has3 has5 v3Fixed4 v7Fixed2
            count eNum eDen uNum uDen lNum lDen)
    (hskel : checkSecondLargestSkeletonAux specs depth rest sufNum sufDen remLen chosen
               has3 has5 v3Fixed4 v7Fixed2 count eNum eDen uNum uDen lNum lDen mask bit = true) :
    False := by
  induction depth generalizing rest sufNum sufDen remLen chosen has3 has5 v3Fixed4 v7Fixed2
      count eNum eDen uNum uDen lNum lDen mask bit with
  | zero =>
    unfold checkSecondLargestSkeletonAux at hskel
    dsimp only at hskel
    cases rest with
    | nil =>
      have hcontra := sl_dfs_pruning_contra h_qpn hP hP_ge hv
      dsimp only at hcontra
      cases h1 : cond has3 (isEulerCeilingExceeded true eNum eDen)
          (cond (!has3 && true) (isEulerCeilingExceeded false eNum eDen) false) with
      | true => exact hcontra (Or.inl h1)
      | false =>
        rw [h1, cond_false] at hskel
        cases h2 : Nat.ble (Nat.mul 97 (Nat.mul uNum sufNum)) (Nat.mul 192 (Nat.mul uDen sufDen)) with
        | true => exact hcontra (Or.inr (Or.inl h2))
        | false =>
          rw [h2, cond_false] at hskel
          cases h3 : cond has3 (Nat.blt (Nat.add (Nat.add count remLen) 1) UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND)
              (cond (!has3 && true)
                (cond (!has5 && true)
                  (Nat.blt (Nat.add (Nat.add count remLen) 1) UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND)
                  (Nat.blt (Nat.add (Nat.add count remLen) 1) UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND))
                false) with
          | true => exact hcontra (Or.inr (Or.inr (Or.inl h3)))
          | false =>
            rw [h3, cond_false] at hskel
            cases h4 : isSmallCofactorOverflow lNum lDen with
            | true => exact hcontra (Or.inr (Or.inr (Or.inr h4)))
            | false =>
              rw [h4, cond_false] at hskel
              obtain ⟨sp, hsp_mem, hst_eq⟩ := memShardSpec_sound hskel
              have hsh := hshards sp hsp_mem
              unfold checkSecondLargestShard at hsh
              rw [← hst_eq] at hsh
              dsimp only at hsh
              rw [← hv.sufNum_eq, ← hv.sufDen_eq, ← hv.remLen_eq] at hsh
              exact checkSecondLargestDFS_sound h_qpn hP hP_ge hv hsh
    | cons p ps =>
      have hcontra := sl_dfs_pruning_contra h_qpn hP hP_ge hv
      dsimp only at hcontra
      cases h1 : cond has3 (isEulerCeilingExceeded true eNum eDen)
          (cond (!has3 && Nat.blt 3 p) (isEulerCeilingExceeded false eNum eDen) false) with
      | true => exact hcontra (Or.inl h1)
      | false =>
        rw [h1, cond_false] at hskel
        cases h2 : Nat.ble (Nat.mul 97 (Nat.mul uNum sufNum)) (Nat.mul 192 (Nat.mul uDen sufDen)) with
        | true => exact hcontra (Or.inr (Or.inl h2))
        | false =>
          rw [h2, cond_false] at hskel
          cases h3 : cond has3 (Nat.blt (Nat.add (Nat.add count remLen) 1) UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND)
              (cond (!has3 && Nat.blt 3 p)
                (cond (!has5 && Nat.blt 5 p)
                  (Nat.blt (Nat.add (Nat.add count remLen) 1) UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND)
                  (Nat.blt (Nat.add (Nat.add count remLen) 1) UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND))
                false) with
          | true => exact hcontra (Or.inr (Or.inr (Or.inl h3)))
          | false =>
            rw [h3, cond_false] at hskel
            cases h4 : isSmallCofactorOverflow lNum lDen with
            | true => exact hcontra (Or.inr (Or.inr (Or.inr h4)))
            | false =>
              rw [h4, cond_false] at hskel
              obtain ⟨sp, hsp_mem, hst_eq⟩ := memShardSpec_sound hskel
              have hsh := hshards sp hsp_mem
              unfold checkSecondLargestShard at hsh
              rw [← hst_eq] at hsh
              dsimp only at hsh
              rw [← hv.sufNum_eq, ← hv.sufDen_eq, ← hv.remLen_eq] at hsh
              exact checkSecondLargestDFS_sound h_qpn hP hP_ge hv hsh
  | succ d ih =>
    unfold checkSecondLargestSkeletonAux at hskel
    dsimp only at hskel
    cases rest with
    | nil =>
      have hcontra := sl_dfs_pruning_contra h_qpn hP hP_ge hv
      dsimp only at hcontra
      cases h1 : cond has3 (isEulerCeilingExceeded true eNum eDen)
          (cond (!has3 && true) (isEulerCeilingExceeded false eNum eDen) false) with
      | true => exact hcontra (Or.inl h1)
      | false =>
        rw [h1, cond_false] at hskel
        cases h2 : Nat.ble (Nat.mul 97 (Nat.mul uNum sufNum)) (Nat.mul 192 (Nat.mul uDen sufDen)) with
        | true => exact hcontra (Or.inr (Or.inl h2))
        | false =>
          rw [h2, cond_false] at hskel
          cases h3 : cond has3 (Nat.blt (Nat.add (Nat.add count remLen) 1) UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND)
              (cond (!has3 && true)
                (cond (!has5 && true)
                  (Nat.blt (Nat.add (Nat.add count remLen) 1) UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND)
                  (Nat.blt (Nat.add (Nat.add count remLen) 1) UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND))
                false) with
          | true => exact hcontra (Or.inr (Or.inr (Or.inl h3)))
          | false =>
            rw [h3, cond_false] at hskel
            cases h4 : isSmallCofactorOverflow lNum lDen with
            | true => exact hcontra (Or.inr (Or.inr (Or.inr h4)))
            | false =>
              rw [h4, cond_false] at hskel
              cases hskel
    | cons p ps =>
      have hcontra := sl_dfs_pruning_contra h_qpn hP hP_ge hv
      dsimp only at hcontra
      cases h1 : cond has3 (isEulerCeilingExceeded true eNum eDen)
          (cond (!has3 && Nat.blt 3 p) (isEulerCeilingExceeded false eNum eDen) false) with
      | true => exact hcontra (Or.inl h1)
      | false =>
        rw [h1, cond_false] at hskel
        cases h2 : Nat.ble (Nat.mul 97 (Nat.mul uNum sufNum)) (Nat.mul 192 (Nat.mul uDen sufDen)) with
        | true => exact hcontra (Or.inr (Or.inl h2))
        | false =>
          rw [h2, cond_false] at hskel
          cases h3 : cond has3 (Nat.blt (Nat.add (Nat.add count remLen) 1) UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND)
              (cond (!has3 && Nat.blt 3 p)
                (cond (!has5 && Nat.blt 5 p)
                  (Nat.blt (Nat.add (Nat.add count remLen) 1) UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND)
                  (Nat.blt (Nat.add (Nat.add count remLen) 1) UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND))
                false) with
          | true => exact hcontra (Or.inr (Or.inr (Or.inl h3)))
          | false =>
            rw [h3, cond_false] at hskel
            cases h4 : isSmallCofactorOverflow lNum lDen with
            | true => exact hcontra (Or.inr (Or.inr (Or.inr h4)))
            | false =>
              rw [h4, cond_false] at hskel
              exact sl_dfs_branch_step h_qpn hv (checkSecondLargestSkeletonAux specs d) hskel
                (fun hv' hrec => ih hv' hrec)

/-! ### Part 4: Main Sharded Soundness Theorem -/

private lemma validSLState_root {N P B : ℕ} {primes : List ℕ}
    (h_qpn : IsQuasiperfect N)
    (hpool : checkOddPrimePool B primes = true)
    (h_all_lt : ∀ p ∈ N.primeFactors.erase P, p < B) :
    ValidSLState N P primes (prodList primes) (prodPredList primes) primes.length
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
      have hp_pf := Finset.mem_of_mem_erase hp
      Or.inr (hcov_pool p (Nat.prime_of_mem_primeFactors hp_pf) (qpn_prime_odd h_qpn hp_pf) (h_all_lt p hp))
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
    lDen_pos := Nat.one_pos
    l_bound := by simp [prodSigma, prodPow]
  }

/-- Pure-kernel soundness theorem for prefix-sharded second-largest prime factor verification:
    if `checkOddPrimePool B primes = true`, `checkSecondLargestSkeleton primes splitDepth specs = true`,
    and every shard `sp ∈ specs` passes `checkSecondLargestShard`, then every quasiperfect
    number `N` with a prime factor `P ≥ 97` has another prime factor `p ∈ N.primeFactors.erase P`
    satisfying `B ≤ p`. -/
@[ualbf_core_theorem]
theorem verifySecondLargestBoundSharded_sound (B : ℕ) (primes : List ℕ) (fuel splitDepth : ℕ)
    (specs : List SmoothnessShardSpec)
    (shardCerts : ℕ → BTree SecondLargestSubsetCert)
    (hpool : checkOddPrimePool B primes = true)
    (hskel : checkSecondLargestSkeleton primes splitDepth specs = true)
    (hshards : ∀ sp ∈ specs, checkSecondLargestShard fuel sp.state (shardCerts sp.shardId) = true) :
    ∀ N P : ℕ, IsQuasiperfect N → P ∈ N.primeFactors → 97 ≤ P →
      ∃ p ∈ N.primeFactors.erase P, B ≤ p := by
  intro N P h_qpn hP hP_ge
  by_contra h_no
  push Not at h_no
  exact checkSecondLargestSkeletonAux_sound h_qpn hP hP_ge hshards
    (validSLState_root h_qpn hpool h_no) hskel

end UALBF.QPN.SecondLargest
