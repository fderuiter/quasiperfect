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

private lemma checkMultiPrimeSkeletonAux_sound
    {N strippedCount starveNum starveDen fuel depth : ℕ} {useDiv3No5Omega8 : Bool}
    {stripped : Finset ℕ} {specs : List SmoothnessShardSpec}
    {shardCerts : ℕ → BTree SecondLargestSubsetCert}
    {rest : List ℕ} {sufNum sufDen remLen : ℕ} {chosen : List ℕ}
    {has3 has5 v3Fixed4 v7Fixed2 : Bool}
    {count eNum eDen uNum uDen lNum lDen mask bit : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hstripped_sub : stripped ⊆ N.primeFactors)
    (hstripped_card : stripped.card = strippedCount)
    (hstripped_gt5 : ∀ q ∈ stripped, 5 < q)
    (hstarve : starveNum * prodPow N (N.primeFactors \ stripped) <
      starveDen * prodSigma N (N.primeFactors \ stripped))
    (hovf_trap : prodSigma N (N.primeFactors \ stripped) <
      2 * prodPow N (N.primeFactors \ stripped))
    (hdiv3no5 : useDiv3No5Omega8 = true →
      3 ∣ N → ¬(5 ∣ N) → 8 ≤ N.primeFactors.card)
    (hshards : ∀ sp ∈ specs,
      checkMultiPrimeShard strippedCount starveNum starveDen useDiv3No5Omega8
        fuel sp.state (shardCerts sp.shardId) = true)
    (hleaf : ∀ {shardId key : ℕ} {ch : List ℕ} {h3 : Bool} {entries : List Entry}
        {sc : SecondLargestSubsetCert},
      lookupBTree key (shardCerts shardId) = some sc →
      (h3 = true → 3 ∣ N) →
      (∀ q ∈ ch, q ∈ N.primeFactors \ stripped) →
      ValidEntries N entries →
      (entries.map (·.p)).toFinset = N.primeFactors \ stripped →
      checkMultiPrimeTree starveNum starveDen h3 ch entries fuel sc.tree = true →
      False)
    (hv : ValidMPState N stripped rest sufNum sufDen remLen chosen has3 has5 v3Fixed4 v7Fixed2
            count eNum eDen uNum uDen lNum lDen)
    (hskel : checkMultiPrimeSkeletonAux strippedCount starveNum starveDen useDiv3No5Omega8
               specs depth rest sufNum sufDen remLen chosen has3 has5 v3Fixed4 v7Fixed2
               count eNum eDen uNum uDen lNum lDen mask bit = true) :
    False := by
  induction depth generalizing rest sufNum sufDen remLen chosen has3 has5 v3Fixed4 v7Fixed2
      count eNum eDen uNum uDen lNum lDen mask bit with
  | zero =>
    unfold checkMultiPrimeSkeletonAux at hskel
    dsimp only at hskel
    cases rest with
    | nil =>
      have hcontra := mp_dfs_pruning_contra h_qpn hstripped_sub hstripped_card hstripped_gt5
        hstarve hovf_trap hdiv3no5 hv
      dsimp only at hcontra
      cases h1 : cond has3 (isEulerCeilingExceeded true eNum eDen)
          (cond (!has3 && true) (isEulerCeilingExceeded false eNum eDen) false) with
      | true => exact hcontra (Or.inl h1)
      | false =>
        rw [h1, cond_false] at hskel
        cases h2 : Nat.ble (Nat.mul starveDen (Nat.mul uNum sufNum))
            (Nat.mul starveNum (Nat.mul uDen sufDen)) with
        | true => exact hcontra (Or.inr (Or.inl h2))
        | false =>
          rw [h2, cond_false] at hskel
          cases h3 : cond has3
              (cond (useDiv3No5Omega8 && (!has5 && true))
                (Nat.blt (Nat.add (Nat.add count remLen) strippedCount) 8)
                (Nat.blt (Nat.add (Nat.add count remLen) strippedCount) UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND))
              (cond (!has3 && true)
                (cond (!has5 && true)
                  (Nat.blt (Nat.add (Nat.add count remLen) strippedCount) UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND)
                  (Nat.blt (Nat.add (Nat.add count remLen) strippedCount) UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND))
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
              unfold checkMultiPrimeShard at hsh
              rw [← hst_eq] at hsh
              dsimp only at hsh
              rw [← hv.sufNum_eq, ← hv.sufDen_eq, ← hv.remLen_eq] at hsh
              exact checkMultiPrimeDFS_sound h_qpn hstripped_sub hstripped_card hstripped_gt5
                hstarve hovf_trap hdiv3no5 (hleaf (shardId := sp.shardId)) hv hsh
    | cons p ps =>
      have hcontra := mp_dfs_pruning_contra h_qpn hstripped_sub hstripped_card hstripped_gt5
        hstarve hovf_trap hdiv3no5 hv
      dsimp only at hcontra
      cases h1 : cond has3 (isEulerCeilingExceeded true eNum eDen)
          (cond (!has3 && Nat.blt 3 p) (isEulerCeilingExceeded false eNum eDen) false) with
      | true => exact hcontra (Or.inl h1)
      | false =>
        rw [h1, cond_false] at hskel
        cases h2 : Nat.ble (Nat.mul starveDen (Nat.mul uNum sufNum))
            (Nat.mul starveNum (Nat.mul uDen sufDen)) with
        | true => exact hcontra (Or.inr (Or.inl h2))
        | false =>
          rw [h2, cond_false] at hskel
          cases h3 : cond has3
              (cond (useDiv3No5Omega8 && (!has5 && Nat.blt 5 p))
                (Nat.blt (Nat.add (Nat.add count remLen) strippedCount) 8)
                (Nat.blt (Nat.add (Nat.add count remLen) strippedCount) UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND))
              (cond (!has3 && Nat.blt 3 p)
                (cond (!has5 && Nat.blt 5 p)
                  (Nat.blt (Nat.add (Nat.add count remLen) strippedCount) UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND)
                  (Nat.blt (Nat.add (Nat.add count remLen) strippedCount) UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND))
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
              unfold checkMultiPrimeShard at hsh
              rw [← hst_eq] at hsh
              dsimp only at hsh
              rw [← hv.sufNum_eq, ← hv.sufDen_eq, ← hv.remLen_eq] at hsh
              exact checkMultiPrimeDFS_sound h_qpn hstripped_sub hstripped_card hstripped_gt5
                hstarve hovf_trap hdiv3no5 (hleaf (shardId := sp.shardId)) hv hsh
  | succ d ih =>
    unfold checkMultiPrimeSkeletonAux at hskel
    dsimp only at hskel
    cases rest with
    | nil =>
      have hcontra := mp_dfs_pruning_contra h_qpn hstripped_sub hstripped_card hstripped_gt5
        hstarve hovf_trap hdiv3no5 hv
      dsimp only at hcontra
      cases h1 : cond has3 (isEulerCeilingExceeded true eNum eDen)
          (cond (!has3 && true) (isEulerCeilingExceeded false eNum eDen) false) with
      | true => exact hcontra (Or.inl h1)
      | false =>
        rw [h1, cond_false] at hskel
        cases h2 : Nat.ble (Nat.mul starveDen (Nat.mul uNum sufNum))
            (Nat.mul starveNum (Nat.mul uDen sufDen)) with
        | true => exact hcontra (Or.inr (Or.inl h2))
        | false =>
          rw [h2, cond_false] at hskel
          cases h3 : cond has3
              (cond (useDiv3No5Omega8 && (!has5 && true))
                (Nat.blt (Nat.add (Nat.add count remLen) strippedCount) 8)
                (Nat.blt (Nat.add (Nat.add count remLen) strippedCount) UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND))
              (cond (!has3 && true)
                (cond (!has5 && true)
                  (Nat.blt (Nat.add (Nat.add count remLen) strippedCount) UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND)
                  (Nat.blt (Nat.add (Nat.add count remLen) strippedCount) UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND))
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
      have hcontra := mp_dfs_pruning_contra h_qpn hstripped_sub hstripped_card hstripped_gt5
        hstarve hovf_trap hdiv3no5 hv
      dsimp only at hcontra
      cases h1 : cond has3 (isEulerCeilingExceeded true eNum eDen)
          (cond (!has3 && Nat.blt 3 p) (isEulerCeilingExceeded false eNum eDen) false) with
      | true => exact hcontra (Or.inl h1)
      | false =>
        rw [h1, cond_false] at hskel
        cases h2 : Nat.ble (Nat.mul starveDen (Nat.mul uNum sufNum))
            (Nat.mul starveNum (Nat.mul uDen sufDen)) with
        | true => exact hcontra (Or.inr (Or.inl h2))
        | false =>
          rw [h2, cond_false] at hskel
          cases h3 : cond has3
              (cond (useDiv3No5Omega8 && (!has5 && Nat.blt 5 p))
                (Nat.blt (Nat.add (Nat.add count remLen) strippedCount) 8)
                (Nat.blt (Nat.add (Nat.add count remLen) strippedCount) UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND))
              (cond (!has3 && Nat.blt 3 p)
                (cond (!has5 && Nat.blt 5 p)
                  (Nat.blt (Nat.add (Nat.add count remLen) strippedCount) UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND)
                  (Nat.blt (Nat.add (Nat.add count remLen) strippedCount) UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND))
                false) with
          | true => exact hcontra (Or.inr (Or.inr (Or.inl h3)))
          | false =>
            rw [h3, cond_false] at hskel
            cases h4 : isSmallCofactorOverflow lNum lDen with
            | true => exact hcontra (Or.inr (Or.inr (Or.inr h4)))
            | false =>
              rw [h4, cond_false] at hskel
              exact mp_dfs_branch_step h_qpn hv
                (checkMultiPrimeSkeletonAux strippedCount starveNum starveDen useDiv3No5Omega8 specs d)
                hskel (fun hv' hrec => ih hv' hrec)

/-! ### Part 4: Main Unsharded & Sharded Multi-Prime Soundness Theorems -/

private lemma validMPState_root {N B : ℕ} {stripped : Finset ℕ} {primes : List ℕ}
    (h_qpn : IsQuasiperfect N)
    (hpool : checkOddPrimePool B primes = true)
    (h_all_lt : ∀ p ∈ N.primeFactors \ stripped, p < B) :
    ValidMPState N stripped primes (prodList primes) (prodPredList primes) primes.length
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
      have hp_pf := (Finset.mem_sdiff.mp hp).1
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

/-- Pure-kernel soundness theorem for unsharded 0-leaf multi-prime cofactor verification:
    if `checkOddPrimePool B primes = true` and
    `checkMultiPrimeBound strippedCount starveNum starveDen useDiv3No5Omega8 primes fuel BTree.empty = true`,
    then every quasiperfect number `N` with a stripped prime set `stripped ⊆ N.primeFactors`
    of cardinality `strippedCount` (all `> 5`) whose cofactor satisfies the `(starveNum/starveDen, 2)`
    abundancy trap has a cofactor prime `p ∈ N.primeFactors \ stripped` with `B ≤ p`. -/
@[ualbf_core_theorem]
theorem verifyMultiPrimeBound_sound (B strippedCount starveNum starveDen : ℕ)
    (useDiv3No5Omega8 : Bool) (primes : List ℕ) (fuel : ℕ)
    (hpool : checkOddPrimePool B primes = true)
    (hdfs : checkMultiPrimeBound strippedCount starveNum starveDen useDiv3No5Omega8
              primes fuel NumberTheory.ReflectivePrimitives.BTree.empty = true)
    (hdiv3no5 : useDiv3No5Omega8 = true →
      ∀ N : ℕ, IsQuasiperfect N → 3 ∣ N → ¬(5 ∣ N) → 8 ≤ N.primeFactors.card) :
    ∀ N : ℕ, ∀ stripped : Finset ℕ,
      IsQuasiperfect N →
      stripped ⊆ N.primeFactors →
      stripped.card = strippedCount →
      (∀ q ∈ stripped, 5 < q) →
      starveNum * prodPow N (N.primeFactors \ stripped) <
        starveDen * prodSigma N (N.primeFactors \ stripped) →
      prodSigma N (N.primeFactors \ stripped) <
        2 * prodPow N (N.primeFactors \ stripped) →
      ∃ p ∈ N.primeFactors \ stripped, B ≤ p := by
  intro N stripped h_qpn hsub hcard hgt5 hstarve hovf
  by_contra h_no
  push Not at h_no
  exact checkMultiPrimeDFS_sound h_qpn hsub hcard hgt5 hstarve hovf
    (fun h => hdiv3no5 h N h_qpn)
    (fun hlu => by simp [NumberTheory.ReflectivePrimitives.lookupBTree] at hlu)
    (validMPState_root h_qpn hpool h_no) hdfs

/-- Pure-kernel soundness theorem for prefix-sharded multi-prime cofactor verification. -/
@[ualbf_core_theorem]
theorem verifyMultiPrimeBoundSharded_sound (B strippedCount starveNum starveDen : ℕ)
    (useDiv3No5Omega8 : Bool) (primes : List ℕ) (fuel splitDepth : ℕ)
    (specs : List SmoothnessShardSpec)
    (shardCerts : ℕ → BTree SecondLargestSubsetCert)
    (hpool : checkOddPrimePool B primes = true)
    (hskel : checkMultiPrimeSkeleton strippedCount starveNum starveDen useDiv3No5Omega8
               primes splitDepth specs = true)
    (hshards : ∀ sp ∈ specs,
      checkMultiPrimeShard strippedCount starveNum starveDen useDiv3No5Omega8
        fuel sp.state (shardCerts sp.shardId) = true)
    (hdiv3no5 : useDiv3No5Omega8 = true →
      ∀ N : ℕ, IsQuasiperfect N → 3 ∣ N → ¬(5 ∣ N) → 8 ≤ N.primeFactors.card) :
    ∀ N : ℕ, ∀ stripped : Finset ℕ,
      IsQuasiperfect N →
      stripped ⊆ N.primeFactors →
      stripped.card = strippedCount →
      (∀ q ∈ stripped, 5 < q) →
      starveNum * prodPow N (N.primeFactors \ stripped) <
        starveDen * prodSigma N (N.primeFactors \ stripped) →
      prodSigma N (N.primeFactors \ stripped) <
        2 * prodPow N (N.primeFactors \ stripped) →
      (∀ {shardId key : ℕ} {ch : List ℕ} {h3 : Bool} {entries : List Entry}
          {sc : SecondLargestSubsetCert},
        lookupBTree key (shardCerts shardId) = some sc →
        (h3 = true → 3 ∣ N) →
        (∀ q ∈ ch, q ∈ N.primeFactors \ stripped) →
        ValidEntries N entries →
        (entries.map (·.p)).toFinset = N.primeFactors \ stripped →
        checkMultiPrimeTree starveNum starveDen h3 ch entries fuel sc.tree = true →
        False) →
      ∃ p ∈ N.primeFactors \ stripped, B ≤ p := by
  intro N stripped h_qpn hsub hcard hgt5 hstarve hovf hleaf
  by_contra h_no
  push Not at h_no
  exact checkMultiPrimeSkeletonAux_sound h_qpn hsub hcard hgt5 hstarve hovf
    (fun h => hdiv3no5 h N h_qpn) hshards hleaf
    (validMPState_root h_qpn hpool h_no) hskel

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
  have htrap := abundancy_trap_small_cofactor h_qpn hP hP_ge
  have hsdiff : N.primeFactors \ ({P} : Finset ℕ) = N.primeFactors.erase P :=
    Finset.sdiff_singleton_eq_erase P N.primeFactors
  have hsub : ({P} : Finset ℕ) ⊆ N.primeFactors := Finset.singleton_subset_iff.mpr hP
  have hgt5 : ∀ q ∈ ({P} : Finset ℕ), 5 < q := fun q hq => by
    rw [Finset.mem_singleton.mp hq]; omega
  obtain ⟨p, hp_mem, hp_ge⟩ :=
    verifyMultiPrimeBoundSharded_sound B 1 192 97 false primes fuel splitDepth specs shardCerts
      hpool hskel hshards (fun h => by cases h) N {P} h_qpn hsub (Finset.card_singleton P) hgt5
      (hsdiff.symm ▸ htrap.1) (hsdiff.symm ▸ htrap.2)
      (fun _ h3 hch hv hfull htree => by
        rw [hsdiff] at hch hfull
        exact checkSecondLargestTree_sound h_qpn hP hP_ge h3 hch hv hfull htree)
  rw [hsdiff] at hp_mem
  exact ⟨p, hp_mem, hp_ge⟩

end UALBF.QPN.SecondLargest
