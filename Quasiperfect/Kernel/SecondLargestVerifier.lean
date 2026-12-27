import Quasiperfect.Kernel.SecondLargestVerifier.DFS

namespace UALBF.QPN.SecondLargest

open UALBF
open NumberTheory.ReflectivePrimitives hiding cond_eq_ite BTree prodList prodPredList lookupBTree memNat
open UALBF.QPN.AbundancyBound
open UALBF.QPN.BasicProperties
open UALBF.QPN.HagisCohen hiding BTree prodList prodPredList lookupBTree Entry ValidEntries updateEntry lDenOf lNumOf uDenOf uNumOf
open UALBF.QPN.Obstruction
open UALBF.QPN.PrasadSunitha
open UALBF.QPN.ReflectiveCertSoundness hiding ValidEntries
open UALBF.QPN.SmoothnessStraddle
open UALBF.QPN.Valuation

private lemma memNat_eq_true_iff (x : ℕ) :
    ∀ l : List ℕ, SmoothnessStraddle.memNat x l = true ↔ x ∈ l
  | [] => by simp [SmoothnessStraddle.memNat, NumberTheory.ReflectivePrimitives.memNat]
  | y :: ys => by
    change cond (Nat.beq x y) true (SmoothnessStraddle.memNat x ys) = true ↔ x ∈ y :: ys
    rw [cond_eq_ite]
    split_ifs with hxy
    · simp [Nat.beq_eq.mp hxy]
    · simp [memNat_eq_true_iff x ys, show x ≠ y from fun h => hxy (Nat.beq_eq.mpr h)]

private lemma validMPState_memNat_eq {N : ℕ} {stripped : Finset ℕ}
    {rest : List ℕ} {sufNum sufDen remLen : ℕ} {chosen : List ℕ}
    {has3 has5 has7 has11 has19 v3Fixed4 v7Fixed2 : Bool}
    {count eNum eDen uNum uDen lNum lDen : ℕ}
    (hv : ValidMPState N stripped rest sufNum sufDen remLen chosen
            has3 has5 has7 has11 has19 v3Fixed4 v7Fixed2
            count eNum eDen uNum uDen lNum lDen) :
    SmoothnessStraddle.memNat 7 chosen = has7 ∧
    SmoothnessStraddle.memNat 11 chosen = has11 ∧
    SmoothnessStraddle.memNat 19 chosen = has19 := by
  refine ⟨?_, ?_, ?_⟩
  · cases h : has7 with
    | true => exact (memNat_eq_true_iff 7 chosen).mpr (hv.has7_iff.mp h)
    | false =>
      cases hm : SmoothnessStraddle.memNat 7 chosen with
      | false => rfl
      | true =>
        have h7 := (memNat_eq_true_iff 7 chosen).mp hm
        have := hv.has7_iff.mpr h7
        rw [h] at this; cases this
  · cases h : has11 with
    | true => exact (memNat_eq_true_iff 11 chosen).mpr (hv.has11_iff.mp h)
    | false =>
      cases hm : SmoothnessStraddle.memNat 11 chosen with
      | false => rfl
      | true =>
        have h11 := (memNat_eq_true_iff 11 chosen).mp hm
        have := hv.has11_iff.mpr h11
        rw [h] at this; cases this
  · cases h : has19 with
    | true => exact (memNat_eq_true_iff 19 chosen).mpr (hv.has19_iff.mp h)
    | false =>
      cases hm : SmoothnessStraddle.memNat 19 chosen with
      | false => rfl
      | true =>
        have h19 := (memNat_eq_true_iff 19 chosen).mp hm
        have := hv.has19_iff.mpr h19
        rw [h] at this; cases this

private lemma checkMultiPrimeSkeletonAux_sound
    {N strippedCount p1Min starveNum starveDen fuel depth : ℕ} {useDiv3No5Omega8 : Bool}
    {stripped : Finset ℕ} {specs : List SmoothnessShardSpec}
    {shardCerts : ℕ → BTree SecondLargestSubsetCert}
    {rest : List ℕ} {sufNum sufDen remLen : ℕ} {chosen : List ℕ}
    {has3 has5 has7 has11 has19 v3Fixed4 v7Fixed2 : Bool}
    {count eNum eDen uNum uDen lNum lDen mask bit : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hstripped_sub : stripped ⊆ N.primeFactors)
    (hstripped_card : stripped.card = strippedCount)
    (hstripped_ge : ∀ q ∈ stripped, p1Min ≤ q)
    (hstarve : starveNum * prodPow N (N.primeFactors \ stripped) <
      starveDen * prodSigma N (N.primeFactors \ stripped))
    (hovf_trap : prodSigma N (N.primeFactors \ stripped) <
      2 * prodPow N (N.primeFactors \ stripped))
    (hdiv3no5 : useDiv3No5Omega8 = true →
      3 ∣ N → ¬(5 ∣ N) → 8 ≤ N.primeFactors.card)
    (hshards : ∀ sp ∈ specs,
      checkMultiPrimeShard strippedCount p1Min starveNum starveDen useDiv3No5Omega8
        fuel sp.state (shardCerts sp.shardId) = true)
    (hleaf : ∀ {shardId key : ℕ} {ch : List ℕ} {h3 : Bool} {entries : List Entry}
        {sc : SecondLargestSubsetCert},
      lookupBTree key (shardCerts shardId) = some sc →
      (h3 = true → 3 ∣ N) →
      (∀ q ∈ ch, q ∈ N.primeFactors \ stripped) →
      ValidEntries N entries →
      (entries.map (·.p)).toFinset = N.primeFactors \ stripped →
      checkMultiPrimeTree strippedCount p1Min starveNum starveDen h3 ch entries fuel sc.tree = true →
      False)
    (hv : ValidMPState N stripped rest sufNum sufDen remLen chosen
            has3 has5 has7 has11 has19 v3Fixed4 v7Fixed2
            count eNum eDen uNum uDen lNum lDen)
    (hskel : checkMultiPrimeSkeletonAux strippedCount p1Min starveNum starveDen useDiv3No5Omega8
               specs depth rest sufNum sufDen remLen chosen
               has3 has5 has7 has11 has19 v3Fixed4 v7Fixed2
               count eNum eDen uNum uDen lNum lDen mask bit = true) :
    False := by
  induction depth generalizing rest sufNum sufDen remLen chosen
      has3 has5 has7 has11 has19 v3Fixed4 v7Fixed2
      count eNum eDen uNum uDen lNum lDen mask bit with
  | zero =>
    unfold checkMultiPrimeSkeletonAux at hskel
    dsimp only at hskel
    cases rest with
    | nil =>
      have hcontra := mp_dfs_pruning_contra h_qpn hstripped_sub hstripped_card hstripped_ge
        hstarve hovf_trap hdiv3no5 hv
      dsimp only at hcontra
      cases h1 : isEulerCeilingExceeded5 has3
          (!has3 && Nat.blt 3 p1Min && true)
          (!has5 && Nat.blt 5 p1Min && true)
          (!has7 && Nat.blt 7 p1Min && true) has11 has19 eNum eDen with
      | true => exact hcontra (Or.inl h1)
      | false =>
        rw [h1, cond_false] at hskel
        cases h2 : Nat.ble (Nat.mul starveDen (Nat.mul uNum sufNum))
            (Nat.mul starveNum (Nat.mul uDen sufDen)) with
        | true => exact hcontra (Or.inr (Or.inl h2))
        | false =>
          rw [h2, cond_false] at hskel
          cases h3 : cond has3
              (cond (useDiv3No5Omega8 && (!has5 && Nat.blt 5 p1Min && true))
                (Nat.blt (Nat.add (Nat.add count remLen) strippedCount) 8)
                (Nat.blt (Nat.add (Nat.add count remLen) strippedCount) UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND))
              (cond (!has3 && Nat.blt 3 p1Min && true)
                (cond (!has5 && Nat.blt 5 p1Min && true)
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
              obtain ⟨hm7, hm11, hm19⟩ := validMPState_memNat_eq hv
              rw [← hv.sufNum_eq, ← hv.sufDen_eq, ← hv.remLen_eq, hm7, hm11, hm19] at hsh
              exact checkMultiPrimeDFS_sound h_qpn hstripped_sub hstripped_card hstripped_ge
                hstarve hovf_trap hdiv3no5 (hleaf (shardId := sp.shardId)) hv hsh
    | cons p ps =>
      have hcontra := mp_dfs_pruning_contra h_qpn hstripped_sub hstripped_card hstripped_ge
        hstarve hovf_trap hdiv3no5 hv
      dsimp only at hcontra
      cases h1 : isEulerCeilingExceeded5 has3
          (!has3 && Nat.blt 3 p1Min && Nat.blt 3 p)
          (!has5 && Nat.blt 5 p1Min && Nat.blt 5 p)
          (!has7 && Nat.blt 7 p1Min && Nat.blt 7 p) has11 has19 eNum eDen with
      | true => exact hcontra (Or.inl h1)
      | false =>
        rw [h1, cond_false] at hskel
        cases h2 : Nat.ble (Nat.mul starveDen (Nat.mul uNum sufNum))
            (Nat.mul starveNum (Nat.mul uDen sufDen)) with
        | true => exact hcontra (Or.inr (Or.inl h2))
        | false =>
          rw [h2, cond_false] at hskel
          cases h3 : cond has3
              (cond (useDiv3No5Omega8 && (!has5 && Nat.blt 5 p1Min && Nat.blt 5 p))
                (Nat.blt (Nat.add (Nat.add count remLen) strippedCount) 8)
                (Nat.blt (Nat.add (Nat.add count remLen) strippedCount) UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND))
              (cond (!has3 && Nat.blt 3 p1Min && Nat.blt 3 p)
                (cond (!has5 && Nat.blt 5 p1Min && Nat.blt 5 p)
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
              obtain ⟨hm7, hm11, hm19⟩ := validMPState_memNat_eq hv
              rw [← hv.sufNum_eq, ← hv.sufDen_eq, ← hv.remLen_eq, hm7, hm11, hm19] at hsh
              exact checkMultiPrimeDFS_sound h_qpn hstripped_sub hstripped_card hstripped_ge
                hstarve hovf_trap hdiv3no5 (hleaf (shardId := sp.shardId)) hv hsh
  | succ d ih =>
    unfold checkMultiPrimeSkeletonAux at hskel
    dsimp only at hskel
    cases rest with
    | nil =>
      have hcontra := mp_dfs_pruning_contra h_qpn hstripped_sub hstripped_card hstripped_ge
        hstarve hovf_trap hdiv3no5 hv
      dsimp only at hcontra
      cases h1 : isEulerCeilingExceeded5 has3
          (!has3 && Nat.blt 3 p1Min && true)
          (!has5 && Nat.blt 5 p1Min && true)
          (!has7 && Nat.blt 7 p1Min && true) has11 has19 eNum eDen with
      | true => exact hcontra (Or.inl h1)
      | false =>
        rw [h1, cond_false] at hskel
        cases h2 : Nat.ble (Nat.mul starveDen (Nat.mul uNum sufNum))
            (Nat.mul starveNum (Nat.mul uDen sufDen)) with
        | true => exact hcontra (Or.inr (Or.inl h2))
        | false =>
          rw [h2, cond_false] at hskel
          cases h3 : cond has3
              (cond (useDiv3No5Omega8 && (!has5 && Nat.blt 5 p1Min && true))
                (Nat.blt (Nat.add (Nat.add count remLen) strippedCount) 8)
                (Nat.blt (Nat.add (Nat.add count remLen) strippedCount) UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND))
              (cond (!has3 && Nat.blt 3 p1Min && true)
                (cond (!has5 && Nat.blt 5 p1Min && true)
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
      have hcontra := mp_dfs_pruning_contra h_qpn hstripped_sub hstripped_card hstripped_ge
        hstarve hovf_trap hdiv3no5 hv
      dsimp only at hcontra
      cases h1 : isEulerCeilingExceeded5 has3
          (!has3 && Nat.blt 3 p1Min && Nat.blt 3 p)
          (!has5 && Nat.blt 5 p1Min && Nat.blt 5 p)
          (!has7 && Nat.blt 7 p1Min && Nat.blt 7 p) has11 has19 eNum eDen with
      | true => exact hcontra (Or.inl h1)
      | false =>
        rw [h1, cond_false] at hskel
        cases h2 : Nat.ble (Nat.mul starveDen (Nat.mul uNum sufNum))
            (Nat.mul starveNum (Nat.mul uDen sufDen)) with
        | true => exact hcontra (Or.inr (Or.inl h2))
        | false =>
          rw [h2, cond_false] at hskel
          cases h3 : cond has3
              (cond (useDiv3No5Omega8 && (!has5 && Nat.blt 5 p1Min && Nat.blt 5 p))
                (Nat.blt (Nat.add (Nat.add count remLen) strippedCount) 8)
                (Nat.blt (Nat.add (Nat.add count remLen) strippedCount) UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND))
              (cond (!has3 && Nat.blt 3 p1Min && Nat.blt 3 p)
                (cond (!has5 && Nat.blt 5 p1Min && Nat.blt 5 p)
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
                (checkMultiPrimeSkeletonAux strippedCount p1Min starveNum starveDen useDiv3No5Omega8 specs d)
                hskel (fun hv' hrec => ih hv' hrec)

/-! ### Part 4: Main Unsharded & Sharded Multi-Prime Soundness Theorems -/

private lemma validMPState_root {N B : ℕ} {stripped : Finset ℕ} {primes : List ℕ}
    (h_qpn : IsQuasiperfect N)
    (hpool : checkOddPrimePool B primes = true)
    (h_all_lt : ∀ p ∈ N.primeFactors \ stripped, p < B) :
    ValidMPState N stripped primes (prodList primes) (prodPredList primes) primes.length
      [] false false false false false false false 0 1 1 1 1 1 1 := by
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
    has7_iff := by simp
    has11_iff := by simp
    has19_iff := by simp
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
    `checkMultiPrimeBound strippedCount p1Min starveNum starveDen useDiv3No5Omega8 primes fuel BTree.empty = true`,
    then every quasiperfect number `N` with a stripped prime set `stripped ⊆ N.primeFactors`
    of cardinality `strippedCount` (all `≥ p1Min`) whose cofactor satisfies the `(starveNum/starveDen, 2)`
    abundancy trap has a cofactor prime `p ∈ N.primeFactors \ stripped` with `B ≤ p`. -/
@[ualbf_core_theorem]
theorem verifyMultiPrimeBound_sound (B strippedCount p1Min starveNum starveDen : ℕ)
    (useDiv3No5Omega8 : Bool) (primes : List ℕ) (fuel : ℕ)
    (hpool : checkOddPrimePool B primes = true)
    (hdfs : checkMultiPrimeBound strippedCount p1Min starveNum starveDen useDiv3No5Omega8
              primes fuel NumberTheory.ReflectivePrimitives.BTree.empty = true)
    (hdiv3no5 : useDiv3No5Omega8 = true →
      ∀ N : ℕ, IsQuasiperfect N → 3 ∣ N → ¬(5 ∣ N) → 8 ≤ N.primeFactors.card) :
    ∀ N : ℕ, ∀ stripped : Finset ℕ,
      IsQuasiperfect N →
      stripped ⊆ N.primeFactors →
      stripped.card = strippedCount →
      (∀ q ∈ stripped, p1Min ≤ q) →
      starveNum * prodPow N (N.primeFactors \ stripped) <
        starveDen * prodSigma N (N.primeFactors \ stripped) →
      prodSigma N (N.primeFactors \ stripped) <
        2 * prodPow N (N.primeFactors \ stripped) →
      ∃ p ∈ N.primeFactors \ stripped, B ≤ p := by
  intro N stripped h_qpn hsub hcard hge hstarve hovf
  by_contra h_no
  push Not at h_no
  exact checkMultiPrimeDFS_sound h_qpn hsub hcard hge hstarve hovf
    (fun h => hdiv3no5 h N h_qpn)
    (fun hlu => by simp [NumberTheory.ReflectivePrimitives.lookupBTree] at hlu)
    (validMPState_root h_qpn hpool h_no) hdfs

/-- Pure-kernel soundness theorem for prefix-sharded multi-prime cofactor verification. -/
@[ualbf_core_theorem]
theorem verifyMultiPrimeBoundSharded_sound (B strippedCount p1Min starveNum starveDen : ℕ)
    (useDiv3No5Omega8 : Bool) (primes : List ℕ) (fuel splitDepth : ℕ)
    (specs : List SmoothnessShardSpec)
    (shardCerts : ℕ → BTree SecondLargestSubsetCert)
    (hpool : checkOddPrimePool B primes = true)
    (hskel : checkMultiPrimeSkeleton strippedCount p1Min starveNum starveDen useDiv3No5Omega8
               primes splitDepth specs = true)
    (hshards : ∀ sp ∈ specs,
      checkMultiPrimeShard strippedCount p1Min starveNum starveDen useDiv3No5Omega8
        fuel sp.state (shardCerts sp.shardId) = true)
    (hdiv3no5 : useDiv3No5Omega8 = true →
      ∀ N : ℕ, IsQuasiperfect N → 3 ∣ N → ¬(5 ∣ N) → 8 ≤ N.primeFactors.card) :
    ∀ N : ℕ, ∀ stripped : Finset ℕ,
      IsQuasiperfect N →
      stripped ⊆ N.primeFactors →
      stripped.card = strippedCount →
      (∀ q ∈ stripped, p1Min ≤ q) →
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
        checkMultiPrimeTree strippedCount p1Min starveNum starveDen h3 ch entries fuel sc.tree = true →
        False) →
      ∃ p ∈ N.primeFactors \ stripped, B ≤ p := by
  intro N stripped h_qpn hsub hcard hge hstarve hovf hleaf
  by_contra h_no
  push Not at h_no
  exact checkMultiPrimeSkeletonAux_sound h_qpn hsub hcard hge hstarve hovf
    (fun h => hdiv3no5 h N h_qpn) hshards hleaf
    (validMPState_root h_qpn hpool h_no) hskel

/-- Pure-kernel soundness theorem for prefix-sharded second-largest prime factor verification:
    for arbitrary `(p1Min, starveNum, starveDen)` satisfying `2 ≤ p1Min`, `0 < starveDen`,
    and `starveNum * p1Min ≤ 2 * (p1Min - 1) * starveDen`, if `checkOddPrimePool B primes = true`,
    `checkSecondLargestSkeleton p1Min starveNum starveDen primes splitDepth specs = true`,
    and every shard `sp ∈ specs` passes `checkSecondLargestShard p1Min starveNum starveDen`,
    then every quasiperfect number `N` with a prime factor `P ≥ p1Min` has another prime
    factor `p ∈ N.primeFactors.erase P` satisfying `B ≤ p`. -/
@[ualbf_core_theorem]
theorem verifySecondLargestBoundSharded_sound (B p1Min starveNum starveDen : ℕ)
    (primes : List ℕ) (fuel splitDepth : ℕ)
    (specs : List SmoothnessShardSpec)
    (shardCerts : ℕ → BTree SecondLargestSubsetCert)
    (hp1Min : 2 ≤ p1Min)
    (hstarveDen : 0 < starveDen)
    (hstarve_ratio : starveNum * p1Min ≤ 2 * (p1Min - 1) * starveDen)
    (hpool : checkOddPrimePool B primes = true)
    (hskel : checkSecondLargestSkeleton p1Min starveNum starveDen primes splitDepth specs = true)
    (hshards : ∀ sp ∈ specs,
      checkSecondLargestShard p1Min starveNum starveDen fuel sp.state (shardCerts sp.shardId) = true)
    (hdiv3no5 : ∀ N : ℕ, IsQuasiperfect N → 3 ∣ N → ¬(5 ∣ N) → 8 ≤ N.primeFactors.card) :
    ∀ N P : ℕ, IsQuasiperfect N → P ∈ N.primeFactors → p1Min ≤ P →
      ∃ p ∈ N.primeFactors.erase P, B ≤ p := by
  intro N P h_qpn hP hP_ge
  have htrap := abundancy_trap_small_cofactor h_qpn hP hp1Min hP_ge hstarveDen hstarve_ratio
  have hsdiff : N.primeFactors \ ({P} : Finset ℕ) = N.primeFactors.erase P :=
    Finset.sdiff_singleton_eq_erase P N.primeFactors
  have hsub : ({P} : Finset ℕ) ⊆ N.primeFactors := Finset.singleton_subset_iff.mpr hP
  have hge : ∀ q ∈ ({P} : Finset ℕ), p1Min ≤ q := fun q hq => by
    rw [Finset.mem_singleton.mp hq]; exact hP_ge
  obtain ⟨p, hp_mem, hp_ge⟩ :=
    verifyMultiPrimeBoundSharded_sound B 1 p1Min starveNum starveDen true primes fuel splitDepth
      specs shardCerts hpool hskel hshards (fun _ => hdiv3no5) N {P} h_qpn hsub
      (Finset.card_singleton P) hge (hsdiff.symm ▸ htrap.1) (hsdiff.symm ▸ htrap.2)
      (fun _ h3 hch hv hfull htree => by
        rw [hsdiff] at hch hfull
        unfold checkMultiPrimeTree at htree
        exact checkSecondLargestTree_sound h_qpn hP hp1Min hP_ge hstarveDen hstarve_ratio
          h3 hch hv hfull htree)
  rw [hsdiff] at hp_mem
  exact ⟨p, hp_mem, hp_ge⟩

/-- Pure-kernel soundness theorem for unsharded two-prime cofactor verification with
    `.p2Interval` pair-trapping leaf certificates (`stripped = {P1, P2}` with `P2 < P1`). -/
@[ualbf_core_theorem]
theorem verifyTwoPrimeBound_sound (B p2Min starveNum starveDen : ℕ)
    (useDiv3No5Omega8 : Bool) (primes : List ℕ) (fuel : ℕ)
    (certs : BTree SecondLargestSubsetCert)
    (hpool : checkOddPrimePool B primes = true)
    (hdfs : checkMultiPrimeBound 2 p2Min starveNum starveDen useDiv3No5Omega8
              primes fuel certs = true)
    (hdiv3no5 : useDiv3No5Omega8 = true →
      ∀ N : ℕ, IsQuasiperfect N → 3 ∣ N → ¬(5 ∣ N) → 8 ≤ N.primeFactors.card) :
    ∀ N P1 P2 : ℕ,
      IsQuasiperfect N →
      P1 ∈ N.primeFactors →
      P2 ∈ N.primeFactors →
      P2 < P1 →
      p2Min ≤ P2 →
      starveNum * prodPow N (N.primeFactors \ {P1, P2}) <
        starveDen * prodSigma N (N.primeFactors \ {P1, P2}) →
      prodSigma N (N.primeFactors \ {P1, P2}) <
        2 * prodPow N (N.primeFactors \ {P1, P2}) →
      ∃ p ∈ N.primeFactors \ {P1, P2}, B ≤ p := by
  intro N P1 P2 h_qpn hP1 hP2 hlt hp2Min hstarve hovf
  have hne : P1 ≠ P2 := by omega
  have hsub : ({P1, P2} : Finset ℕ) ⊆ N.primeFactors := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> assumption
  have hcard : ({P1, P2} : Finset ℕ).card = 2 := Finset.card_pair hne
  have hge : ∀ q ∈ ({P1, P2} : Finset ℕ), p2Min ≤ q := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> omega
  by_contra h_no
  push Not at h_no
  exact checkMultiPrimeDFS_sound h_qpn hsub hcard hge hstarve hovf
    (fun h => hdiv3no5 h N h_qpn)
    (fun _ h3 hch hv hfull htree =>
      checkTwoPrimeTree_sound h_qpn hP1 hP2 hlt hp2Min hstarve hovf h3 hch hv hfull htree)
    (validMPState_root h_qpn hpool h_no) hdfs

/-- Pure-kernel soundness theorem for unsharded three-prime cofactor verification with
    `.p3Interval` triple-trapping leaf certificates (`stripped = {P1, P2, P3}` with `P3 < P2 < P1`). -/
@[ualbf_core_theorem]
theorem verifyThreePrimeBound_sound (B p3Min starveNum starveDen : ℕ)
    (useDiv3No5Omega8 : Bool) (primes : List ℕ) (fuel : ℕ)
    (certs : BTree SecondLargestSubsetCert)
    (hpool : checkOddPrimePool B primes = true)
    (hdfs : checkMultiPrimeBound 3 p3Min starveNum starveDen useDiv3No5Omega8
              primes fuel certs = true)
    (hdiv3no5 : useDiv3No5Omega8 = true →
      ∀ N : ℕ, IsQuasiperfect N → 3 ∣ N → ¬(5 ∣ N) → 8 ≤ N.primeFactors.card) :
    ∀ N P1 P2 P3 : ℕ,
      IsQuasiperfect N → P1 ∈ N.primeFactors → P2 ∈ N.primeFactors → P3 ∈ N.primeFactors →
      P2 < P1 → P3 < P2 → p3Min ≤ P3 →
      starveNum * prodPow N (N.primeFactors \ {P1, P2, P3}) <
        starveDen * prodSigma N (N.primeFactors \ {P1, P2, P3}) →
      prodSigma N (N.primeFactors \ {P1, P2, P3}) <
        2 * prodPow N (N.primeFactors \ {P1, P2, P3}) →
      ∃ p ∈ N.primeFactors \ {P1, P2, P3}, B ≤ p := by
  intro N P1 P2 P3 h_qpn hP1 hP2 hP3 hlt21 hlt32 hp3Min hstarve hovf
  have h12 : P1 ≠ P2 := by omega
  have h13 : P1 ≠ P3 := by omega
  have h23 : P2 ≠ P3 := by omega
  have hsub : ({P1, P2, P3} : Finset ℕ) ⊆ N.primeFactors := by
    intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  have hcard : ({P1, P2, P3} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  have hge : ∀ q ∈ ({P1, P2, P3} : Finset ℕ), p3Min ≤ q := by
    intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> omega
  by_contra h_no; push Not at h_no
  exact checkMultiPrimeDFS_sound h_qpn hsub hcard hge hstarve hovf
    (fun h => hdiv3no5 h N h_qpn)
    (fun _ h3 hch hv hfull htree =>
      checkThreePrimeTree_sound h_qpn hP1 hP2 hP3 hlt21 hlt32 hp3Min hstarve hovf h3 hch hv hfull htree)
    (validMPState_root h_qpn hpool h_no) hdfs

end UALBF.QPN.SecondLargest
