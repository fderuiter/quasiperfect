import Quasiperfect.Kernel.SmoothnessStraddleVerifier.DFS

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

private lemma beqNatList_eq {xs ys : List ℕ} (h : beqNatList xs ys = true) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons _ _ => simp [beqNatList] at h
  | cons a as ih =>
    cases ys with
    | nil => simp [beqNatList] at h
    | cons b bs =>
      unfold beqNatList at h
      simp only [Bool.and_eq_true, Nat.beq_eq] at h
      rw [h.1, ih h.2]

private lemma beqShardState_eq {a b : ShardState} (h : beqShardState a b = true) : a = b := by
  cases a; cases b
  unfold beqShardState at h
  simp only [Bool.and_eq_true, Nat.beq_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
  rw [beqNatList_eq h1, beqNatList_eq h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

lemma memShardSpec_sound {st : ShardState} {specs : List SmoothnessShardSpec}
    (h : memShardSpec st specs = true) :
    ∃ sp ∈ specs, st = sp.state := by
  induction specs with
  | nil => simp [memShardSpec] at h
  | cons sp rest ih =>
    unfold memShardSpec at h
    cases heq : beqShardState st sp.state with
    | true => exact ⟨sp, List.mem_cons_self, beqShardState_eq heq⟩
    | false =>
      rw [heq, cond_false] at h
      obtain ⟨sp', hmem, hst⟩ := ih h
      exact ⟨sp', List.mem_cons_of_mem sp hmem, hst⟩

private lemma checkSmoothnessSkeletonAux_sound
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
      have hcontra := dfs_pruning_contra h_qpn hv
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
              exact checkSmoothnessDFS_sound h_qpn hv hsh
    | cons p ps =>
      have hcontra := dfs_pruning_contra h_qpn hv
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
              exact checkSmoothnessDFS_sound h_qpn hv hsh
  | succ d ih =>
    unfold checkSmoothnessSkeletonAux at hskel
    dsimp only at hskel
    cases rest with
    | nil =>
      have hcontra := dfs_pruning_contra h_qpn hv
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
      have hcontra := dfs_pruning_contra h_qpn hv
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
              exact dfs_branch_step h_qpn hv (checkSmoothnessSkeletonAux specs d) hskel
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
theorem verifySmoothnessBound_sound (B : ℕ) (primes : List ℕ) (fuel : ℕ)
    (certs : BTree SubsetStraddleCert)
    (hcheck : verifySmoothnessBound B primes fuel certs = true) :
    ∀ N : ℕ, IsQuasiperfect N → ∃ p ∈ N.primeFactors, B ≤ p := by
  unfold verifySmoothnessBound at hcheck
  simp only [Bool.and_eq_true] at hcheck
  intro N h_qpn
  by_contra h_no
  push Not at h_no
  exact checkSmoothnessDFS_sound h_qpn (validDFSState_root h_qpn hcheck.1 h_no) hcheck.2

/-- Pure-kernel soundness theorem for prefix-sharded smoothness-straddle verification:
    if `checkOddPrimePool B primes = true`, `checkSmoothnessSkeleton primes splitDepth specs = true`,
    and every shard `sp ∈ specs` passes `checkSmoothnessShard`, then every quasiperfect
    number `N` has a prime factor `p ≥ B`. -/
@[ualbf_core_theorem]
theorem verifySmoothnessBoundSharded_sound (B : ℕ) (primes : List ℕ) (fuel splitDepth : ℕ)
    (specs : List SmoothnessShardSpec)
    (shardCerts : ℕ → BTree SubsetStraddleCert)
    (hpool : checkOddPrimePool B primes = true)
    (hskel : checkSmoothnessSkeleton primes splitDepth specs = true)
    (hshards : ∀ sp ∈ specs, checkSmoothnessShard fuel sp.state (shardCerts sp.shardId) = true) :
    ∀ N : ℕ, IsQuasiperfect N → ∃ p ∈ N.primeFactors, B ≤ p := by
  intro N h_qpn
  by_contra h_no
  push Not at h_no
  exact checkSmoothnessSkeletonAux_sound h_qpn hshards
    (validDFSState_root h_qpn hpool h_no) hskel

end UALBF.QPN.SmoothnessStraddle
