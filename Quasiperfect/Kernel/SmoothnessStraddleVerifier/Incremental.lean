import Quasiperfect.Kernel.SmoothnessStraddleVerifier.IncrementalStep

namespace UALBF.QPN.SmoothnessStraddle

open UALBF
open NumberTheory.ReflectivePrimitives hiding cond_eq_ite memNat
open UALBF.QPN.AbundancyBound
open UALBF.QPN.BasicProperties
open UALBF.QPN.HagisCohen
open UALBF.QPN.LargestPrimeFactor
open UALBF.QPN.Obstruction
open UALBF.QPN.PrasadSunitha
open UALBF.QPN.ReflectiveCertSoundness
open UALBF.QPN.Valuation
open UALBF.QPN.ValuationOrder
open UALBF.QPN.ValuationOrderCert

/-! ### Part 4: DFS, Skeleton, and Root Soundness -/

lemma checkFixedMaxPrimeDFS_sound
    (h_omega : OmegaBoundsHyp)
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    {N pTarget p2Min fuel : ℕ} {split17 split7 : Bool} {certs : BTree SubsetStraddleCert}
    {rest : List ℕ} {sufNum sufDen remLen : ℕ} {chosen : List ℕ}
    {has3 has5 has7 has11 has19 hasP2 v3Fixed4 v7Fixed2 v7Fixed4 v17Fixed2 : Bool}
    {count eNum eDen uNum uDen lNum lDen mask bit : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hP1_eq : largestPrimeFactor N = pTarget)
    (hp2Min_pos : 1 ≤ p2Min)
    (hP2 : p2Min ≤ secondLargestPrimeFactor N)
    (hdiv3no5 : 3 ∣ N → ¬(5 ∣ N) → 8 ≤ N.primeFactors.card)
    (hv : ValidIncDFSState N pTarget p2Min split17 split7 rest sufNum sufDen remLen chosen
            has3 has5 has7 has11 has19 hasP2 v3Fixed4 v7Fixed2 v7Fixed4 v17Fixed2
            count eNum eDen uNum uDen lNum lDen)
    (hcheck : checkFixedMaxPrimeDFS pTarget p2Min certs fuel split17 split7
                rest sufNum sufDen remLen chosen
                has3 has5 has7 has11 has19 hasP2 v3Fixed4 v7Fixed2 v7Fixed4 v17Fixed2
                count eNum eDen uNum uDen lNum lDen mask bit = true) :
    False := by
  induction rest generalizing sufNum sufDen remLen chosen
      has3 has5 has7 has11 has19 hasP2 v3Fixed4 v7Fixed2 v7Fixed4 v17Fixed2
      count eNum eDen uNum uDen lNum lDen mask bit with
  | nil =>
    unfold checkFixedMaxPrimeDFS at hcheck
    have hbody := inc_pruning_peel h_omega h_qpn hdiv3no5 hv hcheck
    dsimp only at hbody
    cases hp2 : hasP2 with
    | false =>
      obtain ⟨q, hq_er, hq_eq⟩ :=
        exists_mem_primeFactors_eq_secondLargestPrimeFactor (le_trans hp2Min_pos hP2)
      have hq_ne : q ≠ pTarget := by rw [← hP1_eq]; exact (Finset.mem_erase.mp hq_er).1
      have hq_ch : q ∈ chosen := (hv.cov q (Finset.mem_of_mem_erase hq_er)).resolve_right (by simp)
      have htrue : hasP2 = true := hv.hasP2_iff.mpr ⟨q, hq_ch, hq_ne, hq_eq.symm ▸ hP2⟩
      rw [htrue] at hp2; cases hp2
    | true =>
      rw [hp2, Bool.not_true, cond_false] at hbody
      cases hlu : lookupBTree
          (leafKey mask v3Fixed4 v7Fixed2 split17 v17Fixed2 split7 v7Fixed4) certs with
      | none => rw [hlu] at hbody; cases hbody
      | some sc =>
        rw [hlu] at hbody
        dsimp only [checkSubsetStraddle] at hbody
        cases hbuild : buildInitEntries has3 v3Fixed4 v7Fixed2 chosen chosen sc.initExps
            split17 v17Fixed2 split7 v7Fixed4 with
        | none => rw [hbuild] at hbody; cases hbody
        | some entries =>
          rw [hbuild] at hbody
          have h3_dvd : has3 = true → 3 ∣ N := fun h =>
            Nat.dvd_of_mem_primeFactors (hv.chosen_pf 3 (hv.has3_iff.mp h))
          obtain ⟨hv_ent, hmap⟩ := buildInitEntries_sound h_floor h_qpn h3_dvd hv.chosen_pf
            hv.chosen_nd hv.chosen_pf hv.v3_spec hv.v7_spec hv.v17_spec hv.v7_spec_s7 hbuild
          have hfull : (entries.map (·.p)).toFinset = N.primeFactors := by
            rw [hmap]
            ext q
            simp only [List.mem_toFinset]
            exact ⟨hv.chosen_pf q, fun hq => (hv.cov q hq).resolve_right (by simp)⟩
          exact checkStraddle_sound h_qpn h3_dvd hv.chosen_pf hv_ent hfull hbody
  | cons p ps ih =>
    unfold checkFixedMaxPrimeDFS at hcheck
    have hbody := inc_pruning_peel h_omega h_qpn hdiv3no5 hv hcheck
    exact inc_dfs_branch_step h_floor h_qpn hv
      (checkFixedMaxPrimeDFS pTarget p2Min certs fuel split17 split7) hbody
      (fun hv' hrec => ih hv' hrec)

private lemma validIncDFSState_reconstruct {N pTarget p2Min : ℕ} {split17 split7 : Bool}
    {rest : List ℕ} {sufNum sufDen remLen : ℕ} {chosen : List ℕ}
    {has3 has5 has7 has11 has19 hasP2 v3Fixed4 v7Fixed2 v7Fixed4 v17Fixed2 : Bool}
    {count eNum eDen uNum uDen lNum lDen : ℕ}
    (hv : ValidIncDFSState N pTarget p2Min split17 split7 rest sufNum sufDen remLen chosen
            has3 has5 has7 has11 has19 hasP2 v3Fixed4 v7Fixed2 v7Fixed4 v17Fixed2
            count eNum eDen uNum uDen lNum lDen) :
    SmoothnessStraddle.memNat 7 chosen = has7 ∧
    SmoothnessStraddle.memNat 11 chosen = has11 ∧
    SmoothnessStraddle.memNat 19 chosen = has19 ∧
    hasPrimeBelowGe p2Min pTarget chosen = hasP2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases h : has7 with
    | true => exact (memNat_iff_mem 7 chosen).mpr (hv.has7_iff.mp h)
    | false =>
      cases hm : SmoothnessStraddle.memNat 7 chosen with
      | false => rfl
      | true => have := hv.has7_iff.mpr ((memNat_iff_mem 7 chosen).mp hm); rw [h] at this; cases this
  · cases h : has11 with
    | true => exact (memNat_iff_mem 11 chosen).mpr (hv.has11_iff.mp h)
    | false =>
      cases hm : SmoothnessStraddle.memNat 11 chosen with
      | false => rfl
      | true => have := hv.has11_iff.mpr ((memNat_iff_mem 11 chosen).mp hm); rw [h] at this; cases this
  · cases h : has19 with
    | true => exact (memNat_iff_mem 19 chosen).mpr (hv.has19_iff.mp h)
    | false =>
      cases hm : SmoothnessStraddle.memNat 19 chosen with
      | false => rfl
      | true => have := hv.has19_iff.mpr ((memNat_iff_mem 19 chosen).mp hm); rw [h] at this; cases this
  · cases h : hasP2 with
    | true => exact (hasPrimeBelowGe_iff p2Min pTarget chosen).mpr (hv.hasP2_iff.mp h)
    | false =>
      cases hm : hasPrimeBelowGe p2Min pTarget chosen with
      | false => rfl
      | true =>
        have := hv.hasP2_iff.mpr ((hasPrimeBelowGe_iff p2Min pTarget chosen).mp hm)
        rw [h] at this; cases this

lemma checkFixedMaxPrimeSkeletonAux_sound
    (h_omega : OmegaBoundsHyp)
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    {N pTarget p2Min fuel depth : ℕ} {split17 split7 : Bool} {specs : List SmoothnessShardSpec}
    {shardCerts : ℕ → BTree SubsetStraddleCert}
    {rest : List ℕ} {sufNum sufDen remLen : ℕ} {chosen : List ℕ}
    {has3 has5 has7 has11 has19 hasP2 v3Fixed4 v7Fixed2 v7Fixed4 v17Fixed2 : Bool}
    {count eNum eDen uNum uDen lNum lDen mask bit : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hP1_eq : largestPrimeFactor N = pTarget)
    (hp2Min_pos : 1 ≤ p2Min)
    (hP2 : p2Min ≤ secondLargestPrimeFactor N)
    (hdiv3no5 : 3 ∣ N → ¬(5 ∣ N) → 8 ≤ N.primeFactors.card)
    (hshards : ∀ sp ∈ specs,
      checkFixedMaxPrimeShard pTarget p2Min fuel sp.state (shardCerts sp.shardId) split17 split7 =
        true)
    (hmem : ∀ {st}, memShardSpec st specs = true → ∃ sp ∈ specs, st = sp.state)
    (hv : ValidIncDFSState N pTarget p2Min split17 split7 rest sufNum sufDen remLen chosen
            has3 has5 has7 has11 has19 hasP2 v3Fixed4 v7Fixed2 v7Fixed4 v17Fixed2
            count eNum eDen uNum uDen lNum lDen)
    (hskel : checkFixedMaxPrimeSkeletonAux pTarget p2Min specs split17 split7 depth
               rest sufNum sufDen remLen chosen
               has3 has5 has7 has11 has19 hasP2 v3Fixed4 v7Fixed2 v7Fixed4 v17Fixed2
               count eNum eDen uNum uDen lNum lDen mask bit = true) :
    False := by
  induction depth generalizing rest sufNum sufDen remLen chosen
      has3 has5 has7 has11 has19 hasP2 v3Fixed4 v7Fixed2 v7Fixed4 v17Fixed2
      count eNum eDen uNum uDen lNum lDen mask bit with
  | zero =>
    unfold checkFixedMaxPrimeSkeletonAux at hskel
    have hbody := inc_pruning_peel h_omega h_qpn hdiv3no5 hv hskel
    obtain ⟨sp, hsp_mem, hst_eq⟩ := hmem hbody
    have hsh := hshards sp hsp_mem
    unfold checkFixedMaxPrimeShard at hsh
    rw [← hst_eq] at hsh
    dsimp only at hsh
    obtain ⟨hm7, hm11, hm19, hmp2⟩ := validIncDFSState_reconstruct hv
    rw [← hv.sufNum_eq, ← hv.sufDen_eq, ← hv.remLen_eq, hm7, hm11, hm19, hmp2] at hsh
    exact checkFixedMaxPrimeDFS_sound h_omega h_floor h_qpn hP1_eq hp2Min_pos hP2 hdiv3no5 hv hsh
  | succ d ih =>
    unfold checkFixedMaxPrimeSkeletonAux at hskel
    have hbody := inc_pruning_peel h_omega h_qpn hdiv3no5 hv hskel
    cases rest with
    | nil => cases hbody
    | cons p ps =>
      exact inc_dfs_branch_step h_floor h_qpn hv
        (checkFixedMaxPrimeSkeletonAux pTarget p2Min specs split17 split7 d) hbody
        (fun hv' hrec => ih hv' hrec)

lemma validIncDFSState_root
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    {N pTarget p2Min : ℕ} {split17 split7 : Bool} {primes : List ℕ}
    (h_qpn : IsQuasiperfect N)
    (hgt19 : 19 < pTarget)
    (hP1_eq : largestPrimeFactor N = pTarget)
    (hpool : checkOddPrimePool pTarget primes = true) :
    ValidIncDFSState N pTarget p2Min split17 split7 primes (prodList primes) (prodPredList primes)
      primes.length [pTarget] false false false false false false false false false false
      1 pTarget (Nat.sub pTarget 1) pTarget (Nat.sub pTarget 1)
      (fixedMaxPrimeInitLNum false pTarget) (fixedMaxPrimeInitLDen false pTarget) := by
  obtain ⟨hnd, hpw, hpr, hcov_pool⟩ := checkOddPrimePool_sound hpool
  have hpool_lt : ∀ r ∈ primes, r < pTarget := by
    unfold checkOddPrimePool at hpool
    simp only [Bool.and_eq_true] at hpool
    have hlt_all : ∀ xs : List ℕ, allOddPrimesLt pTarget xs = true → ∀ r ∈ xs, r < pTarget := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons a as ih =>
        unfold allOddPrimesLt at hxs
        simp only [Bool.and_eq_true, Nat.blt_eq] at hxs
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact hxs.1.2
        · exact ih hxs.2 r hr'
    exact hlt_all primes hpool.1.2
  have hP1_pos : 1 ≤ largestPrimeFactor N := by omega
  obtain ⟨q, hq_pf, hq_eq⟩ := exists_mem_primeFactors_eq_largestPrimeFactor hP1_pos
  have hpTarget_pf : pTarget ∈ N.primeFactors := by
    rw [hq_eq] at hq_pf
    exact hP1_eq ▸ hq_pf
  have hpTarget_pr : pTarget.Prime := Nat.prime_of_mem_primeFactors hpTarget_pf
  obtain ⟨he0_le, _⟩ := minExpFor_sound h_floor (has3 := false) h_qpn hpTarget_pf (fun h => by cases h)
  have hsig_eq : fixedMaxPrimeInitLNum false pTarget = sigma (pTarget ^ minExpFor false pTarget) :=
    sigmaPPFast_mul_eq_sigma hpTarget_pr
  refine {
    pTarget_gt19 := hgt19
    pTarget_mem := List.mem_singleton_self pTarget
    rest_nd := hnd
    rest_pw := hpw
    chosen_nd := List.nodup_singleton pTarget
    chosen_below_lt_rest := fun c hc hne => absurd (List.mem_singleton.mp hc) hne
    rest_lt_pTarget := hpool_lt
    disj := fun r hr hmem => by
      have hlt := hpool_lt r hr
      have heq := List.mem_singleton.mp hmem
      omega
    rest_pr := hpr
    chosen_pf := fun q hq => by rw [List.mem_singleton.mp hq]; exact hpTarget_pf
    cov := fun q hq => by
      by_cases hqt : q = pTarget
      · exact Or.inl (List.mem_singleton.mpr hqt)
      · have hle : q ≤ pTarget := hP1_eq ▸ largestPrimeFactor_ge_of_mem hq
        exact Or.inr (hcov_pool q (Nat.prime_of_mem_primeFactors hq) (qpn_prime_odd h_qpn hq) (by omega))
    has3_iff := by simp [show 3 ≠ pTarget by omega]
    has5_iff := by simp [show 5 ≠ pTarget by omega]
    has7_iff := by simp [show 7 ≠ pTarget by omega]
    has11_iff := by simp [show 11 ≠ pTarget by omega]
    has19_iff := by simp [show 19 ≠ pTarget by omega]
    hasP2_iff := by simp
    v3_spec := fun h => by have := List.mem_singleton.mp h; omega
    v7_spec := fun h => by have := List.mem_singleton.mp h; omega
    v7_spec_s7 := fun _ h => by have := List.mem_singleton.mp h; omega
    v17_spec := fun _ h => by have := List.mem_singleton.mp h; omega
    v3f_has3 := by simp
    v7f_has7 := by simp
    v7f4_has7 := by simp
    v17f_has17 := by simp
    count_eq := rfl
    eNum_eq := by simp [NumberTheory.ReflectivePrimitives.prodList]
    eDen_eq := by simp [NumberTheory.ReflectivePrimitives.prodPredList]
    sufNum_eq := rfl
    sufDen_eq := rfl
    remLen_eq := rfl
    uDen_pos := by simp only [nat_sub_eq]; omega
    u_bound := by
      simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
        prodSigma, prodPow, Finset.prod_singleton, nat_sub_eq]
      exact le_of_lt (sigma_pp_lt_euler hpTarget_pr)
    lDen_le := by
      simp only [fixedMaxPrimeInitLDen, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
        prodPow, Finset.prod_singleton, nat_pow_eq]
      exact Nat.pow_le_pow_right hpTarget_pr.pos he0_le
    l_bound := by
      rw [hsig_eq]
      simp only [fixedMaxPrimeInitLDen, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
        prodPow, prodSigma, Finset.prod_singleton, nat_pow_eq]
      exact sigma_pp_mono hpTarget_pr he0_le
  }

end UALBF.QPN.SmoothnessStraddle
