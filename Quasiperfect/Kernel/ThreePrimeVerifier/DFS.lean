import Quasiperfect.Kernel.ThreePrimeVerifier.TwoPrimeSweep
/-!
# Soundness Proof for Generic Multi-Prime DFS & Two-Prime Sweep Bound

Proves `checkCustomMPDFS_sound`, `validMPState_root_custom`, and
`verifyTwoPrimeSweepBound_sound` for `Quasiperfect.Kernel.ThreePrimeCore`.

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
open UALBF.QPN.ValuationOrder hiding ExpWitness

/-- Generic soundness theorem for `checkCustomMPDFS`, reusing `mp_dfs_pruning_contra`
    and `mp_dfs_branch_step` from `SecondLargestVerifier.DFS`. -/
lemma checkCustomMPDFS_sound
    (h_omega : OmegaBoundsHyp)
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    {α : Type} {N strippedCount p1Min starveNum starveDen fuel : ℕ}
    {useDiv3No5Omega8 : Bool} {stripped : Finset ℕ}
    {getInitExps : α → List (ℕ × List ExpWitness)}
    {checkTree : Bool → List ℕ → List Entry → ℕ → α → Bool}
    {certs : BTree α}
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
    (hdiv3no5 : useDiv3No5Omega8 = true → 3 ∣ N → ¬(5 ∣ N) → 8 ≤ N.primeFactors.card)
    (hleaf : ∀ {k h3 ch entries sc},
      lookupBTree k certs = some sc → (h3 = true → 3 ∣ N) →
      (∀ q ∈ ch, q ∈ N.primeFactors \ stripped) → ValidEntries N entries →
      (entries.map (·.p)).toFinset = N.primeFactors \ stripped →
      checkTree h3 ch entries fuel sc = true → False)
    (hv : ValidMPState N stripped rest sufNum sufDen remLen chosen
            has3 has5 has7 has11 has19 v3Fixed4 v7Fixed2
            count eNum eDen uNum uDen lNum lDen)
    (hcheck : checkCustomMPDFS getInitExps checkTree strippedCount p1Min starveNum starveDen
                useDiv3No5Omega8 certs fuel
                rest sufNum sufDen remLen chosen has3 has5 has7 has11 has19 v3Fixed4 v7Fixed2
                count eNum eDen uNum uDen lNum lDen mask bit = true) :
    False := by
  induction rest generalizing sufNum sufDen remLen chosen
      has3 has5 has7 has11 has19 v3Fixed4 v7Fixed2
      count eNum eDen uNum uDen lNum lDen mask bit with
  | nil =>
    unfold checkCustomMPDFS at hcheck
    dsimp only at hcheck
    have hcontra := mp_dfs_pruning_contra h_omega h_qpn hstripped_sub hstripped_card hstripped_ge
      hstarve hovf_trap hdiv3no5 hv
    dsimp only at hcontra
    cases h1 : isEulerCeilingExceeded5 has3
        (!has3 && Nat.blt 3 p1Min && true)
        (!has5 && Nat.blt 5 p1Min && true)
        (!has7 && Nat.blt 7 p1Min && true) has11 has19 eNum eDen with
    | true => exact hcontra (Or.inl h1)
    | false =>
      rw [h1, cond_false] at hcheck
      cases h2 : Nat.ble (Nat.mul starveDen (Nat.mul uNum sufNum))
          (Nat.mul starveNum (Nat.mul uDen sufDen)) with
      | true => exact hcontra (Or.inr (Or.inl h2))
      | false =>
        rw [h2, cond_false] at hcheck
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
          rw [h3, cond_false] at hcheck
          cases h4 : isSmallCofactorOverflow lNum lDen with
          | true => exact hcontra (Or.inr (Or.inr (Or.inr h4)))
          | false =>
            rw [h4, cond_false] at hcheck
            cases hlu : lookupBTree (leafKey mask v3Fixed4 v7Fixed2) certs with
            | none => rw [hlu] at hcheck; cases hcheck
            | some sc =>
              rw [hlu] at hcheck
              dsimp only at hcheck
              unfold checkCustomSubset at hcheck
              cases hbuild : buildInitEntries has3 v3Fixed4 v7Fixed2 chosen chosen (getInitExps sc) with
              | none => rw [hbuild] at hcheck; cases hcheck
              | some entries =>
                rw [hbuild] at hcheck
                dsimp only at hcheck
                have hchosen_pf_full : ∀ q ∈ chosen, q ∈ N.primeFactors := fun q hq =>
                  (Finset.mem_sdiff.mp (hv.chosen_pf q hq)).1
                have h3_dvd : has3 = true → 3 ∣ N := fun h =>
                  Nat.dvd_of_mem_primeFactors (hchosen_pf_full 3 (hv.has3_iff.mp h))
                obtain ⟨hv_ent, hmap⟩ := buildInitEntries_sound h_floor h_qpn h3_dvd hchosen_pf_full
                  hv.chosen_nd hchosen_pf_full hv.v3_spec hv.v7_spec
                  (fun h => by cases h) (fun h => by cases h) hbuild
                have hfull : (entries.map (·.p)).toFinset = N.primeFactors \ stripped := by
                  rw [hmap]
                  ext q
                  simp only [List.mem_toFinset]
                  exact ⟨hv.chosen_pf q, fun hq => (hv.cov q hq).resolve_right (by simp)⟩
                exact hleaf hlu h3_dvd hv.chosen_pf hv_ent hfull hcheck
  | cons p ps ih =>
    unfold checkCustomMPDFS at hcheck
    dsimp only at hcheck
    have hcontra := mp_dfs_pruning_contra h_omega h_qpn hstripped_sub hstripped_card hstripped_ge
      hstarve hovf_trap hdiv3no5 hv
    dsimp only at hcontra
    cases h1 : isEulerCeilingExceeded5 has3
        (!has3 && Nat.blt 3 p1Min && Nat.blt 3 p)
        (!has5 && Nat.blt 5 p1Min && Nat.blt 5 p)
        (!has7 && Nat.blt 7 p1Min && Nat.blt 7 p) has11 has19 eNum eDen with
    | true => exact hcontra (Or.inl h1)
    | false =>
      rw [h1, cond_false] at hcheck
      cases h2 : Nat.ble (Nat.mul starveDen (Nat.mul uNum sufNum))
          (Nat.mul starveNum (Nat.mul uDen sufDen)) with
      | true => exact hcontra (Or.inr (Or.inl h2))
      | false =>
        rw [h2, cond_false] at hcheck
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
          rw [h3, cond_false] at hcheck
          cases h4 : isSmallCofactorOverflow lNum lDen with
          | true => exact hcontra (Or.inr (Or.inr (Or.inr h4)))
          | false =>
            rw [h4, cond_false] at hcheck
            exact mp_dfs_branch_step h_floor h_qpn hv
              (checkCustomMPDFS getInitExps checkTree strippedCount p1Min starveNum starveDen
                useDiv3No5Omega8 certs fuel)
              hcheck (fun hv' hrec => ih hv' hrec)

lemma validMPState_root_custom {N B : ℕ} {stripped : Finset ℕ} {primes : List ℕ}
    (h_qpn : IsQuasiperfect N)
    (hpool : checkOddPrimePool B primes = true)
    (h_all_lt : ∀ p ∈ N.primeFactors \ stripped, p < B) :
    ValidMPState N stripped primes (prodList primes) (prodPredList primes) primes.length
      [] false false false false false false false 0 1 1 1 1 1 1 := by
  obtain ⟨hnd, hpw, hpr, hcov_pool⟩ := checkOddPrimePool_sound hpool
  exact {
    rest_nd := hnd, rest_pw := hpw, chosen_nd := List.nodup_nil,
    chosen_lt_rest := by simp, disj := by simp, rest_pr := hpr, chosen_pf := by simp,
    cov := fun p hp =>
      have hp_pf := (Finset.mem_sdiff.mp hp).1
      Or.inr (hcov_pool p (Nat.prime_of_mem_primeFactors hp_pf) (qpn_prime_odd h_qpn hp_pf) (h_all_lt p hp)),
    has3_iff := by simp, has5_iff := by simp, has7_iff := by simp,
    has11_iff := by simp, has19_iff := by simp,
    v3_spec := by simp, v7_spec := by simp, v3f_has3 := by simp, v7f_has7 := by simp,
    count_eq := rfl, eNum_eq := rfl, eDen_eq := rfl,
    sufNum_eq := rfl, sufDen_eq := rfl, remLen_eq := rfl,
    uDen_pos := Nat.one_pos, u_bound := by simp [prodSigma, prodPow],
    lDen_pos := Nat.one_pos, l_bound := by simp [prodSigma, prodPow]
  }

/-- Pure-kernel soundness theorem for unsharded two-prime cofactor verification with
    `.p2Interval` and `.sweepRange` mod-30 wheel-sweep leaf certificates (`stripped = {P1, P2}`). -/
@[ualbf_core_theorem]
theorem verifyTwoPrimeSweepBound_sound
    (h_omega : OmegaBoundsHyp)
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    (B p2Min starveNum starveDen : ℕ)
    (useDiv3No5Omega8 : Bool) (primes : List ℕ) (fuel : ℕ)
    (certs : BTree SecondLargestSubsetCert)
    (hpool : checkOddPrimePool B primes = true)
    (hdfs : checkTwoPrimeSweepBound p2Min starveNum starveDen useDiv3No5Omega8
              primes fuel certs = true)
    (hdiv3no5 : useDiv3No5Omega8 = true →
      ∀ N : ℕ, IsQuasiperfect N → 3 ∣ N → ¬(5 ∣ N) → 8 ≤ N.primeFactors.card) :
    ∀ N P1 P2 : ℕ,
      IsQuasiperfect N → P1 ∈ N.primeFactors → P2 ∈ N.primeFactors → P2 < P1 → p2Min ≤ P2 →
      starveNum * prodPow N (N.primeFactors \ {P1, P2}) <
        starveDen * prodSigma N (N.primeFactors \ {P1, P2}) →
      prodSigma N (N.primeFactors \ {P1, P2}) <
        2 * prodPow N (N.primeFactors \ {P1, P2}) →
      ∃ p ∈ N.primeFactors \ {P1, P2}, B ≤ p := by
  intro N P1 P2 h_qpn hP1 hP2 hlt hp2Min hstarve hovf
  have hsub : ({P1, P2} : Finset ℕ) ⊆ N.primeFactors := by
    intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> assumption
  have hcard : ({P1, P2} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
  have hge : ∀ q ∈ ({P1, P2} : Finset ℕ), p2Min ≤ q := by
    intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> omega
  by_contra h_no; push Not at h_no
  exact checkCustomMPDFS_sound h_omega h_floor
    (α := SecondLargestSubsetCert)
    (getInitExps := (·.initExps))
    (checkTree := fun h3 ch ent f sc => checkTwoPrimeTree p2Min starveNum starveDen h3 ch ent f sc.tree)
    h_qpn hsub hcard hge hstarve hovf
    (fun h => hdiv3no5 h N h_qpn)
    (fun _ h3 hch hv hfull htree =>
      checkTwoPrimeTree_sound_sweep h_floor h_qpn hP1 hP2 hlt hp2Min hstarve hovf h3 hch hv hfull htree)
    (validMPState_root_custom h_qpn hpool h_no) hdfs

end UALBF.QPN.SecondLargest
