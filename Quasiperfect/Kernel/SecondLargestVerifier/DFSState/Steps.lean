import Quasiperfect.Kernel.SecondLargestVerifier.DFSState.Core

/-!
# Multi-Prime DFS Pruning and State Transition Soundness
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

lemma mp_dfs_pruning_contra
    (h_omega : OmegaBoundsHyp)
    {N strippedCount p1Min starveNum starveDen : ℕ}
    {useDiv3No5Omega8 : Bool} {stripped : Finset ℕ}
    {rest : List ℕ} {sufNum sufDen remLen : ℕ} {chosen : List ℕ}
    {has3 has5 has7 has11 has19 v3Fixed4 v7Fixed2 : Bool}
    {count eNum eDen uNum uDen lNum lDen : ℕ}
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
    (hv : ValidMPState N stripped rest sufNum sufDen remLen chosen
            has3 has5 has7 has11 has19 v3Fixed4 v7Fixed2
            count eNum eDen uNum uDen lNum lDen) :
    let no3 := !has3 && Nat.blt 3 p1Min && match rest with | [] => true | p :: _ => Nat.blt 3 p
    let no5 := !has5 && Nat.blt 5 p1Min && match rest with | [] => true | p :: _ => Nat.blt 5 p
    let no7 := !has7 && Nat.blt 7 p1Min && match rest with | [] => true | p :: _ => Nat.blt 7 p
    let ceilP := isEulerCeilingExceeded5 has3 no3 no5 no7 has11 has19 eNum eDen
    let floorP := Nat.ble (Nat.mul starveDen (Nat.mul uNum sufNum))
                    (Nat.mul starveNum (Nat.mul uDen sufDen))
    let maxCount := Nat.add (Nat.add count remLen) strippedCount
    let omegaP := cond has3
                    (cond (useDiv3No5Omega8 && no5)
                      (Nat.blt maxCount 8)
                      (Nat.blt maxCount UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND))
                    (cond no3
                      (cond no5 (Nat.blt maxCount UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND)
                        (Nat.blt maxCount UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND))
                      false)
    let ovfP := isSmallCofactorOverflow lNum lDen
    (ceilP = true ∨ floorP = true ∨ omegaP = true ∨ ovfP = true) → False := by
  intro no3 no5 no7 ceilP floorP maxCount omegaP ovfP hpruned
  have hchosen_pf_full : ∀ p ∈ chosen, p ∈ N.primeFactors := fun p hp =>
    (Finset.mem_sdiff.mp (hv.chosen_pf p hp)).1
  have h3_dvd : has3 = true → 3 ∣ N := fun h =>
    Nat.dvd_of_mem_primeFactors (hchosen_pf_full 3 (hv.has3_iff.mp h))
  have h11_dvd : has11 = true → 11 ∣ N := fun h =>
    Nat.dvd_of_mem_primeFactors (hchosen_pf_full 11 (hv.has11_iff.mp h))
  have h19_dvd : has19 = true → 19 ∣ N := fun h =>
    Nat.dvd_of_mem_primeFactors (hchosen_pf_full 19 (hv.has19_iff.mp h))
  have hno3_cop : no3 = true → N.gcd 3 = 1 := fun h => by
    dsimp only [no3] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at h
    have h3_not_stripped : 3 ∉ stripped := fun hs => by
      have := hstripped_ge 3 hs; omega
    have h3_not_c : 3 ∉ chosen := fun hc => by
      have := hv.has3_iff.mpr hc; rw [h.1.1] at this; cases this
    have h3_not_r : 3 ∉ rest := by
      cases rest with
      | nil => simp
      | cons p ps =>
        have hlt : 3 < p := Nat.blt_eq.mp h.2
        exact not_mem_of_lt_head hv.rest_pw hlt
    exact (mp_coprime_of_not_mem h_qpn Nat.prime_three h3_not_stripped hv.cov h3_not_c h3_not_r).gcd_eq_one
  have hno5_cop : no5 = true → Nat.Coprime N 5 := fun h => by
    dsimp only [no5] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at h
    have h5_not_stripped : 5 ∉ stripped := fun hs => by
      have := hstripped_ge 5 hs; omega
    have h5_not_c : 5 ∉ chosen := fun hc => by
      have := hv.has5_iff.mpr hc; rw [h.1.1] at this; cases this
    have h5_not_r : 5 ∉ rest := by
      cases rest with
      | nil => simp
      | cons p ps =>
        have hlt : 5 < p := Nat.blt_eq.mp h.2
        exact not_mem_of_lt_head hv.rest_pw hlt
    exact mp_coprime_of_not_mem h_qpn (by decide) h5_not_stripped hv.cov h5_not_c h5_not_r
  have hno7_cop : no7 = true → Nat.Coprime N 7 := fun h => by
    dsimp only [no7] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq] at h
    have h7_not_stripped : 7 ∉ stripped := fun hs => by
      have := hstripped_ge 7 hs; omega
    have h7_not_c : 7 ∉ chosen := fun hc => by
      have := hv.has7_iff.mpr hc; rw [h.1.1] at this; cases this
    have h7_not_r : 7 ∉ rest := by
      cases rest with
      | nil => simp
      | cons p ps =>
        have hlt : 7 < p := Nat.blt_eq.mp h.2
        exact not_mem_of_lt_head hv.rest_pw hlt
    exact mp_coprime_of_not_mem h_qpn (by decide) h7_not_stripped hv.cov h7_not_c h7_not_r
  rcases hpruned with hceil | hfloor | homega | hovf
  · change isEulerCeilingExceeded5 has3 no3 no5 no7 has11 has19 eNum eDen = true at hceil
    rw [hv.eNum_eq, hv.eDen_eq] at hceil
    exact euler_ceil5_contra h_qpn hv.chosen_nd hchosen_pf_full
      h3_dvd h11_dvd h19_dvd hno3_cop hno5_cop hno7_cop hceil
  · change Nat.ble (Nat.mul starveDen (Nat.mul uNum sufNum))
      (Nat.mul starveNum (Nat.mul uDen sufDen)) = true at hfloor
    simp only [Nat.ble_eq, nat_mul_eq] at hfloor
    rw [hv.sufNum_eq, hv.sufDen_eq] at hfloor
    exact mp_euler_floor_contra hstarve hv.rest_nd hv.rest_pr hv.chosen_pf
      hv.cov hv.uDen_pos hv.u_bound hfloor
  · have hcard_le : N.primeFactors.card ≤ chosen.length + rest.length + strippedCount := by
      have hsub : N.primeFactors \ stripped ⊆ (chosen ++ rest).toFinset := fun q hq => by
        rw [List.mem_toFinset, List.mem_append]; exact hv.cov q hq
      have hsdiff_card : (N.primeFactors \ stripped).card + stripped.card = N.primeFactors.card :=
        Finset.card_sdiff_add_card_eq_card hstripped_sub
      have h1 : (N.primeFactors \ stripped).card ≤ chosen.length + rest.length :=
        calc (N.primeFactors \ stripped).card
            ≤ (chosen ++ rest).toFinset.card := Finset.card_le_card hsub
          _ ≤ (chosen ++ rest).length := List.toFinset_card_le _
          _ = chosen.length + rest.length := List.length_append
      omega
    change cond has3
      (cond (useDiv3No5Omega8 && no5)
        (Nat.blt (Nat.add (Nat.add count remLen) strippedCount) 8)
        (Nat.blt (Nat.add (Nat.add count remLen) strippedCount) UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND))
      (cond no3
        (cond no5 (Nat.blt (Nat.add (Nat.add count remLen) strippedCount) UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND)
          (Nat.blt (Nat.add (Nat.add count remLen) strippedCount) UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND))
        false) = true at homega
    cases h3b : has3 with
    | true =>
      rw [h3b, cond_true] at homega
      cases hrule : (useDiv3No5Omega8 && no5) with
      | true =>
        rw [hrule, cond_true] at homega
        simp only [Bool.and_eq_true] at hrule
        simp only [Nat.blt_eq, nat_add_eq, hv.count_eq, hv.remLen_eq] at homega
        have h5c : Nat.Coprime N 5 := hno5_cop hrule.2
        have h5ndvd : ¬(5 ∣ N) :=
          ((by decide : Nat.Prime 5).coprime_iff_not_dvd).mp h5c.symm
        have h8 := hdiv3no5 hrule.1 (h3_dvd h3b) h5ndvd
        omega
      | false =>
        rw [hrule, cond_false] at homega
        simp only [Nat.blt_eq, nat_add_eq, hv.count_eq, hv.remLen_eq,
          UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND] at homega
        have h7 := h_omega.div3_ge7 h_qpn (h3_dvd h3b)
        simp only [UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS] at h7
        omega
    | false =>
      rw [h3b, cond_false] at homega
      cases hn3 : no3 with
      | false => rw [hn3, cond_false] at homega; cases homega
      | true =>
        rw [hn3, cond_true] at homega
        have hcop3 := hno3_cop hn3
        cases hn5 : no5 with
        | true =>
          rw [hn5, cond_true] at homega
          simp only [Nat.blt_eq, nat_add_eq, hv.count_eq, hv.remLen_eq] at homega
          have h5c : Nat.Coprime N 5 := hno5_cop hn5
          have hcop15 : N.gcd 15 = 1 :=
            (Nat.Coprime.mul_right (Nat.coprime_iff_gcd_eq_one.mpr hcop3) h5c).gcd_eq_one
          have h15 := h_omega.cop15_ge16 h_qpn hcop15
          omega
        | false =>
          rw [hn5, cond_false] at homega
          simp only [Nat.blt_eq, nat_add_eq, hv.count_eq, hv.remLen_eq,
            UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND] at homega
          have h10 := h_omega.cop3_ge10 h_qpn hcop3
          omega
  · exact mp_early_overflow_contra hovf_trap hv.chosen_pf hv.lDen_pos hv.l_bound hovf

lemma validMPState_exclude {N p : ℕ} {stripped : Finset ℕ}
    {ps : List ℕ} {sufNum sufDen remLen : ℕ} {chosen : List ℕ}
    {has3 has5 has7 has11 has19 v3Fixed4 v7Fixed2 : Bool}
    {count eNum eDen uNum uDen lNum lDen : ℕ}
    (hv : ValidMPState N stripped (p :: ps) sufNum sufDen remLen chosen
            has3 has5 has7 has11 has19 v3Fixed4 v7Fixed2
            count eNum eDen uNum uDen lNum lDen)
    (hp_not : p ∉ N.primeFactors \ stripped) :
    ValidMPState N stripped ps (Nat.div sufNum p) (Nat.div sufDen (Nat.sub p 1)) (Nat.sub remLen 1)
      chosen has3 has5 has7 has11 has19 v3Fixed4 v7Fixed2 count eNum eDen uNum uDen lNum lDen := by
  have hp_pr : p.Prime := hv.rest_pr p List.mem_cons_self
  have hp_pos : 0 < p := hp_pr.pos
  have hpm1_pos : 0 < p - 1 := by have := hp_pr.two_le; omega
  refine {
    rest_nd := (List.nodup_cons.mp hv.rest_nd).2
    rest_pw := (List.pairwise_cons.mp hv.rest_pw).2
    chosen_nd := hv.chosen_nd
    chosen_lt_rest := fun c hc r hr => hv.chosen_lt_rest c hc r (List.mem_cons_of_mem p hr)
    disj := fun q hq => hv.disj q (List.mem_cons_of_mem p hq)
    rest_pr := fun q hq => hv.rest_pr q (List.mem_cons_of_mem p hq)
    chosen_pf := hv.chosen_pf
    cov := fun q hq => by
      rcases hv.cov q hq with hc | hr
      · exact Or.inl hc
      · rcases List.mem_cons.mp hr with rfl | hps
        · exact absurd hq hp_not
        · exact Or.inr hps
    has3_iff := hv.has3_iff
    has5_iff := hv.has5_iff
    has7_iff := hv.has7_iff
    has11_iff := hv.has11_iff
    has19_iff := hv.has19_iff
    v3_spec := hv.v3_spec
    v7_spec := hv.v7_spec
    v3f_has3 := hv.v3f_has3
    v7f_has7 := hv.v7f_has7
    count_eq := hv.count_eq
    eNum_eq := hv.eNum_eq
    eDen_eq := hv.eDen_eq
    sufNum_eq := by
      rw [hv.sufNum_eq]
      simp only [NumberTheory.ReflectivePrimitives.prodList, nat_div_eq, nat_mul_eq]
      exact Nat.mul_div_cancel_left _ hp_pos
    sufDen_eq := by
      rw [hv.sufDen_eq]
      simp only [NumberTheory.ReflectivePrimitives.prodPredList, nat_div_eq, nat_mul_eq, nat_sub_eq]
      exact Nat.mul_div_cancel_left _ hpm1_pos
    remLen_eq := by
      rw [hv.remLen_eq]
      simp only [List.length_cons, nat_sub_eq, Nat.add_sub_cancel]
    uDen_pos := hv.uDen_pos
    u_bound := hv.u_bound
    lDen_pos := hv.lDen_pos
    l_bound := hv.l_bound
  }

lemma validMPState_include_gen {N p uP uQ lP lQ : ℕ} {stripped : Finset ℕ}
    {ps : List ℕ} {sufNum sufDen remLen : ℕ} {chosen : List ℕ}
    {has3 has5 has7 has11 has19 v3Fixed4 v7Fixed2 : Bool}
    {has3' has5' has7' has11' has19' v3Fixed4' v7Fixed2' : Bool}
    {count eNum eDen uNum uDen lNum lDen : ℕ}
    (hv : ValidMPState N stripped (p :: ps) sufNum sufDen remLen chosen
            has3 has5 has7 has11 has19 v3Fixed4 v7Fixed2
            count eNum eDen uNum uDen lNum lDen)
    (hp_in : p ∈ N.primeFactors \ stripped)
    (hhas3' : has3' = true ↔ 3 ∈ p :: chosen)
    (hhas5' : has5' = true ↔ 5 ∈ p :: chosen)
    (hhas7' : has7' = true ↔ 7 ∈ p :: chosen)
    (hhas11' : has11' = true ↔ 11 ∈ p :: chosen)
    (hhas19' : has19' = true ↔ 19 ∈ p :: chosen)
    (hv3' : 3 ∈ p :: chosen → (v3Fixed4' = true → N.factorization 3 = 4) ∧
                              (v3Fixed4' = false → 12 ≤ N.factorization 3))
    (hv7' : 7 ∈ p :: chosen → has3' = false → (v7Fixed2' = true → N.factorization 7 = 2) ∧
                                              (v7Fixed2' = false → 4 ≤ N.factorization 7))
    (hv3f' : v3Fixed4' = true → 3 ∈ p :: chosen)
    (hv7f' : v7Fixed2' = true → 7 ∈ p :: chosen ∧ has3' = false)
    (huQ_pos : 0 < uQ)
    (hu_step : sigma (p ^ N.factorization p) * uQ ≤ p ^ N.factorization p * uP)
    (hlQ_pos : 0 < lQ)
    (hl_step : lP * p ^ N.factorization p ≤ lQ * sigma (p ^ N.factorization p)) :
    ValidMPState N stripped ps (Nat.div sufNum p) (Nat.div sufDen (Nat.sub p 1)) (Nat.sub remLen 1)
      (p :: chosen) has3' has5' has7' has11' has19' v3Fixed4' v7Fixed2'
      (Nat.add count 1) (Nat.mul eNum p) (Nat.mul eDen (Nat.sub p 1))
      (Nat.mul uNum uP) (Nat.mul uDen uQ) (Nat.mul lNum lP) (Nat.mul lDen lQ) := by
  have hp_pr : p.Prime := hv.rest_pr p List.mem_cons_self
  have hp_pos : 0 < p := hp_pr.pos
  have hpm1_pos : 0 < p - 1 := by have := hp_pr.two_le; omega
  have hp_not_c : p ∉ chosen := hv.disj p List.mem_cons_self
  have hp_not_fin : p ∉ chosen.toFinset := by simpa [List.mem_toFinset] using hp_not_c
  have hp_not_ps : p ∉ ps := (List.nodup_cons.mp hv.rest_nd).1
  have hP_ins : prodPow N (p :: chosen).toFinset =
      p ^ N.factorization p * prodPow N chosen.toFinset := by
    simp only [List.toFinset_cons, prodPow, Finset.prod_insert hp_not_fin]
  have hS_ins : prodSigma N (p :: chosen).toFinset =
      sigma (p ^ N.factorization p) * prodSigma N chosen.toFinset := by
    simp only [List.toFinset_cons, prodSigma, Finset.prod_insert hp_not_fin]
  refine {
    rest_nd := (List.nodup_cons.mp hv.rest_nd).2
    rest_pw := (List.pairwise_cons.mp hv.rest_pw).2
    chosen_nd := List.nodup_cons.mpr ⟨hp_not_c, hv.chosen_nd⟩
    chosen_lt_rest := fun c hc r hr => by
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact (List.pairwise_cons.mp hv.rest_pw).1 r hr
      · exact hv.chosen_lt_rest c hc' r (List.mem_cons_of_mem p hr)
    disj := fun q hq hmem => by
      rcases List.mem_cons.mp hmem with rfl | hc
      · exact hp_not_ps hq
      · exact hv.disj q (List.mem_cons_of_mem p hq) hc
    rest_pr := fun q hq => hv.rest_pr q (List.mem_cons_of_mem p hq)
    chosen_pf := fun q hq => by
      rcases List.mem_cons.mp hq with rfl | hc
      · exact hp_in
      · exact hv.chosen_pf q hc
    cov := fun q hq => by
      rcases hv.cov q hq with hc | hr
      · exact Or.inl (List.mem_cons_of_mem p hc)
      · rcases List.mem_cons.mp hr with rfl | hps
        · exact Or.inl List.mem_cons_self
        · exact Or.inr hps
    has3_iff := hhas3'
    has5_iff := hhas5'
    has7_iff := hhas7'
    has11_iff := hhas11'
    has19_iff := hhas19'
    v3_spec := hv3'
    v7_spec := hv7'
    v3f_has3 := hv3f'
    v7f_has7 := hv7f'
    count_eq := by simp [hv.count_eq]
    eNum_eq := by simp only [NumberTheory.ReflectivePrimitives.prodList, nat_mul_eq, hv.eNum_eq, mul_comm]
    eDen_eq := by
      simp only [NumberTheory.ReflectivePrimitives.prodPredList, nat_mul_eq, nat_sub_eq, hv.eDen_eq, mul_comm]
    sufNum_eq := by
      rw [hv.sufNum_eq]
      simp only [NumberTheory.ReflectivePrimitives.prodList, nat_div_eq, nat_mul_eq]
      exact Nat.mul_div_cancel_left _ hp_pos
    sufDen_eq := by
      rw [hv.sufDen_eq]
      simp only [NumberTheory.ReflectivePrimitives.prodPredList, nat_div_eq, nat_mul_eq, nat_sub_eq]
      exact Nat.mul_div_cancel_left _ hpm1_pos
    remLen_eq := by
      rw [hv.remLen_eq]
      simp only [List.length_cons, nat_sub_eq, Nat.add_sub_cancel]
    uDen_pos := by simp only [nat_mul_eq]; exact Nat.mul_pos hv.uDen_pos huQ_pos
    u_bound := by
      rw [hS_ins, hP_ins]
      simp only [nat_mul_eq]
      calc sigma (p ^ N.factorization p) * prodSigma N chosen.toFinset * (uDen * uQ)
          = (sigma (p ^ N.factorization p) * uQ) * (prodSigma N chosen.toFinset * uDen) := by ring
        _ ≤ (p ^ N.factorization p * uP) * (prodPow N chosen.toFinset * uNum) :=
            Nat.mul_le_mul hu_step hv.u_bound
        _ = p ^ N.factorization p * prodPow N chosen.toFinset * (uNum * uP) := by ring
    lDen_pos := by simp only [nat_mul_eq]; exact Nat.mul_pos hv.lDen_pos hlQ_pos
    l_bound := by
      rw [hP_ins, hS_ins]
      simp only [nat_mul_eq]
      calc lNum * lP * (p ^ N.factorization p * prodPow N chosen.toFinset)
          = (lP * p ^ N.factorization p) * (lNum * prodPow N chosen.toFinset) := by ring
        _ ≤ (lQ * sigma (p ^ N.factorization p)) * (lDen * prodSigma N chosen.toFinset) :=
            Nat.mul_le_mul hl_step hv.l_bound
        _ = lDen * lQ * (sigma (p ^ N.factorization p) * prodSigma N chosen.toFinset) := by ring
  }

end UALBF.QPN.SecondLargest
