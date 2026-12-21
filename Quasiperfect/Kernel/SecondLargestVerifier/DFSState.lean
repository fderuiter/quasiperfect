import Quasiperfect.Kernel.SecondLargestVerifier.Trap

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

/-! ### Part 3: Generalized Multi-Prime DFS & Skeleton Soundness -/

structure ValidMPState (N : ℕ) (stripped : Finset ℕ)
    (rest : List ℕ) (sufNum sufDen remLen : ℕ) (chosen : List ℕ)
    (has3 has5 has7 has11 has19 v3Fixed4 v7Fixed2 : Bool)
    (count eNum eDen uNum uDen lNum lDen : ℕ) : Prop where
  rest_nd : rest.Nodup
  rest_pw : rest.Pairwise (· < ·)
  chosen_nd : chosen.Nodup
  chosen_lt_rest : ∀ c ∈ chosen, ∀ r ∈ rest, c < r
  disj : ∀ p ∈ rest, p ∉ chosen
  rest_pr : ∀ p ∈ rest, p.Prime
  chosen_pf : ∀ p ∈ chosen, p ∈ N.primeFactors \ stripped
  cov : ∀ p ∈ N.primeFactors \ stripped, p ∈ chosen ∨ p ∈ rest
  has3_iff : has3 = true ↔ 3 ∈ chosen
  has5_iff : has5 = true ↔ 5 ∈ chosen
  has7_iff : has7 = true ↔ 7 ∈ chosen
  has11_iff : has11 = true ↔ 11 ∈ chosen
  has19_iff : has19 = true ↔ 19 ∈ chosen
  v3_spec : 3 ∈ chosen → (v3Fixed4 = true → N.factorization 3 = 4) ∧
                         (v3Fixed4 = false → 12 ≤ N.factorization 3)
  v7_spec : 7 ∈ chosen → has3 = false → (v7Fixed2 = true → N.factorization 7 = 2) ∧
                                        (v7Fixed2 = false → 4 ≤ N.factorization 7)
  v3f_has3 : v3Fixed4 = true → 3 ∈ chosen
  v7f_has7 : v7Fixed2 = true → 7 ∈ chosen ∧ has3 = false
  count_eq : count = chosen.length
  eNum_eq : eNum = prodList chosen
  eDen_eq : eDen = prodPredList chosen
  sufNum_eq : sufNum = prodList rest
  sufDen_eq : sufDen = prodPredList rest
  remLen_eq : remLen = rest.length
  uDen_pos : 0 < uDen
  u_bound : prodSigma N chosen.toFinset * uDen ≤ prodPow N chosen.toFinset * uNum
  lDen_pos : 0 < lDen
  l_bound : lNum * prodPow N chosen.toFinset ≤ lDen * prodSigma N chosen.toFinset

lemma mp_euler_floor_contra {N starveNum starveDen uNum uDen : ℕ} {stripped : Finset ℕ}
    {chosen rest : List ℕ}
    (hstarve : starveNum * prodPow N (N.primeFactors \ stripped) <
      starveDen * prodSigma N (N.primeFactors \ stripped))
    (hrest_nd : rest.Nodup)
    (hrest_pr : ∀ p ∈ rest, p.Prime)
    (hchosen_pf : ∀ p ∈ chosen, p ∈ N.primeFactors \ stripped)
    (hcov : ∀ p ∈ N.primeFactors \ stripped, p ∈ chosen ∨ p ∈ rest)
    (hu_pos : 0 < uDen)
    (hu_bound : prodSigma N chosen.toFinset * uDen ≤ prodPow N chosen.toFinset * uNum)
    (hfloor : starveDen * (uNum * prodList rest) ≤ starveNum * (uDen * prodPredList rest)) :
    False := by
  set S := N.primeFactors \ stripped
  have hsub_c : chosen.toFinset ⊆ S := fun p hp =>
    hchosen_pf p (List.mem_toFinset.mp hp)
  have hsub_r : S \ chosen.toFinset ⊆ rest.toFinset := by
    intro p hp
    rw [Finset.mem_sdiff, List.mem_toFinset] at hp
    rw [List.mem_toFinset]
    exact (hcov p hp.1).resolve_left hp.2
  have htail_euler :
      prodSigma N (S \ chosen.toFinset) * prodPredList rest ≤
      prodPow N (S \ chosen.toFinset) * prodList rest := by
    rw [prodList_eq_finset hrest_nd, prodPredList_eq_finset hrest_nd]
    have h1 : prodSigma N (S \ chosen.toFinset) * (∏ p ∈ S \ chosen.toFinset, (p - 1)) ≤
        prodPow N (S \ chosen.toFinset) * (∏ p ∈ S \ chosen.toFinset, p) := by
      have hsub_pf : S \ chosen.toFinset ⊆ N.primeFactors :=
        Finset.Subset.trans Finset.sdiff_subset Finset.sdiff_subset
      simp only [prodSigma, prodPow, ← Finset.prod_mul_distrib]
      apply Finset.prod_le_prod'
      intro p hp
      have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (hsub_pf hp)
      exact le_of_lt (sigma_pp_lt_euler hp_prime)
    have h2 : (∏ p ∈ rest.toFinset \ (S \ chosen.toFinset), (p - 1)) ≤
        (∏ p ∈ rest.toFinset \ (S \ chosen.toFinset), p) := by
      apply Finset.prod_le_prod'
      intro p _
      omega
    rw [← Finset.prod_sdiff hsub_r, ← Finset.prod_sdiff hsub_r]
    have hmul := Nat.mul_le_mul h1 h2
    linarith
  have hS_pow : prodPow N chosen.toFinset * prodPow N (S \ chosen.toFinset) = prodPow N S := by
    simp only [prodPow]
    rw [mul_comm, Finset.prod_sdiff hsub_c]
  have hS_sig : prodSigma N chosen.toFinset * prodSigma N (S \ chosen.toFinset) = prodSigma N S := by
    simp only [prodSigma]
    rw [mul_comm, Finset.prod_sdiff hsub_c]
  have hcomb : prodSigma N S * (uDen * prodPredList rest) ≤
      prodPow N S * (uNum * prodList rest) := by
    have hmul := Nat.mul_le_mul hu_bound htail_euler
    calc prodSigma N S * (uDen * prodPredList rest)
        = (prodSigma N chosen.toFinset * prodSigma N (S \ chosen.toFinset)) *
          (uDen * prodPredList rest) := by rw [← hS_sig]
      _ = (prodSigma N chosen.toFinset * uDen) *
          (prodSigma N (S \ chosen.toFinset) * prodPredList rest) := by ring
      _ ≤ (prodPow N chosen.toFinset * uNum) *
          (prodPow N (S \ chosen.toFinset) * prodList rest) := hmul
      _ = (prodPow N chosen.toFinset * prodPow N (S \ chosen.toFinset)) *
          (uNum * prodList rest) := by ring
      _ = prodPow N S * (uNum * prodList rest) := by rw [hS_pow]
  have hpos : 0 < uDen * prodPredList rest :=
    Nat.mul_pos hu_pos (NumberTheory.ReflectivePrimitives.prodPredList_pos (fun q hq => (hrest_pr q hq).two_le))
  have hle : starveDen * prodSigma N S * (uDen * prodPredList rest) ≤
      starveNum * prodPow N S * (uDen * prodPredList rest) := by
    calc starveDen * prodSigma N S * (uDen * prodPredList rest)
        = starveDen * (prodSigma N S * (uDen * prodPredList rest)) := by ring
      _ ≤ starveDen * (prodPow N S * (uNum * prodList rest)) := Nat.mul_le_mul_left starveDen hcomb
      _ = prodPow N S * (starveDen * (uNum * prodList rest)) := by ring
      _ ≤ prodPow N S * (starveNum * (uDen * prodPredList rest)) := Nat.mul_le_mul_left _ hfloor
      _ = starveNum * prodPow N S * (uDen * prodPredList rest) := by ring
  have hfinal : starveDen * prodSigma N (N.primeFactors \ stripped) ≤
      starveNum * prodPow N (N.primeFactors \ stripped) :=
    Nat.le_of_mul_le_mul_right hle hpos
  exact Nat.not_lt.mpr hfinal hstarve

lemma mp_early_overflow_contra {N lNum lDen : ℕ} {stripped : Finset ℕ} {chosen : List ℕ}
    (hovf_trap : prodSigma N (N.primeFactors \ stripped) <
      2 * prodPow N (N.primeFactors \ stripped))
    (hchosen_pf : ∀ p ∈ chosen, p ∈ N.primeFactors \ stripped)
    (hlD_pos : 0 < lDen)
    (hl_bound : lNum * prodPow N chosen.toFinset ≤ lDen * prodSigma N chosen.toFinset)
    (hovf : isSmallCofactorOverflow lNum lDen = true) :
    False := by
  unfold isSmallCofactorOverflow at hovf
  simp only [Nat.ble_eq, nat_mul_eq] at hovf
  set S := N.primeFactors \ stripped
  have hsub : chosen.toFinset ⊆ S := fun p hp => hchosen_pf p (List.mem_toFinset.mp hp)
  have hS_pow : prodPow N chosen.toFinset * prodPow N (S \ chosen.toFinset) = prodPow N S := by
    simp only [prodPow]; rw [mul_comm, Finset.prod_sdiff hsub]
  have hS_sig : prodSigma N chosen.toFinset * prodSigma N (S \ chosen.toFinset) = prodSigma N S := by
    simp only [prodSigma]; rw [mul_comm, Finset.prod_sdiff hsub]
  have htail_ge : prodPow N (S \ chosen.toFinset) ≤ prodSigma N (S \ chosen.toFinset) :=
    prodPow_le_prodSigma N _ (Finset.Subset.trans Finset.sdiff_subset Finset.sdiff_subset)
  have h2_le : 2 * prodPow N S * lDen ≤ prodSigma N S * lDen := by
    calc 2 * prodPow N S * lDen
        = (2 * lDen) * prodPow N chosen.toFinset * prodPow N (S \ chosen.toFinset) := by
            rw [← hS_pow]; ring
      _ ≤ lNum * prodPow N chosen.toFinset * prodPow N (S \ chosen.toFinset) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hovf)
      _ ≤ lDen * prodSigma N chosen.toFinset * prodSigma N (S \ chosen.toFinset) :=
          Nat.mul_le_mul hl_bound htail_ge
      _ = (prodSigma N chosen.toFinset * prodSigma N (S \ chosen.toFinset)) * lDen := by ring
      _ = prodSigma N S * lDen := by rw [hS_sig]
  have hfinal : 2 * prodPow N (N.primeFactors \ stripped) ≤
      prodSigma N (N.primeFactors \ stripped) :=
    Nat.le_of_mul_le_mul_right h2_le hlD_pos
  exact Nat.not_lt.mpr hfinal hovf_trap

lemma mp_coprime_of_not_mem {N q : ℕ} {stripped : Finset ℕ} {rest chosen : List ℕ}
    (h_qpn : IsQuasiperfect N) (hq : q.Prime) (hq_not_stripped : q ∉ stripped)
    (hcov : ∀ p ∈ N.primeFactors \ stripped, p ∈ chosen ∨ p ∈ rest)
    (hnc : q ∉ chosen) (hnr : q ∉ rest) :
    Nat.Coprime N q := by
  have hndvd : ¬ (q ∣ N) := fun hd => by
    have hq_pf : q ∈ N.primeFactors \ stripped :=
      Finset.mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq, hd, h_qpn.1.ne'⟩, hq_not_stripped⟩
    rcases hcov q hq_pf with hc | hr
    · exact hnc hc
    · exact hnr hr
  exact ((hq.coprime_iff_not_dvd).mpr hndvd).symm

private lemma euler_ceil_nat_contra {N cNum cDen : ℕ} {chosen : List ℕ}
    (h_qpn : IsQuasiperfect N)
    (hchosen_nd : chosen.Nodup)
    (hchosen_pf : ∀ p ∈ chosen, p ∈ N.primeFactors)
    (hcDen_pos : 0 < cDen)
    (htot : (N : ℚ) / (N.totient : ℚ) < (cNum : ℚ) / (cDen : ℚ))
    (hble : Nat.ble (Nat.mul cNum (prodPredList chosen)) (Nat.mul cDen (prodList chosen)) = true) :
    False := by
  have hN_gt1 : N > 1 := qpn_gt_one h_qpn
  have hsub : chosen.toFinset ⊆ N.primeFactors := fun p hp =>
    hchosen_pf p (List.mem_toFinset.mp hp)
  have hpr : ∀ p ∈ chosen, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (hchosen_pf p hp)
  have hpref := prefix_euler_prod_le_totient_ratio hN_gt1 hsub
  rw [euler_prod_rat_eq hchosen_nd hpr] at hpref
  have hden_pos : (0 : ℚ) < (prodPredList chosen : ℚ) := by
    exact_mod_cast NumberTheory.ReflectivePrimitives.prodPredList_pos (fun q hq => (hpr q hq).two_le)
  have hlt : (prodList chosen : ℚ) / (prodPredList chosen : ℚ) < (cNum : ℚ) / (cDen : ℚ) :=
    lt_of_le_of_lt hpref htot
  have hcDen_q : (0 : ℚ) < (cDen : ℚ) := Nat.cast_pos.mpr hcDen_pos
  rw [div_lt_div_iff₀ hden_pos hcDen_q] at hlt
  simp only [Nat.ble_eq, nat_mul_eq] at hble
  have hle_q : (cNum : ℚ) * (prodPredList chosen : ℚ) ≤ (cDen : ℚ) * (prodList chosen : ℚ) := by
    exact_mod_cast hble
  linarith

lemma euler_ceil5_contra {N : ℕ} {chosen : List ℕ} {has3 no3 no5 no7 has11 has19 : Bool}
    (h_qpn : IsQuasiperfect N)
    (hchosen_nd : chosen.Nodup)
    (hchosen_pf : ∀ p ∈ chosen, p ∈ N.primeFactors)
    (h3 : has3 = true → 3 ∣ N)
    (h11 : has11 = true → 11 ∣ N)
    (h19 : has19 = true → 19 ∣ N)
    (hno3 : no3 = true → N.gcd 3 = 1)
    (hno5 : no5 = true → Nat.Coprime N 5)
    (hno7 : no7 = true → Nat.Coprime N 7)
    (hceil : isEulerCeilingExceeded5 has3 no3 no5 no7 has11 has19
      (prodList chosen) (prodPredList chosen) = true) :
    False := by
  unfold isEulerCeilingExceeded5 at hceil
  cases h3b : has3 with
  | true =>
    rw [h3b, cond_true] at hceil
    cases h11b : has11 with
    | true =>
      rw [h11b, cond_true] at hceil
      have h33 : 33 ∣ N :=
        (by decide : Nat.Coprime 3 11).mul_dvd_of_dvd_of_dvd (h3 h3b) (h11 h11b)
      exact euler_ceil_nat_contra h_qpn hchosen_nd hchosen_pf
        (by decide : 0 < UALBF.Manifest.EULER_CEILING_DIV_33_DEN)
        (qpn_totient_bound_div_33 h_qpn h33) hceil
    | false =>
      rw [h11b, cond_false] at hceil
      exact euler_ceil_nat_contra h_qpn hchosen_nd hchosen_pf
        (by decide : 0 < UALBF.Manifest.EULER_CEILING_DIV_3_DEN)
        (qpn_totient_bound_div_3 h_qpn (h3 h3b)) hceil
  | false =>
    rw [h3b, cond_false] at hceil
    cases hn3 : no3 with
    | false => rw [hn3, cond_false] at hceil; cases hceil
    | true =>
      rw [hn3, cond_true] at hceil
      have hcop3 : N.gcd 3 = 1 := hno3 hn3
      cases hn57 : (no5 && no7) with
      | true =>
        rw [hn57, cond_true] at hceil
        simp only [Bool.and_eq_true] at hn57
        have hcop15 : Nat.Coprime N 15 :=
          Nat.Coprime.mul_right (Nat.coprime_iff_gcd_eq_one.mpr hcop3) (hno5 hn57.1)
        have hcop105 : N.gcd 105 = 1 :=
          (Nat.Coprime.mul_right hcop15 (hno7 hn57.2)).gcd_eq_one
        exact euler_ceil_nat_contra h_qpn hchosen_nd hchosen_pf
          (by decide : 0 < UALBF.Manifest.EULER_CEILING_COPRIME_105_DEN)
          (qpn_totient_bound_coprime_105 h_qpn hcop105) hceil
      | false =>
        rw [hn57, cond_false] at hceil
        cases h19b : has19 with
        | true =>
          rw [h19b, cond_true] at hceil
          exact euler_ceil_nat_contra h_qpn hchosen_nd hchosen_pf
            (by decide : 0 < UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_DEN)
            (qpn_totient_bound_coprime_3_div_19 h_qpn hcop3 (h19 h19b)) hceil
        | false =>
          rw [h19b, cond_false] at hceil
          exact euler_ceil_nat_contra h_qpn hchosen_nd hchosen_pf
            (by decide : 0 < UALBF.Manifest.EULER_CEILING_DEN)
            (qpn_totient_bound_coprime_3 h_qpn hcop3) hceil

lemma mp_dfs_pruning_contra {N strippedCount p1Min starveNum starveDen : ℕ}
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
        have h7 := qpn_div_3_omega_bound h_qpn (h3_dvd h3b)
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
          have h15 := qpn_coprime_15_omega_bound h_qpn hcop15
          omega
        | false =>
          rw [hn5, cond_false] at homega
          simp only [Nat.blt_eq, nat_add_eq, hv.count_eq, hv.remLen_eq,
            UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND] at homega
          have h10 := qpn_coprime_3_omega_ge_10 h_qpn hcop3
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
