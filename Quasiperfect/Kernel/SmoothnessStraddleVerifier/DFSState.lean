import Quasiperfect.Kernel.SmoothnessStraddleVerifier.Straddle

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

/-! ### Part 6: Upgraded Reflective DFS & Skeleton Soundness -/

lemma euler_floor_contra {N uNum uDen : ℕ} {chosen rest : List ℕ}
    (h_qpn : IsQuasiperfect N)
    (hchosen_nd : chosen.Nodup)
    (hrest_nd : rest.Nodup)
    (hdisj : ∀ p ∈ rest, p ∉ chosen)
    (hrest_pr : ∀ p ∈ rest, p.Prime)
    (hchosen_pf : ∀ p ∈ chosen, p ∈ N.primeFactors)
    (hcov : ∀ p ∈ N.primeFactors, p ∈ chosen ∨ p ∈ rest)
    (hu_pos : 0 < uDen)
    (hu_bound : prodSigma N chosen.toFinset * uDen ≤ prodPow N chosen.toFinset * uNum)
    (hfloor : uNum * prodList rest ≤ 2 * (uDen * prodPredList rest)) :
    False := by
  have hsub_c : chosen.toFinset ⊆ N.primeFactors := fun p hp =>
    hchosen_pf p (List.mem_toFinset.mp hp)
  have hsub_r : N.primeFactors \ chosen.toFinset ⊆ rest.toFinset := by
    intro p hp
    rw [Finset.mem_sdiff, List.mem_toFinset] at hp
    rw [List.mem_toFinset]
    exact (hcov p hp.1).resolve_left hp.2
  have hN_ne : N ≠ 0 := h_qpn.1.ne'
  have htail_euler :
      prodSigma N (N.primeFactors \ chosen.toFinset) * prodPredList rest ≤
      prodPow N (N.primeFactors \ chosen.toFinset) * prodList rest := by
    rw [prodList_eq_finset hrest_nd, prodPredList_eq_finset hrest_nd]
    have h1 := qpn_tail_prod_euler (N := N) (T := chosen.toFinset)
    have h2 : (∏ p ∈ rest.toFinset \ (N.primeFactors \ chosen.toFinset), (p - 1)) ≤
        (∏ p ∈ rest.toFinset \ (N.primeFactors \ chosen.toFinset), p) := by
      apply Finset.prod_le_prod'
      intro p _
      omega
    rw [← Finset.prod_sdiff hsub_r, ← Finset.prod_sdiff hsub_r]
    have hmul := Nat.mul_le_mul h1 h2
    linarith
  have hcomb : sigma N * (uDen * prodPredList rest) ≤ N * (uNum * prodList rest) := by
    rw [sigma_split hN_ne hsub_c]
    have hps := prodPow_split hN_ne hsub_c
    have hmul := Nat.mul_le_mul hu_bound htail_euler
    calc prodSigma N chosen.toFinset * prodSigma N (N.primeFactors \ chosen.toFinset) *
          (uDen * prodPredList rest)
        = (prodSigma N chosen.toFinset * uDen) *
          (prodSigma N (N.primeFactors \ chosen.toFinset) * prodPredList rest) := by ring
      _ ≤ (prodPow N chosen.toFinset * uNum) *
          (prodPow N (N.primeFactors \ chosen.toFinset) * prodList rest) := hmul
      _ = (prodPow N chosen.toFinset * prodPow N (N.primeFactors \ chosen.toFinset)) *
          (uNum * prodList rest) := by ring
      _ = N * (uNum * prodList rest) := by rw [← hps]
  rw [h_qpn.2] at hcomb
  have hpos : 0 < uDen * prodPredList rest :=
    Nat.mul_pos hu_pos (NumberTheory.ReflectivePrimitives.prodPredList_pos (fun q hq => (hrest_pr q hq).two_le))
  have _ := hchosen_nd
  have _ := hdisj
  nlinarith

lemma euler_ceil_contra {N : ℕ} {chosen : List ℕ} {has3 : Bool}
    (h_qpn : IsQuasiperfect N)
    (hchosen_nd : chosen.Nodup)
    (hchosen_pf : ∀ p ∈ chosen, p ∈ N.primeFactors)
    (h3 : has3 = true → 3 ∣ N)
    (hno3 : has3 = false → N.gcd 3 = 1)
    (hceil : isEulerCeilingExceeded has3 (prodList chosen) (prodPredList chosen) = true) :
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
  cases has3 with
  | true =>
    have htot := qpn_totient_bound_div_3 h_qpn (h3 rfl)
    have hlt : (prodList chosen : ℚ) / (prodPredList chosen : ℚ) <
        ((UALBF.Manifest.EULER_CEILING_DIV_3_NUM : ℚ) /
          (UALBF.Manifest.EULER_CEILING_DIV_3_DEN : ℚ)) :=
      lt_of_le_of_lt hpref htot
    have hden_ceil_pos : (0 : ℚ) < (UALBF.Manifest.EULER_CEILING_DIV_3_DEN : ℚ) := by
      norm_num [UALBF.Manifest.EULER_CEILING_DIV_3_DEN]
    rw [div_lt_div_iff₀ hden_pos hden_ceil_pos] at hlt
    unfold isEulerCeilingExceeded ReflectiveCertCore.isEulerCeilingExceeded at hceil
    simp only [cond_true, Nat.ble_eq, nat_mul_eq] at hceil
    have hle_q : (UALBF.Manifest.EULER_CEILING_DIV_3_NUM : ℚ) * (prodPredList chosen : ℚ) ≤
        (UALBF.Manifest.EULER_CEILING_DIV_3_DEN : ℚ) * (prodList chosen : ℚ) := by
      exact_mod_cast hceil
    linarith
  | false =>
    have htot := qpn_totient_bound_coprime_3 h_qpn (hno3 rfl)
    have hlt : (prodList chosen : ℚ) / (prodPredList chosen : ℚ) <
        ((UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM : ℚ) /
          (UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN : ℚ)) :=
      lt_of_le_of_lt hpref htot
    have hden_ceil_pos : (0 : ℚ) < (UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN : ℚ) := by
      norm_num [UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN]
    rw [div_lt_div_iff₀ hden_pos hden_ceil_pos] at hlt
    unfold isEulerCeilingExceeded ReflectiveCertCore.isEulerCeilingExceeded at hceil
    simp only [cond_false, Nat.ble_eq, nat_mul_eq] at hceil
    have hle_q :
        (UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM : ℚ) * (prodPredList chosen : ℚ) ≤
        (UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN : ℚ) * (prodList chosen : ℚ) := by
      exact_mod_cast hceil
    linarith

lemma early_overflow_contra {N lNum lDen : ℕ} {chosen : List ℕ}
    (h_qpn : IsQuasiperfect N)
    (hchosen_pf : ∀ p ∈ chosen, p ∈ N.primeFactors)
    (hl_den_le : lDen ≤ prodPow N chosen.toFinset)
    (hl_bound : lNum * prodPow N chosen.toFinset ≤ lDen * prodSigma N chosen.toFinset)
    (hovf : isEarlyOverflow lNum lDen = true) :
    False := by
  unfold isEarlyOverflow at hovf
  simp only [Nat.blt_eq, nat_add_eq, nat_mul_eq] at hovf
  have hsub : chosen.toFinset ⊆ N.primeFactors := fun p hp =>
    hchosen_pf p (List.mem_toFinset.mp hp)
  have hlD_pos : 0 < lDen := by
    by_contra h0
    have hzd : lDen = 0 := by omega
    rw [hzd, zero_mul] at hl_bound
    have hpp_pos : 0 < prodPow N chosen.toFinset := prodPow_pos _ hsub
    have hzn : lNum = 0 := by
      rcases Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero hl_bound) with h | h
      · exact h
      · omega
    omega
  have hlDen_le_N : lDen ≤ N := by
    have hsplit := prodPow_split h_qpn.1.ne' hsub
    have hpos : 0 < prodPow N (N.primeFactors \ chosen.toFinset) :=
      prodPow_pos _ Finset.sdiff_subset
    have hle : prodPow N chosen.toFinset ≤ N := by
      calc prodPow N chosen.toFinset
          = prodPow N chosen.toFinset * 1 := (mul_one _).symm
        _ ≤ prodPow N chosen.toFinset * prodPow N (N.primeFactors \ chosen.toFinset) :=
            Nat.mul_le_mul_left _ hpos
        _ = N := hsplit.symm
    exact le_trans hl_den_le hle
  have h1 : 2 * lDen < lNum := by omega
  have h2 : lDen < (lNum - 2 * lDen) * lDen := by
    have hge2 : 2 ≤ lNum - 2 * lDen := by omega
    calc lDen
        < 2 * lDen := by omega
      _ ≤ (lNum - 2 * lDen) * lDen := Nat.mul_le_mul_right _ hge2
  exact qpn_abundant_contra h_qpn hsub hl_bound hlDen_le_N h1 h2

/-- Bundled soundness invariant for a DFS / skeleton state relative to a quasiperfect `N`. -/
structure ValidDFSState (N : ℕ)
    (rest : List ℕ) (sufNum sufDen remLen : ℕ) (chosen : List ℕ)
    (has3 has5 v3Fixed4 v7Fixed2 : Bool)
    (count eNum eDen uNum uDen lNum lDen : ℕ) : Prop where
  rest_nd : rest.Nodup
  rest_pw : rest.Pairwise (· < ·)
  chosen_nd : chosen.Nodup
  chosen_lt_rest : ∀ c ∈ chosen, ∀ r ∈ rest, c < r
  disj : ∀ p ∈ rest, p ∉ chosen
  rest_pr : ∀ p ∈ rest, p.Prime
  chosen_pf : ∀ p ∈ chosen, p ∈ N.primeFactors
  cov : ∀ p ∈ N.primeFactors, p ∈ chosen ∨ p ∈ rest
  has3_iff : has3 = true ↔ 3 ∈ chosen
  has5_iff : has5 = true ↔ 5 ∈ chosen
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
  lDen_le : lDen ≤ prodPow N chosen.toFinset
  l_bound : lNum * prodPow N chosen.toFinset ≤ lDen * prodSigma N chosen.toFinset

lemma not_mem_of_lt_head {q p : ℕ} {ps : List ℕ}
    (hpw : (p :: ps).Pairwise (· < ·)) (hlt : q < p) : q ∉ p :: ps := by
  intro hmem
  rcases List.mem_cons.mp hmem with rfl | hps
  · omega
  · have := (List.pairwise_cons.mp hpw).1 q hps
    omega

private lemma coprime_of_not_mem_rest_chosen {N q : ℕ} {rest chosen : List ℕ}
    (h_qpn : IsQuasiperfect N) (hq : q.Prime)
    (hcov : ∀ p ∈ N.primeFactors, p ∈ chosen ∨ p ∈ rest)
    (hnc : q ∉ chosen) (hnr : q ∉ rest) :
    Nat.Coprime N q := by
  have hndvd : ¬ (q ∣ N) := fun hd => by
    have hq_pf : q ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hd, h_qpn.1.ne'⟩
    rcases hcov q hq_pf with hc | hr
    · exact hnc hc
    · exact hnr hr
  exact ((hq.coprime_iff_not_dvd).mpr hndvd).symm

/-- Shared pruning contradiction helper used by both `checkSmoothnessDFS_sound` and
    `checkSmoothnessSkeletonAux_sound`. -/
lemma dfs_pruning_contra
    (h_omega : OmegaBoundsHyp)
    {N : ℕ}
    {rest : List ℕ} {sufNum sufDen remLen : ℕ} {chosen : List ℕ}
    {has3 has5 v3Fixed4 v7Fixed2 : Bool}
    {count eNum eDen uNum uDen lNum lDen : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hv : ValidDFSState N rest sufNum sufDen remLen chosen has3 has5 v3Fixed4 v7Fixed2
            count eNum eDen uNum uDen lNum lDen) :
    let no3 := !has3 && match rest with | [] => true | p :: _ => Nat.blt 3 p
    let no5 := !has5 && match rest with | [] => true | p :: _ => Nat.blt 5 p
    let ceilP := cond has3 (isEulerCeilingExceeded true eNum eDen)
                   (cond no3 (isEulerCeilingExceeded false eNum eDen) false)
    let floorP := Nat.ble (Nat.mul uNum sufNum) (Nat.mul 2 (Nat.mul uDen sufDen))
    let maxCount := Nat.add count remLen
    let omegaP := cond has3 (Nat.blt maxCount UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND)
                    (cond no3
                      (cond no5 (Nat.blt maxCount UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND)
                        (Nat.blt maxCount UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND))
                      false)
    let ovfP := isEarlyOverflow lNum lDen
    (ceilP = true ∨ floorP = true ∨ omegaP = true ∨ ovfP = true) → False := by
  intro no3 no5 ceilP floorP maxCount omegaP ovfP hpruned
  have h3_dvd : has3 = true → 3 ∣ N := fun h =>
    Nat.dvd_of_mem_primeFactors (hv.chosen_pf 3 (hv.has3_iff.mp h))
  have hno3_cop : no3 = true → N.gcd 3 = 1 := fun h => by
    change (!has3 && match rest with | [] => true | p :: _ => Nat.blt 3 p) = true at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    have h3_not_c : 3 ∉ chosen := fun hc => by
      have := hv.has3_iff.mpr hc; rw [h.1] at this; cases this
    have h3_not_r : 3 ∉ rest := by
      cases rest with
      | nil => simp
      | cons p ps =>
        have hlt : 3 < p := Nat.blt_eq.mp h.2
        exact not_mem_of_lt_head hv.rest_pw hlt
    exact (coprime_of_not_mem_rest_chosen h_qpn Nat.prime_three hv.cov h3_not_c h3_not_r).gcd_eq_one
  rcases hpruned with hceil | hfloor | homega | hovf
  · -- 1. Euler ceiling
    change cond has3 (isEulerCeilingExceeded true eNum eDen)
      (cond no3 (isEulerCeilingExceeded false eNum eDen) false) = true at hceil
    cases h3b : has3 with
    | true =>
      rw [h3b, cond_true, hv.eNum_eq, hv.eDen_eq] at hceil
      exact euler_ceil_contra (has3 := true) h_qpn hv.chosen_nd hv.chosen_pf
        (fun _ => h3_dvd h3b) (fun h => by cases h) hceil
    | false =>
      rw [h3b, cond_false] at hceil
      cases hn3 : no3 with
      | false => rw [hn3, cond_false] at hceil; cases hceil
      | true =>
        rw [hn3, cond_true, hv.eNum_eq, hv.eDen_eq] at hceil
        exact euler_ceil_contra (has3 := false) h_qpn hv.chosen_nd hv.chosen_pf
          (fun h => by cases h) (fun _ => hno3_cop hn3) hceil
  · -- 2. Euler floor
    change Nat.ble (Nat.mul uNum sufNum) (Nat.mul 2 (Nat.mul uDen sufDen)) = true at hfloor
    simp only [Nat.ble_eq, nat_mul_eq] at hfloor
    rw [hv.sufNum_eq, hv.sufDen_eq] at hfloor
    exact euler_floor_contra h_qpn hv.chosen_nd hv.rest_nd hv.disj hv.rest_pr hv.chosen_pf
      hv.cov hv.uDen_pos hv.u_bound hfloor
  · -- 3. Omega lower bounds
    have hcard_le : N.primeFactors.card ≤ chosen.length + rest.length := by
      have hsub : N.primeFactors ⊆ (chosen ++ rest).toFinset := fun q hq => by
        rw [List.mem_toFinset, List.mem_append]; exact hv.cov q hq
      calc N.primeFactors.card
          ≤ (chosen ++ rest).toFinset.card := Finset.card_le_card hsub
        _ ≤ (chosen ++ rest).length := List.toFinset_card_le _
        _ = chosen.length + rest.length := List.length_append
    change cond has3 (Nat.blt (Nat.add count remLen) UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND)
      (cond no3
        (cond no5 (Nat.blt (Nat.add count remLen) UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND)
          (Nat.blt (Nat.add count remLen) UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND))
        false) = true at homega
    cases h3b : has3 with
    | true =>
      rw [h3b, cond_true] at homega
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
          dsimp only [no5] at hn5
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hn5
          have h5_not_c : 5 ∉ chosen := fun hc => by
            have := hv.has5_iff.mpr hc; rw [hn5.1] at this; cases this
          have h5_not_r : 5 ∉ rest := by
            cases rest with
            | nil => simp
            | cons p ps =>
              have hlt : 5 < p := Nat.blt_eq.mp hn5.2
              exact not_mem_of_lt_head hv.rest_pw hlt
          have h5c : Nat.Coprime N 5 :=
            coprime_of_not_mem_rest_chosen h_qpn (by decide) hv.cov h5_not_c h5_not_r
          have hcop15 : N.gcd 15 = 1 :=
            (Nat.Coprime.mul_right (Nat.coprime_iff_gcd_eq_one.mpr hcop3) h5c).gcd_eq_one
          have h15 := qpn_coprime_15_omega_bound_of_cert h_omega h_qpn hcop15
          omega
        | false =>
          rw [hn5, cond_false] at homega
          simp only [Nat.blt_eq, nat_add_eq, hv.count_eq, hv.remLen_eq,
            UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND] at homega
          have h10 := h_omega.cop3_ge10 h_qpn hcop3
          omega
  · -- 4. Early lower-bound overflow
    exact early_overflow_contra h_qpn hv.chosen_pf hv.lDen_le hv.l_bound hovf

/-- Step helper: updates `ValidDFSState` when excluding `p` (when `p ∉ N.primeFactors`). -/
lemma validDFSState_exclude {N p : ℕ}
    {ps : List ℕ} {sufNum sufDen remLen : ℕ} {chosen : List ℕ}
    {has3 has5 v3Fixed4 v7Fixed2 : Bool}
    {count eNum eDen uNum uDen lNum lDen : ℕ}
    (hv : ValidDFSState N (p :: ps) sufNum sufDen remLen chosen has3 has5 v3Fixed4 v7Fixed2
            count eNum eDen uNum uDen lNum lDen)
    (hp_not : p ∉ N.primeFactors) :
    ValidDFSState N ps (Nat.div sufNum p) (Nat.div sufDen (Nat.sub p 1)) (Nat.sub remLen 1)
      chosen has3 has5 v3Fixed4 v7Fixed2 count eNum eDen uNum uDen lNum lDen := by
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
    lDen_le := hv.lDen_le
    l_bound := hv.l_bound
  }

/-- Generic include step for `p ∈ N.primeFactors` with supplied upper/lower factors. -/
lemma validDFSState_include_gen {N p uP uQ lP lQ : ℕ}
    {ps : List ℕ} {sufNum sufDen remLen : ℕ} {chosen : List ℕ}
    {has3 has5 v3Fixed4 v7Fixed2 has3' has5' v3Fixed4' v7Fixed2' : Bool}
    {count eNum eDen uNum uDen lNum lDen : ℕ}
    (hv : ValidDFSState N (p :: ps) sufNum sufDen remLen chosen has3 has5 v3Fixed4 v7Fixed2
            count eNum eDen uNum uDen lNum lDen)
    (hp_in : p ∈ N.primeFactors)
    (hhas3' : has3' = true ↔ 3 ∈ p :: chosen)
    (hhas5' : has5' = true ↔ 5 ∈ p :: chosen)
    (hv3' : 3 ∈ p :: chosen → (v3Fixed4' = true → N.factorization 3 = 4) ∧
                              (v3Fixed4' = false → 12 ≤ N.factorization 3))
    (hv7' : 7 ∈ p :: chosen → has3' = false → (v7Fixed2' = true → N.factorization 7 = 2) ∧
                                              (v7Fixed2' = false → 4 ≤ N.factorization 7))
    (hv3f' : v3Fixed4' = true → 3 ∈ p :: chosen)
    (hv7f' : v7Fixed2' = true → 7 ∈ p :: chosen ∧ has3' = false)
    (huQ_pos : 0 < uQ)
    (hu_step : sigma (p ^ N.factorization p) * uQ ≤ p ^ N.factorization p * uP)
    (hlQ_le : lQ ≤ p ^ N.factorization p)
    (hl_step : lP * p ^ N.factorization p ≤ lQ * sigma (p ^ N.factorization p)) :
    ValidDFSState N ps (Nat.div sufNum p) (Nat.div sufDen (Nat.sub p 1)) (Nat.sub remLen 1)
      (p :: chosen) has3' has5' v3Fixed4' v7Fixed2'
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
    lDen_le := by
      rw [hP_ins]
      simp only [nat_mul_eq]
      calc lDen * lQ = lQ * lDen := mul_comm _ _
        _ ≤ p ^ N.factorization p * prodPow N chosen.toFinset := Nat.mul_le_mul hlQ_le hv.lDen_le
    l_bound := by
      rw [hP_ins, hS_ins]
      simp only [nat_mul_eq]
      calc lNum * lP * (p ^ N.factorization p * prodPow N chosen.toFinset)
          = (lP * p ^ N.factorization p) * (lNum * prodPow N chosen.toFinset) := by ring
        _ ≤ (lQ * sigma (p ^ N.factorization p)) * (lDen * prodSigma N chosen.toFinset) :=
            Nat.mul_le_mul hl_step hv.l_bound
        _ = lDen * lQ * (sigma (p ^ N.factorization p) * prodSigma N chosen.toFinset) := by ring
  }

end UALBF.QPN.SmoothnessStraddle
