import Quasiperfect.Kernel.SecondLargestVerifier.Trap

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

lemma euler_ceil_nat_contra {N cNum cDen : ℕ} {chosen : List ℕ}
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


end UALBF.QPN.SecondLargest
