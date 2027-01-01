import Quasiperfect.Kernel.SecondLargestVerifier.DFSState
import Quasiperfect.Kernel.SmoothnessIncrementalCore
import Quasiperfect.Kernel.SmoothnessStraddleVerifier.DFS
import Quasiperfect.LargestPrimeFactor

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
open UALBF.QPN.SecondLargest (isEulerCeilingExceeded5 euler_ceil5_contra)
open UALBF.QPN.Valuation
open UALBF.QPN.ValuationOrder
open UALBF.QPN.ValuationOrderCert

/-! ### Part 1: Composite Gap & Helper Soundness -/

private lemma allCompositeBetweenAux_sound :
    ∀ (steps x : ℕ), allCompositeBetweenAux steps x = true →
      ∀ q : ℕ, x ≤ q → q < x + steps → ¬ q.Prime
  | 0, _, _, _, h1, h2 => by omega
  | steps + 1, x, h, q, h1, h2 => by
    unfold allCompositeBetweenAux at h
    cases hc : isComposite x with
    | false => rw [hc, cond_false] at h; cases h
    | true =>
      rw [hc, cond_true] at h
      by_cases hqx : q = x
      · subst hqx; exact not_prime_of_isComposite hc
      · exact allCompositeBetweenAux_sound steps (x + 1) h q (by omega) (by omega)

lemma checkNoPrimesBetween_sound {pTarget pNext : ℕ}
    (h : checkNoPrimesBetween pTarget pNext = true) :
    pTarget < pNext ∧ ∀ q : ℕ, pTarget < q → q < pNext → ¬ q.Prime := by
  unfold checkNoPrimesBetween at h
  simp only [Bool.and_eq_true, Nat.blt_eq, nat_sub_eq, nat_add_eq] at h
  refine ⟨h.1, fun q hlo hhi => ?_⟩
  exact allCompositeBetweenAux_sound (pNext - pTarget - 1) (pTarget + 1) h.2 q
    (by omega) (by omega)

lemma memNat_iff_mem (x : ℕ) :
    ∀ l : List ℕ, SmoothnessStraddle.memNat x l = true ↔ x ∈ l
  | [] => by simp [SmoothnessStraddle.memNat, NumberTheory.ReflectivePrimitives.memNat]
  | y :: ys => by
    change cond (Nat.beq x y) true (SmoothnessStraddle.memNat x ys) = true ↔ x ∈ y :: ys
    rw [cond_eq_ite]
    split_ifs with hxy
    · simp [Nat.beq_eq.mp hxy]
    · simp [memNat_iff_mem x ys, show x ≠ y from fun h => hxy (Nat.beq_eq.mpr h)]

lemma hasPrimeBelowGe_iff (p2Min pTarget : ℕ) :
    ∀ l : List ℕ, hasPrimeBelowGe p2Min pTarget l = true ↔ ∃ q ∈ l, q ≠ pTarget ∧ p2Min ≤ q
  | [] => by simp [hasPrimeBelowGe]
  | q :: qs => by
    unfold hasPrimeBelowGe
    rw [cond_eq_ite]
    split_ifs with hq
    · simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq] at hq
      have hne : q ≠ pTarget := fun heq => by rw [heq, Nat.beq_refl] at hq; cases hq.1
      exact ⟨fun _ => ⟨q, List.mem_cons_self, hne, hq.2⟩, fun _ => rfl⟩
    · rw [hasPrimeBelowGe_iff p2Min pTarget qs]
      constructor
      · rintro ⟨r, hr, hne, hge⟩
        exact ⟨r, List.mem_cons_of_mem q hr, hne, hge⟩
      · rintro ⟨r, hr, hne, hge⟩
        rcases List.mem_cons.mp hr with rfl | hr'
        · exfalso
          apply hq
          simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq]
          refine ⟨?_, hge⟩
          cases hb : Nat.beq r pTarget with
          | false => rfl
          | true => exact absurd (Nat.beq_eq.mp hb) hne
        · exact ⟨r, hr', hne, hge⟩

/-! ### Part 2: Incremental Fixed-Max-Prime DFS State & Pruning Soundness -/

structure ValidIncDFSState (N pTarget p2Min : ℕ) (split17 split7 : Bool)
    (rest : List ℕ) (sufNum sufDen remLen : ℕ) (chosen : List ℕ)
    (has3 has5 has7 has11 has19 hasP2 v3Fixed4 v7Fixed2 v7Fixed4 v17Fixed2 : Bool)
    (count eNum eDen uNum uDen lNum lDen : ℕ) : Prop where
  pTarget_gt19 : 19 < pTarget
  pTarget_mem : pTarget ∈ chosen
  rest_nd : rest.Nodup
  rest_pw : rest.Pairwise (· < ·)
  chosen_nd : chosen.Nodup
  chosen_below_lt_rest : ∀ c ∈ chosen, c ≠ pTarget → ∀ r ∈ rest, c < r
  rest_lt_pTarget : ∀ r ∈ rest, r < pTarget
  disj : ∀ p ∈ rest, p ∉ chosen
  rest_pr : ∀ p ∈ rest, p.Prime
  chosen_pf : ∀ p ∈ chosen, p ∈ N.primeFactors
  cov : ∀ p ∈ N.primeFactors, p ∈ chosen ∨ p ∈ rest
  has3_iff : has3 = true ↔ 3 ∈ chosen
  has5_iff : has5 = true ↔ 5 ∈ chosen
  has7_iff : has7 = true ↔ 7 ∈ chosen
  has11_iff : has11 = true ↔ 11 ∈ chosen
  has19_iff : has19 = true ↔ 19 ∈ chosen
  hasP2_iff : hasP2 = true ↔ ∃ q ∈ chosen, q ≠ pTarget ∧ p2Min ≤ q
  v3_spec : 3 ∈ chosen → (v3Fixed4 = true → N.factorization 3 = 4) ∧
                         (v3Fixed4 = false → 12 ≤ N.factorization 3)
  v7_spec : 7 ∈ chosen → has3 = false → (v7Fixed2 = true → N.factorization 7 = 2) ∧
                                        (v7Fixed2 = false → 4 ≤ N.factorization 7)
  v7_spec_s7 : split7 = true → 7 ∈ chosen →
    (has3 = false → v7Fixed2 = true → N.factorization 7 = 2) ∧
    (v7Fixed4 = true → N.factorization 7 = 4) ∧
    ((!has3 && v7Fixed2) = false → v7Fixed4 = false → 8 ≤ N.factorization 7)
  v17_spec : split17 = true → 17 ∈ chosen → (v17Fixed2 = true → N.factorization 17 = 2) ∧
                                            (v17Fixed2 = false → 8 ≤ N.factorization 17)
  v3f_has3 : v3Fixed4 = true → 3 ∈ chosen
  v7f_has7 : v7Fixed2 = true → 7 ∈ chosen ∧ has3 = false
  v7f4_has7 : v7Fixed4 = true → split7 = true ∧ 7 ∈ chosen
  v17f_has17 : v17Fixed2 = true → split17 = true ∧ 17 ∈ chosen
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

private lemma inc_coprime_of_not_mem {N q : ℕ} {rest chosen : List ℕ}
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

lemma inc_pruning_peel
    (h_omega : OmegaBoundsHyp)
    {N pTarget p2Min : ℕ} {split17 split7 : Bool}
    {rest : List ℕ} {sufNum sufDen remLen : ℕ} {chosen : List ℕ}
    {has3 has5 has7 has11 has19 hasP2 v3Fixed4 v7Fixed2 v7Fixed4 v17Fixed2 : Bool}
    {count eNum eDen uNum uDen lNum lDen : ℕ}
    {k : Bool}
    (h_qpn : IsQuasiperfect N)
    (hdiv3no5 : 3 ∣ N → ¬(5 ∣ N) → 8 ≤ N.primeFactors.card)
    (hv : ValidIncDFSState N pTarget p2Min split17 split7 rest sufNum sufDen remLen chosen
            has3 has5 has7 has11 has19 hasP2 v3Fixed4 v7Fixed2 v7Fixed4 v17Fixed2
            count eNum eDen uNum uDen lNum lDen)
    (hcheck :
      let no3 := !has3 && match (generalizing := false) rest with | [] => true | p :: _ => Nat.blt 3 p
      let no5 := !has5 && match (generalizing := false) rest with | [] => true | p :: _ => Nat.blt 5 p
      let no7 := !has7 && match (generalizing := false) rest with | [] => true | p :: _ => Nat.blt 7 p
      cond (isEulerCeilingExceeded5 has3 no3 no5 no7 has11 has19 eNum eDen) true
        (cond (Nat.ble (Nat.mul uNum sufNum) (Nat.mul 2 (Nat.mul uDen sufDen))) true
          (let maxCount := Nat.add count remLen
           let omegaPruned :=
             cond has3
               (cond no5
                 (Nat.blt maxCount 8)
                 (Nat.blt maxCount UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND))
               (cond no3
                 (cond no5
                   (Nat.blt maxCount UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND)
                   (cond no7
                     (Nat.blt maxCount 12)
                     (Nat.blt maxCount UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND)))
                 false)
           cond omegaPruned true
             (cond (isEarlyOverflow lNum lDen) true k))) = true) :
    k = true := by
  let no3 := !has3 && match rest with | [] => true | p :: _ => Nat.blt 3 p
  let no5 := !has5 && match rest with | [] => true | p :: _ => Nat.blt 5 p
  let no7 := !has7 && match rest with | [] => true | p :: _ => Nat.blt 7 p
  have hcheck : cond (isEulerCeilingExceeded5 has3 no3 no5 no7 has11 has19 eNum eDen) true
      (cond (Nat.ble (Nat.mul uNum sufNum) (Nat.mul 2 (Nat.mul uDen sufDen))) true
        (cond
          (cond has3
            (cond no5
              (Nat.blt (Nat.add count remLen) 8)
              (Nat.blt (Nat.add count remLen) UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND))
            (cond no3
              (cond no5
                (Nat.blt (Nat.add count remLen) UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND)
                (cond no7
                  (Nat.blt (Nat.add count remLen) 12)
                  (Nat.blt (Nat.add count remLen) UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND)))
              false))
          true
          (cond (isEarlyOverflow lNum lDen) true k))) = true := by
    cases rest <;> exact hcheck
  have h3_dvd : has3 = true → 3 ∣ N := fun h =>
    Nat.dvd_of_mem_primeFactors (hv.chosen_pf 3 (hv.has3_iff.mp h))
  have h11_dvd : has11 = true → 11 ∣ N := fun h =>
    Nat.dvd_of_mem_primeFactors (hv.chosen_pf 11 (hv.has11_iff.mp h))
  have h19_dvd : has19 = true → 19 ∣ N := fun h =>
    Nat.dvd_of_mem_primeFactors (hv.chosen_pf 19 (hv.has19_iff.mp h))
  have hno3_cop : no3 = true → N.gcd 3 = 1 := fun h => by
    dsimp only [no3] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    have h3_not_c : 3 ∉ chosen := fun hc => by
      have := hv.has3_iff.mpr hc; rw [h.1] at this; cases this
    have h3_not_r : 3 ∉ rest := by
      cases rest with
      | nil => simp
      | cons p ps => exact not_mem_of_lt_head hv.rest_pw (Nat.blt_eq.mp h.2)
    exact (inc_coprime_of_not_mem h_qpn Nat.prime_three hv.cov h3_not_c h3_not_r).gcd_eq_one
  have hno5_cop : no5 = true → Nat.Coprime N 5 := fun h => by
    dsimp only [no5] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    have h5_not_c : 5 ∉ chosen := fun hc => by
      have := hv.has5_iff.mpr hc; rw [h.1] at this; cases this
    have h5_not_r : 5 ∉ rest := by
      cases rest with
      | nil => simp
      | cons p ps => exact not_mem_of_lt_head hv.rest_pw (Nat.blt_eq.mp h.2)
    exact inc_coprime_of_not_mem h_qpn (by decide) hv.cov h5_not_c h5_not_r
  have hno7_cop : no7 = true → Nat.Coprime N 7 := fun h => by
    dsimp only [no7] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    have h7_not_c : 7 ∉ chosen := fun hc => by
      have := hv.has7_iff.mpr hc; rw [h.1] at this; cases this
    have h7_not_r : 7 ∉ rest := by
      cases rest with
      | nil => simp
      | cons p ps => exact not_mem_of_lt_head hv.rest_pw (Nat.blt_eq.mp h.2)
    exact inc_coprime_of_not_mem h_qpn (by decide) hv.cov h7_not_c h7_not_r
  cases h1 : isEulerCeilingExceeded5 has3 no3 no5 no7 has11 has19 eNum eDen with
  | true =>
    rw [hv.eNum_eq, hv.eDen_eq] at h1
    exact False.elim (euler_ceil5_contra h_qpn hv.chosen_nd hv.chosen_pf
      h3_dvd h11_dvd h19_dvd hno3_cop hno5_cop hno7_cop h1)
  | false =>
    rw [h1, cond_false] at hcheck
    cases h2 : Nat.ble (Nat.mul uNum sufNum) (Nat.mul 2 (Nat.mul uDen sufDen)) with
    | true =>
      simp only [Nat.ble_eq, nat_mul_eq] at h2
      rw [hv.sufNum_eq, hv.sufDen_eq] at h2
      exact False.elim (euler_floor_contra h_qpn hv.chosen_nd hv.rest_nd hv.disj hv.rest_pr
        hv.chosen_pf hv.cov hv.uDen_pos hv.u_bound h2)
    | false =>
      rw [h2, cond_false] at hcheck
      cases h3 : cond has3
          (cond no5
            (Nat.blt (Nat.add count remLen) 8)
            (Nat.blt (Nat.add count remLen) UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND))
          (cond no3
            (cond no5
              (Nat.blt (Nat.add count remLen) UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND)
              (cond no7
                (Nat.blt (Nat.add count remLen) 12)
                (Nat.blt (Nat.add count remLen) UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND)))
            false) with
      | true =>
        exfalso
        have hcard_le : N.primeFactors.card ≤ chosen.length + rest.length := by
          have hsub : N.primeFactors ⊆ (chosen ++ rest).toFinset := fun q hq => by
            rw [List.mem_toFinset, List.mem_append]; exact hv.cov q hq
          calc N.primeFactors.card
              ≤ (chosen ++ rest).toFinset.card := Finset.card_le_card hsub
            _ ≤ (chosen ++ rest).length := List.toFinset_card_le _
            _ = chosen.length + rest.length := List.length_append
        cases h3b : has3 with
        | true =>
          rw [h3b, cond_true] at h3
          cases hn5 : no5 with
          | true =>
            rw [hn5, cond_true] at h3
            simp only [Nat.blt_eq, nat_add_eq, hv.count_eq, hv.remLen_eq] at h3
            have h5ndvd : ¬(5 ∣ N) :=
              ((by decide : Nat.Prime 5).coprime_iff_not_dvd).mp (hno5_cop hn5).symm
            have h8 := hdiv3no5 (h3_dvd h3b) h5ndvd
            omega
          | false =>
            rw [hn5, cond_false] at h3
            simp only [Nat.blt_eq, nat_add_eq, hv.count_eq, hv.remLen_eq,
              UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND] at h3
            have h7 := h_omega.div3_ge7 h_qpn (h3_dvd h3b)
            simp only [UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS] at h7
            omega
        | false =>
          rw [h3b, cond_false] at h3
          cases hn3 : no3 with
          | false => rw [hn3, cond_false] at h3; cases h3
          | true =>
            rw [hn3, cond_true] at h3
            have hcop3 := hno3_cop hn3
            cases hn5 : no5 with
            | true =>
              rw [hn5, cond_true] at h3
              simp only [Nat.blt_eq, nat_add_eq, hv.count_eq, hv.remLen_eq] at h3
              have hcop15 : N.gcd 15 = 1 :=
                (Nat.Coprime.mul_right (Nat.coprime_iff_gcd_eq_one.mpr hcop3)
                  (hno5_cop hn5)).gcd_eq_one
              have h15 := qpn_coprime_15_omega_bound_of_cert h_omega h_qpn hcop15
              omega
            | false =>
              rw [hn5, cond_false] at h3
              cases hn7 : no7 with
              | true =>
                rw [hn7, cond_true] at h3
                simp only [Nat.blt_eq, nat_add_eq, hv.count_eq, hv.remLen_eq] at h3
                have hcop21 : N.gcd 21 = 1 :=
                  (Nat.Coprime.mul_right (Nat.coprime_iff_gcd_eq_one.mpr hcop3)
                    (hno7_cop hn7)).gcd_eq_one
                have h12 := h_omega.cop21_ge12 h_qpn hcop21
                omega
              | false =>
                rw [hn7, cond_false] at h3
                simp only [Nat.blt_eq, nat_add_eq, hv.count_eq, hv.remLen_eq,
                  UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND] at h3
                have h10 := h_omega.cop3_ge10 h_qpn hcop3
                omega
      | false =>
        rw [h3, cond_false] at hcheck
        cases h4 : isEarlyOverflow lNum lDen with
        | true =>
          exact False.elim (early_overflow_contra h_qpn hv.chosen_pf hv.lDen_le hv.l_bound h4)
        | false =>
          rw [h4, cond_false] at hcheck
          exact hcheck


end UALBF.QPN.SmoothnessStraddle
