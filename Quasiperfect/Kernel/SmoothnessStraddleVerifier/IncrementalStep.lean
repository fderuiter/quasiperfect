import Quasiperfect.Kernel.SmoothnessStraddleVerifier.IncrementalStepHelpers

namespace UALBF.QPN.SmoothnessStraddle

open NumberTheory.ReflectivePrimitives hiding cond_eq_ite memNat
open UALBF UALBF.QPN.AbundancyBound UALBF.QPN.BasicProperties UALBF.QPN.HagisCohen
  UALBF.QPN.LargestPrimeFactor UALBF.QPN.Obstruction UALBF.QPN.PrasadSunitha
  UALBF.QPN.ReflectiveCertSoundness UALBF.QPN.Valuation UALBF.QPN.ValuationOrder
  UALBF.QPN.ValuationOrderCert

/-! ### Part 3B: Incremental DFS Branching Soundness -/

lemma inc_dfs_branch_step
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    {N pTarget p2Min p : ℕ} {split17 split7 : Bool}
    {ps : List ℕ} {sufNum sufDen remLen : ℕ} {chosen : List ℕ}
    {has3 has5 has7 has11 has19 hasP2 v3Fixed4 v7Fixed2 v7Fixed4 v17Fixed2 : Bool}
    {count eNum eDen uNum uDen lNum lDen mask bit : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hv : ValidIncDFSState N pTarget p2Min split17 split7 (p :: ps) sufNum sufDen remLen chosen
            has3 has5 has7 has11 has19 hasP2 v3Fixed4 v7Fixed2 v7Fixed4 v17Fixed2
            count eNum eDen uNum uDen lNum lDen)
    (P : List ℕ → ℕ → ℕ → ℕ → List ℕ →
         Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Bool →
         ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool)
    (hstep :
      let pm1 := Nat.sub p 1
      let nextSufNum := Nat.div sufNum p
      let nextSufDen := Nat.div sufDen pm1
      let nextRemLen := Nat.sub remLen 1
      let nextBit := Nat.mul bit 2
      let nextMask := Nat.add mask bit
      let nextCount := Nat.add count 1
      let nextENum := Nat.mul eNum p
      let nextEDen := Nat.mul eDen pm1
      let nextHasP2 := hasP2 || Nat.ble p2Min p
      (cond (Nat.beq p 3)
        (let lN3 := fixedMaxPrimeInitLNum true pTarget
         let lD3 := fixedMaxPrimeInitLDen true pTarget
         P ps nextSufNum nextSufDen nextRemLen (3 :: chosen)
           true has5 has7 has11 has19 nextHasP2 true false false false
           nextCount nextENum nextEDen
           (Nat.mul uNum SIGMA_3_4) (Nat.mul uDen POW_3_4)
           (Nat.mul lN3 SIGMA_3_4) (Nat.mul lD3 POW_3_4) nextMask nextBit &&
         P ps nextSufNum nextSufDen nextRemLen (3 :: chosen)
           true has5 has7 has11 has19 nextHasP2 false false false false
           nextCount nextENum nextEDen
           (Nat.mul uNum 3) (Nat.mul uDen 2)
           (Nat.mul lN3 SIGMA_3_12) (Nat.mul lD3 POW_3_12) nextMask nextBit &&
         P ps nextSufNum nextSufDen nextRemLen chosen
           false has5 has7 has11 has19 hasP2 false false false false
           count eNum eDen uNum uDen lNum lDen mask nextBit)
        (cond (Nat.beq p 7 && split7)
          (cond (!has3)
             (P ps nextSufNum nextSufDen nextRemLen (7 :: chosen)
                false has5 true has11 has19 nextHasP2 v3Fixed4 true false false
                nextCount nextENum nextEDen
                (Nat.mul uNum SIGMA_7_2) (Nat.mul uDen POW_7_2)
                (Nat.mul lNum SIGMA_7_2) (Nat.mul lDen POW_7_2) nextMask nextBit)
             true &&
           P ps nextSufNum nextSufDen nextRemLen (7 :: chosen)
             has3 has5 true has11 has19 nextHasP2 v3Fixed4 false true false
             nextCount nextENum nextEDen
             (Nat.mul uNum SIGMA_7_4) (Nat.mul uDen POW_7_4)
             (Nat.mul lNum SIGMA_7_4) (Nat.mul lDen POW_7_4) nextMask nextBit &&
           P ps nextSufNum nextSufDen nextRemLen (7 :: chosen)
             has3 has5 true has11 has19 nextHasP2 v3Fixed4 false false false
             nextCount nextENum nextEDen
             (Nat.mul uNum 7) (Nat.mul uDen 6)
             (Nat.mul lNum SIGMA_7_8) (Nat.mul lDen POW_7_8) nextMask nextBit &&
           P ps nextSufNum nextSufDen nextRemLen chosen
             has3 has5 false has11 has19 hasP2 v3Fixed4 false false false
             count eNum eDen uNum uDen lNum lDen mask nextBit)
          (cond (Nat.beq p 7 && !has3)
            (P ps nextSufNum nextSufDen nextRemLen (7 :: chosen)
               false has5 true has11 has19 nextHasP2 v3Fixed4 true false false
               nextCount nextENum nextEDen
               (Nat.mul uNum SIGMA_7_2) (Nat.mul uDen POW_7_2)
               (Nat.mul lNum SIGMA_7_2) (Nat.mul lDen POW_7_2) nextMask nextBit &&
             P ps nextSufNum nextSufDen nextRemLen (7 :: chosen)
               false has5 true has11 has19 nextHasP2 v3Fixed4 false false false
               nextCount nextENum nextEDen
               (Nat.mul uNum 7) (Nat.mul uDen 6)
               (Nat.mul lNum SIGMA_7_4) (Nat.mul lDen POW_7_4) nextMask nextBit &&
             P ps nextSufNum nextSufDen nextRemLen chosen
               false has5 false has11 has19 hasP2 v3Fixed4 false false false
               count eNum eDen uNum uDen lNum lDen mask nextBit)
            (cond (Nat.beq p 17 && split17)
              (P ps nextSufNum nextSufDen nextRemLen (17 :: chosen)
                 has3 has5 has7 has11 has19 nextHasP2 v3Fixed4 v7Fixed2 v7Fixed4 true
                 nextCount nextENum nextEDen
                 (Nat.mul uNum SIGMA_17_2) (Nat.mul uDen POW_17_2)
                 (Nat.mul lNum SIGMA_17_2) (Nat.mul lDen POW_17_2) nextMask nextBit &&
               P ps nextSufNum nextSufDen nextRemLen (17 :: chosen)
                 has3 has5 has7 has11 has19 nextHasP2 v3Fixed4 v7Fixed2 v7Fixed4 false
                 nextCount nextENum nextEDen
                 (Nat.mul uNum 17) (Nat.mul uDen 16)
                 (Nat.mul lNum SIGMA_17_8) (Nat.mul lDen POW_17_8) nextMask nextBit &&
               P ps nextSufNum nextSufDen nextRemLen chosen
                 has3 has5 has7 has11 has19 hasP2 v3Fixed4 v7Fixed2 v7Fixed4 false
                 count eNum eDen uNum uDen lNum lDen mask nextBit)
              (let forbidden := (Nat.beq p 11 && v3Fixed4) || (Nat.beq p 19 && v7Fixed2)
               let incOk :=
                 cond forbidden true
                   (let e0 := minExpFor has3 p
                    let powP := Nat.pow p e0
                    let sigP := Nat.div (Nat.sub (Nat.mul powP p) 1) pm1
                    P ps nextSufNum nextSufDen nextRemLen (p :: chosen)
                      has3 (has5 || Nat.beq p 5) (has7 || Nat.beq p 7)
                      (has11 || Nat.beq p 11) (has19 || Nat.beq p 19) nextHasP2
                      v3Fixed4 v7Fixed2 v7Fixed4 v17Fixed2 nextCount nextENum nextEDen
                      (Nat.mul uNum p) (Nat.mul uDen pm1)
                      (Nat.mul lNum sigP) (Nat.mul lDen powP) nextMask nextBit)
               incOk &&
               P ps nextSufNum nextSufDen nextRemLen chosen
                 has3 has5 has7 has11 has19 hasP2 v3Fixed4 v7Fixed2 v7Fixed4 v17Fixed2
                 count eNum eDen uNum uDen lNum lDen mask nextBit))))) = true)
    (hrec : ∀ {sn sd rl ch h3 h5 h7 h11 h19 hp2 v3f v7f v7f4 v17f cnt en ed un ud ln ld m b},
      ValidIncDFSState N pTarget p2Min split17 split7 ps sn sd rl ch
        h3 h5 h7 h11 h19 hp2 v3f v7f v7f4 v17f cnt en ed un ud ln ld →
      P ps sn sd rl ch h3 h5 h7 h11 h19 hp2 v3f v7f v7f4 v17f cnt en ed un ud ln ld m b = true → False) :
    False := by
  dsimp only at hstep
  have hp_not_c : p ∉ chosen := hv.disj p List.mem_cons_self
  have hp_pr : p.Prime := hv.rest_pr p List.mem_cons_self
  cases hp3 : Nat.beq p 3 with
  | true =>
    have hp_eq : p = 3 := Nat.beq_eq.mp hp3
    subst hp_eq
    rw [hp3, cond_true] at hstep
    simp only [Bool.and_eq_true] at hstep
    have hhas3_f : has3 = false := by
      cases h3b : has3 with
      | false => rfl
      | true => exact absurd (hv.has3_iff.mp h3b) hp_not_c
    have hv3f_f : v3Fixed4 = false := by
      cases h : v3Fixed4 with
      | false => rfl
      | true => exact absurd (hv.v3f_has3 h) hp_not_c
    have h7_not_c : 7 ∉ chosen := fun h7 => by
      have hlt := hv.chosen_below_lt_rest 7 h7 (by have := hv.pTarget_gt19; omega) 3 List.mem_cons_self
      omega
    have hv7f_f : v7Fixed2 = false := by
      cases h : v7Fixed2 with
      | false => rfl
      | true => exact absurd (hv.v7f_has7 h).1 h7_not_c
    have hv7f4_f : v7Fixed4 = false := by
      cases h : v7Fixed4 with
      | false => rfl
      | true => exact absurd (hv.v7f4_has7 h).2 h7_not_c
    have h17_not_c : 17 ∉ chosen := fun h17 => by
      have hlt := hv.chosen_below_lt_rest 17 h17 (by have := hv.pTarget_gt19; omega)
        3 List.mem_cons_self
      omega
    have hv17f_f : v17Fixed2 = false := by
      cases h : v17Fixed2 with
      | false => rfl
      | true => exact absurd (hv.v17f_has17 h).2 h17_not_c
    by_cases h3_in : 3 ∈ N.primeFactors
    · have hch_eq : chosen = [pTarget] := by
        cases hch : chosen with
        | nil => exact absurd (hch ▸ hv.pTarget_mem) List.not_mem_nil
        | cons a tl =>
          have hmem_eq : ∀ c ∈ a :: tl, c = pTarget := fun c hc => by
            by_contra hne
            have hlt := hv.chosen_below_lt_rest c (hch ▸ hc) hne 3 List.mem_cons_self
            have hc_pf := hv.chosen_pf c (hch ▸ hc)
            have hge2 := (Nat.prime_of_mem_primeFactors hc_pf).two_le
            have hne2 : c ≠ 2 := fun h2 => by
              subst h2
              exact absurd (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hc_pf))
                (Nat.not_even_iff_odd.mpr (qpn_is_odd_square h_qpn).1)
            omega
          have ha : a = pTarget := hmem_eq a List.mem_cons_self
          cases tl with
          | nil => rw [ha]
          | cons b tl' =>
            have hb : b = pTarget := hmem_eq b (List.mem_cons_of_mem _ List.mem_cons_self)
            have hnd := (List.nodup_cons.mp (hch ▸ hv.chosen_nd)).1
            rw [ha, ← hb] at hnd
            exact absurd List.mem_cons_self hnd
      have hpT_pf : pTarget ∈ N.primeFactors := hv.chosen_pf pTarget hv.pTarget_mem
      have hpT_pr : pTarget.Prime := Nat.prime_of_mem_primeFactors hpT_pf
      obtain ⟨he0T_le, _⟩ := minExpFor_sound h_floor (has3 := true) h_qpn hpT_pf
        (fun _ => Nat.dvd_of_mem_primeFactors h3_in)
      have hv_l3 : ValidIncDFSState N pTarget p2Min split17 split7 (3 :: ps) sufNum sufDen remLen
          chosen has3 has5 has7 has11 has19 hasP2 v3Fixed4 v7Fixed2 v7Fixed4 v17Fixed2
          count eNum eDen uNum uDen
          (fixedMaxPrimeInitLNum true pTarget) (fixedMaxPrimeInitLDen true pTarget) :=
        { hv with
          lDen_le := by
            rw [hch_eq]; simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
              prodPow, Finset.prod_singleton, fixedMaxPrimeInitLDen, nat_pow_eq]
            exact Nat.pow_le_pow_right hpT_pr.pos he0T_le
          l_bound := by
            rw [hch_eq]; simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
              prodPow, prodSigma, Finset.prod_singleton, fixedMaxPrimeInitLNum,
              fixedMaxPrimeInitLDen]
            rw [sigmaPPFast_mul_eq_sigma hpT_pr]; simp only [nat_pow_eq]
            exact sigma_pp_mono hpT_pr he0T_le }
      have hge4 := val_3_ge_4 h_qpn h3_in
      have hmod12 := val_3_mod_12 h_qpn h3_in
      have h7_not_3c : 7 ∉ (3 :: chosen) := fun h => h7_not_c ((List.mem_cons.mp h).resolve_left (by omega))
      have h17_not_3c : 17 ∉ (3 :: chosen) := fun h =>
        h17_not_c ((List.mem_cons.mp h).resolve_left (by omega))
      by_cases hv3_eq4 : N.factorization 3 = 4
      · have hsig4 : sigma (3 ^ N.factorization 3) = SIGMA_3_4 := by
          rw [hv3_eq4, sigma_pp_eq_geom Nat.prime_three]; decide
        have hpow4 : 3 ^ N.factorization 3 = POW_3_4 := by rw [hv3_eq4]; decide
        have hv' := validIncDFSState_include_gen (uP := SIGMA_3_4) (uQ := POW_3_4)
          (lP := SIGMA_3_4) (lQ := POW_3_4)
          (has3' := true) (has5' := has5) (has7' := has7) (has11' := has11) (has19' := has19)
          (v3Fixed4' := true) (v7Fixed2' := false) (v7Fixed4' := false) (v17Fixed2' := false)
          hv_l3 h3_in (by simp)
          (mem_cons_iff_of_ne hv.has5_iff (by decide)) (mem_cons_iff_of_ne hv.has7_iff (by decide))
          (mem_cons_iff_of_ne hv.has11_iff (by decide)) (mem_cons_iff_of_ne hv.has19_iff (by decide))
          (fun _ => ⟨fun _ => hv3_eq4, fun h => by cases h⟩) (fun _ h => by cases h)
          (fun _ h7m => absurd h7m h7_not_3c) (fun _ h17m => absurd h17m h17_not_3c)
          (fun _ => List.mem_cons_self) (fun h => by cases h) (fun h => by cases h)
          (fun h => by cases h) (by decide)
          (by rw [hsig4, hpow4]; exact le_refl _) (by rw [hpow4])
          (by rw [hsig4, hpow4]; exact le_refl _)
        exact hrec hv' hstep.1.1
      · have hv3_ge12 : 12 ≤ N.factorization 3 := by omega
        have hsig12 : SIGMA_3_12 = sigma (3 ^ 12) := by
          rw [sigma_pp_eq_geom Nat.prime_three]; decide
        have hpow12 : POW_3_12 = 3 ^ 12 := by decide
        have hv' := validIncDFSState_include_gen (uP := 3) (uQ := 2)
          (lP := SIGMA_3_12) (lQ := POW_3_12)
          (has3' := true) (has5' := has5) (has7' := has7) (has11' := has11) (has19' := has19)
          (v3Fixed4' := false) (v7Fixed2' := false) (v7Fixed4' := false) (v17Fixed2' := false)
          hv_l3 h3_in (by simp)
          (mem_cons_iff_of_ne hv.has5_iff (by decide)) (mem_cons_iff_of_ne hv.has7_iff (by decide))
          (mem_cons_iff_of_ne hv.has11_iff (by decide)) (mem_cons_iff_of_ne hv.has19_iff (by decide))
          (fun _ => ⟨(fun h => by cases h), fun _ => hv3_ge12⟩)
          (fun _ h => by cases h) (fun _ h7m => absurd h7m h7_not_3c)
          (fun _ h17m => absurd h17m h17_not_3c)
          (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
          (by decide) (le_of_lt (sigma_pp_lt_euler Nat.prime_three))
          (by rw [hpow12]; exact Nat.pow_le_pow_right (by decide) hv3_ge12)
          (by rw [hsig12, hpow12]; exact sigma_pp_mono Nat.prime_three hv3_ge12)
        exact hrec hv' hstep.1.2
    · have hv' := validIncDFSState_exclude hv h3_in
      rw [hhas3_f, hv3f_f, hv7f_f, hv7f4_f, hv17f_f] at hv'
      exact hrec hv' hstep.2
  | false =>
    rw [hp3, cond_false] at hstep
    have hp_ne3 : p ≠ 3 := fun h => by rw [h] at hp3; cases hp3
    cases hp7s : (Nat.beq p 7 && split7) with
    | true =>
      rw [hp7s, cond_true] at hstep
      simp only [Bool.and_eq_true, Nat.beq_eq] at hp7s
      rcases hp7s with ⟨rfl, rfl⟩
      exact inc_dfs_branch_step_p7_split7 h_floor h_qpn hv P hstep hrec
    | false =>
      rw [hp7s, cond_false] at hstep
      cases hp7 : (Nat.beq p 7 && !has3) with
      | true =>
        rw [hp7, cond_true] at hstep
        simp only [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at hp7 hstep
        rcases hp7 with ⟨rfl, hhas3_f⟩
        have hs7_f : split7 = false := by
          cases hs7 : split7 with
          | false => rfl
          | true => simp [hs7] at hp7s
        have hhas7_f : has7 = false := by
          cases h7b : has7 with
          | false => rfl
          | true => exact absurd (hv.has7_iff.mp h7b) hp_not_c
        have hv7f_f : v7Fixed2 = false := by
          cases h : v7Fixed2 with
          | false => rfl
          | true => exact absurd (hv.v7f_has7 h).1 hp_not_c
        have hv7f4_f : v7Fixed4 = false := by
          cases h : v7Fixed4 with
          | false => rfl
          | true => exact absurd (hv.v7f4_has7 h).2 hp_not_c
        have h17_not_c : 17 ∉ chosen := fun h17 => by
          have hlt := hv.chosen_below_lt_rest 17 h17 (by have := hv.pTarget_gt19; omega)
            7 List.mem_cons_self
          omega
        have hv17f_f : v17Fixed2 = false := by
          cases h : v17Fixed2 with
          | false => rfl
          | true => exact absurd (hv.v17f_has17 h).2 h17_not_c
        have h17_not_7c : 17 ∉ (7 :: chosen) := fun h =>
          h17_not_c ((List.mem_cons.mp h).resolve_left (by omega))
        by_cases h7_in : 7 ∈ N.primeFactors
        · have hge2 := qpn_factorization_ge_two h_qpn h7_in
          obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn 7
          by_cases hv7_eq2 : N.factorization 7 = 2
          · have hsig2 : sigma (7 ^ N.factorization 7) = SIGMA_7_2 := by
              rw [hv7_eq2, sigma_pp_eq_geom (by decide)]; decide
            have hpow2 : 7 ^ N.factorization 7 = POW_7_2 := by rw [hv7_eq2]; decide
            have hv' := validIncDFSState_include_gen (uP := SIGMA_7_2) (uQ := POW_7_2)
              (lP := SIGMA_7_2) (lQ := POW_7_2)
              (has3' := false) (has5' := has5) (has7' := true) (has11' := has11) (has19' := has19)
              (v3Fixed4' := v3Fixed4) (v7Fixed2' := true) (v7Fixed4' := false) (v17Fixed2' := false)
              hv h7_in
              (by rw [List.mem_cons]; simp [← hv.has3_iff, hhas3_f])
              (mem_cons_iff_of_ne hv.has5_iff (by decide)) (by simp)
              (mem_cons_iff_of_ne hv.has11_iff (by decide)) (mem_cons_iff_of_ne hv.has19_iff (by decide))
              (fun h3m => hv.v3_spec ((List.mem_cons.mp h3m).resolve_left (by omega)))
              (fun _ _ => ⟨fun _ => hv7_eq2, fun h => by cases h⟩)
              (fun hs7 => by rw [hs7_f] at hs7; cases hs7)
              (fun _ h17m => absurd h17m h17_not_7c)
              (fun h => List.mem_cons_of_mem 7 (hv.v3f_has3 h))
              (fun _ => ⟨List.mem_cons_self, rfl⟩) (fun h => by cases h) (fun h => by cases h)
              (by decide)
              (by rw [hsig2, hpow2]; exact le_refl _) (by rw [hpow2])
              (by rw [hsig2, hpow2]; exact le_refl _)
            exact hrec hv' hstep.1.1
          · have hv7_ge4 : 4 ≤ N.factorization 7 := by omega
            have hsig4 : SIGMA_7_4 = sigma (7 ^ 4) := by
              rw [sigma_pp_eq_geom (by decide)]; decide
            have hpow4 : POW_7_4 = 7 ^ 4 := by decide
            have hv' := validIncDFSState_include_gen (uP := 7) (uQ := 6)
              (lP := SIGMA_7_4) (lQ := POW_7_4)
              (has3' := false) (has5' := has5) (has7' := true) (has11' := has11) (has19' := has19)
              (v3Fixed4' := v3Fixed4) (v7Fixed2' := false) (v7Fixed4' := false) (v17Fixed2' := false)
              hv h7_in
              (by rw [List.mem_cons]; simp [← hv.has3_iff, hhas3_f])
              (mem_cons_iff_of_ne hv.has5_iff (by decide)) (by simp)
              (mem_cons_iff_of_ne hv.has11_iff (by decide)) (mem_cons_iff_of_ne hv.has19_iff (by decide))
              (fun h3m => hv.v3_spec ((List.mem_cons.mp h3m).resolve_left (by omega)))
              (fun _ _ => ⟨(fun h => by cases h), fun _ => hv7_ge4⟩)
              (fun hs7 => by rw [hs7_f] at hs7; cases hs7)
              (fun _ h17m => absurd h17m h17_not_7c)
              (fun h => List.mem_cons_of_mem 7 (hv.v3f_has3 h))
              (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
              (by decide) (le_of_lt (sigma_pp_lt_euler (by decide)))
              (by rw [hpow4]; exact Nat.pow_le_pow_right (by decide) hv7_ge4)
              (by rw [hsig4, hpow4]; exact sigma_pp_mono (by decide) hv7_ge4)
            exact hrec hv' hstep.1.2
        · have hv' := validIncDFSState_exclude hv h7_in
          rw [hhas3_f, hhas7_f, hv7f_f, hv7f4_f, hv17f_f] at hv'
          exact hrec hv' hstep.2
      | false =>
        rw [hp7, cond_false] at hstep
        cases hp17 : (Nat.beq p 17 && split17) with
        | true =>
          rw [hp17, cond_true] at hstep
          simp only [Bool.and_eq_true, Nat.beq_eq] at hp17 hstep
          rcases hp17 with ⟨rfl, hs17⟩
          have hv17f_f : v17Fixed2 = false := by
            cases h : v17Fixed2 with
            | false => rfl
            | true => exact absurd (hv.v17f_has17 h).2 hp_not_c
          by_cases h17_in : 17 ∈ N.primeFactors
          · by_cases hv17_eq2 : N.factorization 17 = 2
            · have hsig2 : sigma (17 ^ N.factorization 17) = SIGMA_17_2 := by
                rw [hv17_eq2, sigma_pp_eq_geom (by decide)]; decide
              have hpow2 : 17 ^ N.factorization 17 = POW_17_2 := by rw [hv17_eq2]; decide
              have hv' := validIncDFSState_include_gen (uP := SIGMA_17_2) (uQ := POW_17_2)
                (lP := SIGMA_17_2) (lQ := POW_17_2)
                (has3' := has3) (has5' := has5) (has7' := has7) (has11' := has11) (has19' := has19)
                (v3Fixed4' := v3Fixed4) (v7Fixed2' := v7Fixed2) (v7Fixed4' := v7Fixed4)
                (v17Fixed2' := true)
                hv h17_in
                (mem_cons_iff_of_ne hv.has3_iff (by decide))
                (mem_cons_iff_of_ne hv.has5_iff (by decide))
                (mem_cons_iff_of_ne hv.has7_iff (by decide))
                (mem_cons_iff_of_ne hv.has11_iff (by decide))
                (mem_cons_iff_of_ne hv.has19_iff (by decide))
                (fun h3m => hv.v3_spec ((List.mem_cons.mp h3m).resolve_left (by omega)))
                (fun h7m hno3 => hv.v7_spec ((List.mem_cons.mp h7m).resolve_left (by omega)) hno3)
                (fun hs7 h7m => hv.v7_spec_s7 hs7 ((List.mem_cons.mp h7m).resolve_left (by omega)))
                (fun _ _ => ⟨fun _ => hv17_eq2, fun h => by cases h⟩)
                (fun h => List.mem_cons_of_mem 17 (hv.v3f_has3 h))
                (fun h => ⟨List.mem_cons_of_mem 17 (hv.v7f_has7 h).1, (hv.v7f_has7 h).2⟩)
                (fun h => ⟨(hv.v7f4_has7 h).1, List.mem_cons_of_mem 17 (hv.v7f4_has7 h).2⟩)
                (fun _ => ⟨hs17, List.mem_cons_self⟩)
                (by decide)
                (by rw [hsig2, hpow2]; exact le_refl _) (by rw [hpow2])
                (by rw [hsig2, hpow2]; exact le_refl _)
              exact hrec hv' hstep.1.1
            · have hv17_ge8 : 8 ≤ N.factorization 17 := val_17_ge_8_of_gt_2 h_qpn h17_in hv17_eq2
              have hsig8 : SIGMA_17_8 = sigma (17 ^ 8) := by
                rw [sigma_pp_eq_geom (by decide)]; decide
              have hpow8 : POW_17_8 = 17 ^ 8 := by decide
              have hv' := validIncDFSState_include_gen (uP := 17) (uQ := 16)
                (lP := SIGMA_17_8) (lQ := POW_17_8)
                (has3' := has3) (has5' := has5) (has7' := has7) (has11' := has11) (has19' := has19)
                (v3Fixed4' := v3Fixed4) (v7Fixed2' := v7Fixed2) (v7Fixed4' := v7Fixed4)
                (v17Fixed2' := false)
                hv h17_in
                (mem_cons_iff_of_ne hv.has3_iff (by decide))
                (mem_cons_iff_of_ne hv.has5_iff (by decide))
                (mem_cons_iff_of_ne hv.has7_iff (by decide))
                (mem_cons_iff_of_ne hv.has11_iff (by decide))
                (mem_cons_iff_of_ne hv.has19_iff (by decide))
                (fun h3m => hv.v3_spec ((List.mem_cons.mp h3m).resolve_left (by omega)))
                (fun h7m hno3 => hv.v7_spec ((List.mem_cons.mp h7m).resolve_left (by omega)) hno3)
                (fun hs7 h7m => hv.v7_spec_s7 hs7 ((List.mem_cons.mp h7m).resolve_left (by omega)))
                (fun _ _ => ⟨(fun h => by cases h), fun _ => hv17_ge8⟩)
                (fun h => List.mem_cons_of_mem 17 (hv.v3f_has3 h))
                (fun h => ⟨List.mem_cons_of_mem 17 (hv.v7f_has7 h).1, (hv.v7f_has7 h).2⟩)
                (fun h => ⟨(hv.v7f4_has7 h).1, List.mem_cons_of_mem 17 (hv.v7f4_has7 h).2⟩)
                (fun h => by cases h)
                (by decide) (le_of_lt (sigma_pp_lt_euler (by decide)))
                (by rw [hpow8]; exact Nat.pow_le_pow_right (by decide) hv17_ge8)
                (by rw [hsig8, hpow8]; exact sigma_pp_mono (by decide) hv17_ge8)
              exact hrec hv' hstep.1.2
          · have hv' := validIncDFSState_exclude hv h17_in
            rw [hv17f_f] at hv'
            exact hrec hv' hstep.2
        | false =>
          rw [hp17, cond_false] at hstep
          simp only [Bool.and_eq_true] at hstep
          by_cases hp_in : p ∈ N.primeFactors
          · cases hforb : ((Nat.beq p 11 && v3Fixed4) || (Nat.beq p 19 && v7Fixed2)) with
            | true =>
              simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at hforb
              rcases hforb with ⟨rfl, hv3f⟩ | ⟨rfl, hv7f⟩
              · have h3_in : 3 ∈ chosen := hv.v3f_has3 hv3f
                have h3_dvd : 3 ∣ N := Nat.dvd_of_mem_primeFactors (hv.chosen_pf 3 h3_in)
                have h11_dvd : 11 ∣ N := Nat.dvd_of_mem_primeFactors hp_in
                have h33_dvd : 33 ∣ N :=
                  (by decide : Nat.Coprime 3 11).mul_dvd_of_dvd_of_dvd h3_dvd h11_dvd
                have hge6 := val_3_ge_6_of_div_33 h_qpn h33_dvd
                have heq4 := (hv.v3_spec h3_in).1 hv3f
                omega
              · obtain ⟨h7_in, hno3⟩ := hv.v7f_has7 hv7f
                have h7_dvd : 7 ∣ N := Nat.dvd_of_mem_primeFactors (hv.chosen_pf 7 h7_in)
                have h19_dvd : 19 ∣ N := Nat.dvd_of_mem_primeFactors hp_in
                have hge4 := val_7_ge_4_of_div_19 h_qpn h7_dvd h19_dvd
                have heq2 := (hv.v7_spec h7_in hno3).1 hv7f
                omega
            | false =>
              rw [hforb, cond_false] at hstep
              have h3_dvd : has3 = true → 3 ∣ N := fun h =>
                Nat.dvd_of_mem_primeFactors (hv.chosen_pf 3 (hv.has3_iff.mp h))
              obtain ⟨he0_le, _⟩ := minExpFor_sound h_floor h_qpn hp_in h3_dvd
              have hp_ne7_when_s7 : split7 = true → p ≠ 7 := fun hs7 heq => by
                subst heq; simp [hs7] at hp7s
              have hp_ne7_when_no3 : has3 = false → p ≠ 7 := fun hno3 heq => by
                subst heq; simp [hno3] at hp7
              have hp_ne17_when_s17 : split17 = true → p ≠ 17 := fun hs17 heq => by
                subst heq; simp [hs17] at hp17
              have hpm1_pos : 0 < Nat.sub p 1 := by simp only [nat_sub_eq]; have := hp_pr.two_le; omega
              have hsig_eq : Nat.div (Nat.sub (Nat.mul (Nat.pow p (minExpFor has3 p)) p) 1) (Nat.sub p 1) =
                  sigma (p ^ minExpFor has3 p) := sigmaPPFast_mul_eq_sigma hp_pr
              have hv' := validIncDFSState_include_gen
                (uP := p) (uQ := Nat.sub p 1)
                (lP := Nat.div (Nat.sub (Nat.mul (Nat.pow p (minExpFor has3 p)) p) 1) (Nat.sub p 1))
                (lQ := Nat.pow p (minExpFor has3 p))
                (has3' := has3) (has5' := has5 || Nat.beq p 5)
                (has7' := has7 || Nat.beq p 7) (has11' := has11 || Nat.beq p 11)
                (has19' := has19 || Nat.beq p 19)
                (v3Fixed4' := v3Fixed4) (v7Fixed2' := v7Fixed2)
                (v7Fixed4' := v7Fixed4) (v17Fixed2' := v17Fixed2)
                hv hp_in
                (mem_cons_iff_of_ne hv.has3_iff hp_ne3)
                (or_beq_iff_mem_cons hv.has5_iff) (or_beq_iff_mem_cons hv.has7_iff)
                (or_beq_iff_mem_cons hv.has11_iff) (or_beq_iff_mem_cons hv.has19_iff)
                (fun h3m => hv.v3_spec ((List.mem_cons.mp h3m).resolve_left (fun he => hp_ne3 he.symm)))
                (fun h7m hno3 => hv.v7_spec ((List.mem_cons.mp h7m).resolve_left
                  (fun he => hp_ne7_when_no3 hno3 he.symm)) hno3)
                (fun hs7 h7m => hv.v7_spec_s7 hs7 ((List.mem_cons.mp h7m).resolve_left
                  (fun he => hp_ne7_when_s7 hs7 he.symm)))
                (fun hs17 h17m => hv.v17_spec hs17 ((List.mem_cons.mp h17m).resolve_left
                  (fun he => hp_ne17_when_s17 hs17 he.symm)))
                (fun h => List.mem_cons_of_mem p (hv.v3f_has3 h))
                (fun h => ⟨List.mem_cons_of_mem p (hv.v7f_has7 h).1, (hv.v7f_has7 h).2⟩)
                (fun h => ⟨(hv.v7f4_has7 h).1, List.mem_cons_of_mem p (hv.v7f4_has7 h).2⟩)
                (fun h => ⟨(hv.v17f_has17 h).1, List.mem_cons_of_mem p (hv.v17f_has17 h).2⟩)
                hpm1_pos
                (by simp only [nat_sub_eq]; exact le_of_lt (sigma_pp_lt_euler hp_pr))
                (by simp only [nat_pow_eq]; exact Nat.pow_le_pow_right hp_pr.pos he0_le)
                (by rw [hsig_eq]; simp only [nat_pow_eq]; exact sigma_pp_mono hp_pr he0_le)
              exact hrec hv' hstep.1
          · exact hrec (validIncDFSState_exclude hv hp_in) hstep.2

end UALBF.QPN.SmoothnessStraddle
