import Quasiperfect.Kernel.SecondLargestVerifier.DFSState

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
open UALBF.QPN.ValuationOrder

lemma mp_dfs_branch_step
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    {N p : ℕ} {stripped : Finset ℕ}
    {ps : List ℕ} {sufNum sufDen remLen : ℕ} {chosen : List ℕ}
    {has3 has5 has7 has11 has19 v3Fixed4 v7Fixed2 : Bool}
    {count eNum eDen uNum uDen lNum lDen mask bit : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hv : ValidMPState N stripped (p :: ps) sufNum sufDen remLen chosen
            has3 has5 has7 has11 has19 v3Fixed4 v7Fixed2
            count eNum eDen uNum uDen lNum lDen)
    (F : List ℕ → ℕ → ℕ → ℕ → List ℕ → Bool → Bool → Bool → Bool → Bool → Bool → Bool →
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
      (cond (Nat.beq p 3)
        (F ps nextSufNum nextSufDen nextRemLen (3 :: chosen) true has5 has7 has11 has19 true false
           nextCount nextENum nextEDen
           (Nat.mul uNum SIGMA_3_4) (Nat.mul uDen POW_3_4)
           (Nat.mul lNum SIGMA_3_4) (Nat.mul lDen POW_3_4) nextMask nextBit &&
         F ps nextSufNum nextSufDen nextRemLen (3 :: chosen) true has5 has7 has11 has19 false false
           nextCount nextENum nextEDen
           (Nat.mul uNum 3) (Nat.mul uDen 2)
           (Nat.mul lNum SIGMA_3_12) (Nat.mul lDen POW_3_12) nextMask nextBit &&
         F ps nextSufNum nextSufDen nextRemLen chosen false has5 has7 has11 has19 false false
           count eNum eDen uNum uDen lNum lDen mask nextBit)
        (cond (Nat.beq p 7 && !has3)
          (F ps nextSufNum nextSufDen nextRemLen (7 :: chosen) false has5 true has11 has19 v3Fixed4 true
             nextCount nextENum nextEDen
             (Nat.mul uNum SIGMA_7_2) (Nat.mul uDen POW_7_2)
             (Nat.mul lNum SIGMA_7_2) (Nat.mul lDen POW_7_2) nextMask nextBit &&
           F ps nextSufNum nextSufDen nextRemLen (7 :: chosen) false has5 true has11 has19 v3Fixed4 false
             nextCount nextENum nextEDen
             (Nat.mul uNum 7) (Nat.mul uDen 6)
             (Nat.mul lNum SIGMA_7_4) (Nat.mul lDen POW_7_4) nextMask nextBit &&
           F ps nextSufNum nextSufDen nextRemLen chosen false has5 false has11 has19 v3Fixed4 false
             count eNum eDen uNum uDen lNum lDen mask nextBit)
          (let forbidden := (Nat.beq p 11 && v3Fixed4) || (Nat.beq p 19 && v7Fixed2)
           let incOk :=
             cond forbidden true
               (let e0 := minExpFor has3 p
                let powP := Nat.pow p e0
                let sigP := Nat.div (Nat.sub (Nat.mul powP p) 1) pm1
                F ps nextSufNum nextSufDen nextRemLen (p :: chosen) has3
                  (has5 || Nat.beq p 5) (has7 || Nat.beq p 7)
                  (has11 || Nat.beq p 11) (has19 || Nat.beq p 19)
                  v3Fixed4 v7Fixed2 nextCount nextENum nextEDen
                  (Nat.mul uNum p) (Nat.mul uDen pm1)
                  (Nat.mul lNum sigP) (Nat.mul lDen powP) nextMask nextBit)
           incOk &&
           F ps nextSufNum nextSufDen nextRemLen chosen has3 has5 has7 has11 has19 v3Fixed4 v7Fixed2
             count eNum eDen uNum uDen lNum lDen mask nextBit))) = true)
    (hrec : ∀ {sn sd rl ch h3 h5 h7 h11 h19 v3f v7f cnt en ed un ud ln ld m b},
      ValidMPState N stripped ps sn sd rl ch h3 h5 h7 h11 h19 v3f v7f cnt en ed un ud ln ld →
      F ps sn sd rl ch h3 h5 h7 h11 h19 v3f v7f cnt en ed un ud ln ld m b = true → False) :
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
    have hv7f_f : v7Fixed2 = false := by
      cases h : v7Fixed2 with
      | false => rfl
      | true =>
        have hlt := hv.chosen_lt_rest 7 (hv.v7f_has7 h).1 3 List.mem_cons_self
        omega
    by_cases h3_in : 3 ∈ N.primeFactors \ stripped
    · have h3_pf : 3 ∈ N.primeFactors := (Finset.mem_sdiff.mp h3_in).1
      have hge4 := val_3_ge_4 h_qpn h3_pf
      have hmod12 := val_3_mod_12 h_qpn h3_pf
      by_cases hv3_eq4 : N.factorization 3 = 4
      · have hsig4 : sigma (3 ^ N.factorization 3) = SIGMA_3_4 := by
          rw [hv3_eq4, sigma_pp_eq_geom Nat.prime_three]; decide
        have hpow4 : 3 ^ N.factorization 3 = POW_3_4 := by rw [hv3_eq4]; decide
        have hv' := validMPState_include_gen (uP := SIGMA_3_4) (uQ := POW_3_4)
          (lP := SIGMA_3_4) (lQ := POW_3_4)
          (has3' := true) (has5' := has5) (has7' := has7) (has11' := has11) (has19' := has19)
          (v3Fixed4' := true) (v7Fixed2' := false)
          hv h3_in (by simp)
          (by rw [List.mem_cons, hv.has5_iff]; exact ⟨Or.inr, fun h => h.elim (by omega) id⟩)
          (by rw [List.mem_cons, hv.has7_iff]; exact ⟨Or.inr, fun h => h.elim (by omega) id⟩)
          (by rw [List.mem_cons, hv.has11_iff]; exact ⟨Or.inr, fun h => h.elim (by omega) id⟩)
          (by rw [List.mem_cons, hv.has19_iff]; exact ⟨Or.inr, fun h => h.elim (by omega) id⟩)
          (fun _ => ⟨fun _ => hv3_eq4, fun h => by cases h⟩)
          (fun _ h => by cases h)
          (fun _ => List.mem_cons_self)
          (fun h => by cases h)
          (by decide)
          (by rw [hsig4, hpow4]; exact le_refl _)
          (by decide)
          (by rw [hsig4, hpow4]; exact le_refl _)
        exact hrec hv' hstep.1.1
      · have hv3_ge12 : 12 ≤ N.factorization 3 := by omega
        have hsig12 : SIGMA_3_12 = sigma (3 ^ 12) := by
          rw [sigma_pp_eq_geom Nat.prime_three]; decide
        have hpow12 : POW_3_12 = 3 ^ 12 := by decide
        have hv' := validMPState_include_gen (uP := 3) (uQ := 2)
          (lP := SIGMA_3_12) (lQ := POW_3_12)
          (has3' := true) (has5' := has5) (has7' := has7) (has11' := has11) (has19' := has19)
          (v3Fixed4' := false) (v7Fixed2' := false)
          hv h3_in (by simp)
          (by rw [List.mem_cons, hv.has5_iff]; exact ⟨Or.inr, fun h => h.elim (by omega) id⟩)
          (by rw [List.mem_cons, hv.has7_iff]; exact ⟨Or.inr, fun h => h.elim (by omega) id⟩)
          (by rw [List.mem_cons, hv.has11_iff]; exact ⟨Or.inr, fun h => h.elim (by omega) id⟩)
          (by rw [List.mem_cons, hv.has19_iff]; exact ⟨Or.inr, fun h => h.elim (by omega) id⟩)
          (fun _ => ⟨(fun h => by cases h), fun _ => hv3_ge12⟩)
          (fun _ h => by cases h)
          (fun h => by cases h)
          (fun h => by cases h)
          (by decide)
          (le_of_lt (sigma_pp_lt_euler Nat.prime_three))
          (by decide)
          (by rw [hsig12, hpow12]; exact sigma_pp_mono Nat.prime_three hv3_ge12)
        exact hrec hv' hstep.1.2
    · have hv' := validMPState_exclude hv h3_in
      rw [hhas3_f, hv3f_f, hv7f_f] at hv'
      exact hrec hv' hstep.2
  | false =>
    rw [hp3, cond_false] at hstep
    have hp_ne3 : p ≠ 3 := fun h => by rw [h] at hp3; cases hp3
    cases hp7 : (Nat.beq p 7 && !has3) with
    | true =>
      rw [hp7, cond_true] at hstep
      simp only [Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true'] at hp7 hstep
      rcases hp7 with ⟨rfl, hhas3_f⟩
      have hhas7_f : has7 = false := by
        cases h7b : has7 with
        | false => rfl
        | true => exact absurd (hv.has7_iff.mp h7b) hp_not_c
      have hv7f_f : v7Fixed2 = false := by
        cases h : v7Fixed2 with
        | false => rfl
        | true => exact absurd (hv.v7f_has7 h).1 hp_not_c
      by_cases h7_in : 7 ∈ N.primeFactors \ stripped
      · have h7_pf : 7 ∈ N.primeFactors := (Finset.mem_sdiff.mp h7_in).1
        have hge2 := qpn_factorization_ge_two h_qpn h7_pf
        obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn 7
        by_cases hv7_eq2 : N.factorization 7 = 2
        · have hsig2 : sigma (7 ^ N.factorization 7) = SIGMA_7_2 := by
            rw [hv7_eq2, sigma_pp_eq_geom (by decide)]; decide
          have hpow2 : 7 ^ N.factorization 7 = POW_7_2 := by rw [hv7_eq2]; decide
          have hv' := validMPState_include_gen (uP := SIGMA_7_2) (uQ := POW_7_2)
            (lP := SIGMA_7_2) (lQ := POW_7_2)
            (has3' := false) (has5' := has5) (has7' := true) (has11' := has11) (has19' := has19)
            (v3Fixed4' := v3Fixed4) (v7Fixed2' := true)
            hv h7_in
            (by rw [List.mem_cons]; simp [← hv.has3_iff, hhas3_f])
            (by rw [List.mem_cons, hv.has5_iff]; exact ⟨Or.inr, fun h => h.elim (by omega) id⟩)
            (by simp)
            (by rw [List.mem_cons, hv.has11_iff]; exact ⟨Or.inr, fun h => h.elim (by omega) id⟩)
            (by rw [List.mem_cons, hv.has19_iff]; exact ⟨Or.inr, fun h => h.elim (by omega) id⟩)
            (fun h3m => by
              rcases List.mem_cons.mp h3m with h | h
              · omega
              · exact hv.v3_spec h)
            (fun _ _ => ⟨fun _ => hv7_eq2, fun h => by cases h⟩)
            (fun h => List.mem_cons_of_mem 7 (hv.v3f_has3 h))
            (fun _ => ⟨List.mem_cons_self, rfl⟩)
            (by decide)
            (by rw [hsig2, hpow2]; exact le_refl _)
            (by decide)
            (by rw [hsig2, hpow2]; exact le_refl _)
          exact hrec hv' hstep.1.1
        · have hv7_ge4 : 4 ≤ N.factorization 7 := by omega
          have hsig4 : SIGMA_7_4 = sigma (7 ^ 4) := by
            rw [sigma_pp_eq_geom (by decide)]; decide
          have hpow4 : POW_7_4 = 7 ^ 4 := by decide
          have hv' := validMPState_include_gen (uP := 7) (uQ := 6)
            (lP := SIGMA_7_4) (lQ := POW_7_4)
            (has3' := false) (has5' := has5) (has7' := true) (has11' := has11) (has19' := has19)
            (v3Fixed4' := v3Fixed4) (v7Fixed2' := false)
            hv h7_in
            (by rw [List.mem_cons]; simp [← hv.has3_iff, hhas3_f])
            (by rw [List.mem_cons, hv.has5_iff]; exact ⟨Or.inr, fun h => h.elim (by omega) id⟩)
            (by simp)
            (by rw [List.mem_cons, hv.has11_iff]; exact ⟨Or.inr, fun h => h.elim (by omega) id⟩)
            (by rw [List.mem_cons, hv.has19_iff]; exact ⟨Or.inr, fun h => h.elim (by omega) id⟩)
            (fun h3m => by
              rcases List.mem_cons.mp h3m with h | h
              · omega
              · exact hv.v3_spec h)
            (fun _ _ => ⟨(fun h => by cases h), fun _ => hv7_ge4⟩)
            (fun h => List.mem_cons_of_mem 7 (hv.v3f_has3 h))
            (fun h => by cases h)
            (by decide)
            (le_of_lt (sigma_pp_lt_euler (by decide)))
            (by decide)
            (by rw [hsig4, hpow4]; exact sigma_pp_mono (by decide) hv7_ge4)
          exact hrec hv' hstep.1.2
      · have hv' := validMPState_exclude hv h7_in
        rw [hhas3_f, hhas7_f, hv7f_f] at hv'
        exact hrec hv' hstep.2
    | false =>
      rw [hp7, cond_false] at hstep
      simp only [Bool.and_eq_true] at hstep
      by_cases hp_in : p ∈ N.primeFactors \ stripped
      · have hp_pf : p ∈ N.primeFactors := (Finset.mem_sdiff.mp hp_in).1
        cases hforb : ((Nat.beq p 11 && v3Fixed4) || (Nat.beq p 19 && v7Fixed2)) with
        | true =>
          simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at hforb
          rcases hforb with ⟨rfl, hv3f⟩ | ⟨rfl, hv7f⟩
          · have h3_in : 3 ∈ chosen := hv.v3f_has3 hv3f
            have h3_dvd : 3 ∣ N :=
              Nat.dvd_of_mem_primeFactors (Finset.mem_sdiff.mp (hv.chosen_pf 3 h3_in)).1
            have h11_dvd : 11 ∣ N := Nat.dvd_of_mem_primeFactors hp_pf
            have h33_dvd : 33 ∣ N :=
              (by decide : Nat.Coprime 3 11).mul_dvd_of_dvd_of_dvd h3_dvd h11_dvd
            have hge6 := val_3_ge_6_of_div_33 h_qpn h33_dvd
            have heq4 := (hv.v3_spec h3_in).1 hv3f
            omega
          · obtain ⟨h7_in, hno3⟩ := hv.v7f_has7 hv7f
            have h7_dvd : 7 ∣ N :=
              Nat.dvd_of_mem_primeFactors (Finset.mem_sdiff.mp (hv.chosen_pf 7 h7_in)).1
            have h19_dvd : 19 ∣ N := Nat.dvd_of_mem_primeFactors hp_pf
            have hge4 := val_7_ge_4_of_div_19 h_qpn h7_dvd h19_dvd
            have heq2 := (hv.v7_spec h7_in hno3).1 hv7f
            omega
        | false =>
          rw [hforb, cond_false] at hstep
          have h3_dvd : has3 = true → 3 ∣ N := fun h =>
            Nat.dvd_of_mem_primeFactors (Finset.mem_sdiff.mp (hv.chosen_pf 3 (hv.has3_iff.mp h))).1
          obtain ⟨he0_le, _⟩ := minExpFor_sound h_floor h_qpn hp_pf h3_dvd
          have hp_ne7_when_no3 : has3 = false → p ≠ 7 := fun hno3 heq => by
            subst heq; simp [hno3] at hp7
          have hpm1_pos : 0 < Nat.sub p 1 := by
            simp only [nat_sub_eq]; have := hp_pr.two_le; omega
          have hsig_eq : Nat.div (Nat.sub (Nat.mul (Nat.pow p (minExpFor has3 p)) p) 1) (Nat.sub p 1) =
              sigma (p ^ minExpFor has3 p) := sigmaPPFast_mul_eq_sigma hp_pr
          have hv' := validMPState_include_gen
            (uP := p) (uQ := Nat.sub p 1)
            (lP := Nat.div (Nat.sub (Nat.mul (Nat.pow p (minExpFor has3 p)) p) 1) (Nat.sub p 1))
            (lQ := Nat.pow p (minExpFor has3 p))
            (has3' := has3) (has5' := has5 || Nat.beq p 5)
            (has7' := has7 || Nat.beq p 7)
            (has11' := has11 || Nat.beq p 11)
            (has19' := has19 || Nat.beq p 19)
            (v3Fixed4' := v3Fixed4) (v7Fixed2' := v7Fixed2)
            hv hp_in
            (by rw [List.mem_cons, hv.has3_iff]; exact ⟨Or.inr, fun h => h.elim (fun he => absurd he.symm hp_ne3) id⟩)
            (by
              rw [Bool.or_eq_true, Nat.beq_eq, List.mem_cons, hv.has5_iff]
              exact ⟨fun h => h.elim Or.inr (fun he => Or.inl he.symm),
                fun h => h.elim (fun he => Or.inr he.symm) Or.inl⟩)
            (by
              rw [Bool.or_eq_true, Nat.beq_eq, List.mem_cons, hv.has7_iff]
              exact ⟨fun h => h.elim Or.inr (fun he => Or.inl he.symm),
                fun h => h.elim (fun he => Or.inr he.symm) Or.inl⟩)
            (by
              rw [Bool.or_eq_true, Nat.beq_eq, List.mem_cons, hv.has11_iff]
              exact ⟨fun h => h.elim Or.inr (fun he => Or.inl he.symm),
                fun h => h.elim (fun he => Or.inr he.symm) Or.inl⟩)
            (by
              rw [Bool.or_eq_true, Nat.beq_eq, List.mem_cons, hv.has19_iff]
              exact ⟨fun h => h.elim Or.inr (fun he => Or.inl he.symm),
                fun h => h.elim (fun he => Or.inr he.symm) Or.inl⟩)
            (fun h3m => hv.v3_spec ((List.mem_cons.mp h3m).resolve_left (fun he => hp_ne3 he.symm)))
            (fun h7m hno3 => hv.v7_spec ((List.mem_cons.mp h7m).resolve_left
              (fun he => hp_ne7_when_no3 hno3 he.symm)) hno3)
            (fun h => List.mem_cons_of_mem p (hv.v3f_has3 h))
            (fun h => ⟨List.mem_cons_of_mem p (hv.v7f_has7 h).1, (hv.v7f_has7 h).2⟩)
            hpm1_pos
            (by simp only [nat_sub_eq]; exact le_of_lt (sigma_pp_lt_euler hp_pr))
            (by simp only [nat_pow_eq]; exact Nat.pow_pos hp_pr.pos)
            (by rw [hsig_eq]; simp only [nat_pow_eq]; exact sigma_pp_mono hp_pr he0_le)
          exact hrec hv' hstep.1
      · exact hrec (validMPState_exclude hv hp_in) hstep.2

lemma checkMultiPrimeDFS_sound
    (h_omega : OmegaBoundsHyp)
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    {N strippedCount p1Min starveNum starveDen fuel : ℕ} {useDiv3No5Omega8 : Bool}
    {stripped : Finset ℕ} {certs : BTree SecondLargestSubsetCert}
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
    (hleaf : ∀ {ch : List ℕ} {h3 : Bool} {entries : List Entry} {sc : SecondLargestSubsetCert}
        {key : ℕ},
      lookupBTree key certs = some sc →
      (h3 = true → 3 ∣ N) →
      (∀ q ∈ ch, q ∈ N.primeFactors \ stripped) →
      ValidEntries N entries →
      (entries.map (·.p)).toFinset = N.primeFactors \ stripped →
      checkMultiPrimeTree strippedCount p1Min starveNum starveDen h3 ch entries fuel sc.tree = true →
      False)
    (hv : ValidMPState N stripped rest sufNum sufDen remLen chosen
            has3 has5 has7 has11 has19 v3Fixed4 v7Fixed2
            count eNum eDen uNum uDen lNum lDen)
    (hcheck : checkMultiPrimeDFS strippedCount p1Min starveNum starveDen useDiv3No5Omega8 certs fuel
                rest sufNum sufDen remLen chosen has3 has5 has7 has11 has19 v3Fixed4 v7Fixed2
                count eNum eDen uNum uDen lNum lDen mask bit = true) :
    False := by
  induction rest generalizing sufNum sufDen remLen chosen
      has3 has5 has7 has11 has19 v3Fixed4 v7Fixed2
      count eNum eDen uNum uDen lNum lDen mask bit with
  | nil =>
    unfold checkMultiPrimeDFS at hcheck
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
              unfold checkMultiPrimeSubset at hcheck
              cases hbuild : buildInitEntries has3 v3Fixed4 v7Fixed2 chosen chosen sc.initExps with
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
    unfold checkMultiPrimeDFS at hcheck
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
              (checkMultiPrimeDFS strippedCount p1Min starveNum starveDen useDiv3No5Omega8 certs fuel)
              hcheck (fun hv' hrec => ih hv' hrec)

end UALBF.QPN.SecondLargest
