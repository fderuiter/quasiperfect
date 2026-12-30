import Quasiperfect.Kernel.SecondLargestVerifier.Trap.Interval

/-!
# Two-Prime Pair Interval Trap and `TwoPrimeTree` Soundness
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
open UALBF.QPN.ValuationOrder

/-! ### Part 3: Two-Prime Pair Interval Trap (`.p2Interval`) Soundness -/

/-- Exact finite `P2`-interval upper bound for two stripped odd primes `P2 < P1`:
    if `S_s * uD ≤ N_s * uN` on `N.primeFactors \ {P1, P2}` and
    `uN * (p2Hi + 1) * (p2Hi + 3) ≤ 2 * uD * p2Hi * (p2Hi + 2)` with `0 < p2Hi`, `0 < uD`,
    then `P2 ≤ p2Hi`. -/
theorem p2_interval_trap {N P1 P2 p2Hi uN uD : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hP1 : P1 ∈ N.primeFactors) (hP2 : P2 ∈ N.primeFactors) (hlt : P2 < P1)
    (hp2Hi_pos : 0 < p2Hi) (hu_pos : 0 < uD)
    (hu_bound : prodSigma N (N.primeFactors \ {P1, P2}) * uD ≤
      prodPow N (N.primeFactors \ {P1, P2}) * uN)
    (hceil : uN * ((p2Hi + 1) * (p2Hi + 3)) ≤ 2 * (uD * (p2Hi * (p2Hi + 2)))) :
    P2 ≤ p2Hi := by
  by_contra hgt
  have hP2_ge : p2Hi + 1 ≤ P2 := by omega
  have hP1_odd : P1 % 2 = 1 := qpn_prime_odd h_qpn hP1
  have hP2_odd : P2 % 2 = 1 := qpn_prime_odd h_qpn hP2
  have hP1_ge : p2Hi + 3 ≤ P1 := by omega
  have hne : P1 ≠ P2 := by omega
  have hsub : ({P1, P2} : Finset ℕ) ⊆ N.primeFactors := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> assumption
  have hN_ne : N ≠ 0 := h_qpn.1.ne'
  have hS_sub : N.primeFactors \ {P1, P2} ⊆ N.primeFactors := Finset.sdiff_subset
  have hsdiff_sdiff : N.primeFactors \ (N.primeFactors \ ({P1, P2} : Finset ℕ)) = {P1, P2} :=
    Finset.sdiff_sdiff_eq_self hsub
  set N_s := prodPow N (N.primeFactors \ {P1, P2})
  set S_s := prodSigma N (N.primeFactors \ {P1, P2})
  set a1 := N.factorization P1
  set a2 := N.factorization P2
  have hN_eq : N = N_s * (P1 ^ a1 * P2 ^ a2) := by
    have h := prodPow_split hN_ne hS_sub
    rw [hsdiff_sdiff] at h
    simpa [N_s, a1, a2, prodPow, Finset.prod_pair hne] using h
  have hS_eq : 2 * N + 1 = S_s * (sigma (P1 ^ a1) * sigma (P2 ^ a2)) := by
    have h := sigma_split hN_ne hS_sub
    rw [hsdiff_sdiff, h_qpn.2] at h
    simpa [S_s, a1, a2, prodSigma, Finset.prod_pair hne] using h
  have hP1_pr : P1.Prime := Nat.prime_of_mem_primeFactors hP1
  have hP2_pr : P2.Prime := Nat.prime_of_mem_primeFactors hP2
  have h1_lt : (p2Hi + 2) * sigma (P1 ^ a1) < (p2Hi + 3) * P1 ^ a1 := by
    have heuler := sigma_pp_lt_euler hP1_pr (e := a1)
    have hineq : (p2Hi + 2) * P1 ≤ (p2Hi + 3) * (P1 - 1) := by
      have h1 : (p2Hi + 3) * P1 = (p2Hi + 2) * P1 + P1 := by ring
      rw [Nat.mul_sub, mul_one]; omega
    have hstep : (p2Hi + 2) * P1 * sigma (P1 ^ a1) < (p2Hi + 3) * P1 * P1 ^ a1 := by
      calc (p2Hi + 2) * P1 * sigma (P1 ^ a1)
          ≤ (p2Hi + 3) * (P1 - 1) * sigma (P1 ^ a1) := Nat.mul_le_mul_right _ hineq
        _ = (p2Hi + 3) * (sigma (P1 ^ a1) * (P1 - 1)) := by ring
        _ < (p2Hi + 3) * (P1 ^ a1 * P1) := Nat.mul_lt_mul_of_pos_left heuler (by omega)
        _ = (p2Hi + 3) * P1 * P1 ^ a1 := by ring
    have hmul : ((p2Hi + 2) * sigma (P1 ^ a1)) * P1 < ((p2Hi + 3) * P1 ^ a1) * P1 := by linarith
    exact Nat.lt_of_mul_lt_mul_right hmul
  have h2_lt : p2Hi * sigma (P2 ^ a2) < (p2Hi + 1) * P2 ^ a2 := by
    have heuler := sigma_pp_lt_euler hP2_pr (e := a2)
    have hineq : p2Hi * P2 ≤ (p2Hi + 1) * (P2 - 1) := by
      have h1 : (p2Hi + 1) * P2 = p2Hi * P2 + P2 := by ring
      rw [Nat.mul_sub, mul_one]; omega
    have hstep : p2Hi * P2 * sigma (P2 ^ a2) < (p2Hi + 1) * P2 * P2 ^ a2 := by
      calc p2Hi * P2 * sigma (P2 ^ a2)
          ≤ (p2Hi + 1) * (P2 - 1) * sigma (P2 ^ a2) := Nat.mul_le_mul_right _ hineq
        _ = (p2Hi + 1) * (sigma (P2 ^ a2) * (P2 - 1)) := by ring
        _ < (p2Hi + 1) * (P2 ^ a2 * P2) := Nat.mul_lt_mul_of_pos_left heuler (by omega)
        _ = (p2Hi + 1) * P2 * P2 ^ a2 := by ring
    have hmul : (p2Hi * sigma (P2 ^ a2)) * P2 < ((p2Hi + 1) * P2 ^ a2) * P2 := by linarith
    exact Nat.lt_of_mul_lt_mul_right hmul
  have hprod_lt :
      p2Hi * (p2Hi + 2) * (sigma (P1 ^ a1) * sigma (P2 ^ a2)) <
      (p2Hi + 1) * (p2Hi + 3) * (P1 ^ a1 * P2 ^ a2) := by
    have hm := Nat.mul_lt_mul'' h2_lt h1_lt
    calc p2Hi * (p2Hi + 2) * (sigma (P1 ^ a1) * sigma (P2 ^ a2))
        = (p2Hi * sigma (P2 ^ a2)) * ((p2Hi + 2) * sigma (P1 ^ a1)) := by ring
      _ < ((p2Hi + 1) * P2 ^ a2) * ((p2Hi + 3) * P1 ^ a1) := hm
      _ = (p2Hi + 1) * (p2Hi + 3) * (P1 ^ a1 * P2 ^ a2) := by ring
  have hS_pos : 0 < S_s :=
    lt_of_lt_of_le (prodPow_pos _ hS_sub) (prodPow_le_prodSigma N _ hS_sub)
  have hcomb :
      uD * (p2Hi * (p2Hi + 2)) * (2 * N + 1) <
      2 * (uD * (p2Hi * (p2Hi + 2))) * N := by
    calc uD * (p2Hi * (p2Hi + 2)) * (2 * N + 1)
        = S_s * uD * (p2Hi * (p2Hi + 2) * (sigma (P1 ^ a1) * sigma (P2 ^ a2))) := by
          rw [hS_eq]; ring
      _ < S_s * uD * ((p2Hi + 1) * (p2Hi + 3) * (P1 ^ a1 * P2 ^ a2)) :=
          Nat.mul_lt_mul_of_pos_left hprod_lt (Nat.mul_pos hS_pos hu_pos)
      _ ≤ N_s * uN * ((p2Hi + 1) * (p2Hi + 3) * (P1 ^ a1 * P2 ^ a2)) :=
          Nat.mul_le_mul_right _ hu_bound
      _ = uN * ((p2Hi + 1) * (p2Hi + 3)) * (N_s * (P1 ^ a1 * P2 ^ a2)) := by ring
      _ = uN * ((p2Hi + 1) * (p2Hi + 3)) * N := by rw [← hN_eq]
      _ ≤ 2 * (uD * (p2Hi * (p2Hi + 2))) * N := Nat.mul_le_mul_right N hceil
  have hpos : 0 < uD * (p2Hi * (p2Hi + 2)) :=
    Nat.mul_pos hu_pos (Nat.mul_pos hp2Hi_pos (by omega))
  nlinarith

private lemma checkP2Candidate_sound
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    {N P1 P2 fuel : ℕ} {has3 : Bool} {chosen : List ℕ}
    {entries : List Entry} {c : PCandidateCert}
    (h_qpn : IsQuasiperfect N)
    (hP1 : P1 ∈ N.primeFactors) (hP2 : P2 ∈ N.primeFactors) (hlt : P2 < P1)
    (h3 : has3 = true → 3 ∣ N)
    (hchosen_pf : ∀ q ∈ chosen, q ∈ N.primeFactors \ {P1, P2})
    (hv : ValidEntries N entries)
    (hfull : (entries.map (·.p)).toFinset = N.primeFactors \ {P1, P2})
    (hc : checkP2Candidate has3 chosen entries fuel P2 c = true) :
    False := by
  have hP2_prime : P2.Prime := Nat.prime_of_mem_primeFactors hP2
  cases c with
  | composite d =>
    unfold checkP2Candidate at hc
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, nat_mod_eq] at hc
    have hdvd : d ∣ P2 := Nat.dvd_of_mod_eq_zero hc.2
    rcases hP2_prime.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega
  | primeRefute eP2 wits subTree =>
    unfold checkP2Candidate at hc
    simp only [Bool.and_eq_true, nat_add_eq, nat_mul_eq] at hc
    have hS_all : ∀ q ∈ P2 :: chosen, q ∈ N.primeFactors := fun q hq => by
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact hP2
      · exact (Finset.mem_sdiff.mp (hchosen_pf q hq')).1
    have hS_erase : ∀ q ∈ P2 :: chosen, q ∈ N.primeFactors.erase P1 := fun q hq => by
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact Finset.mem_erase.mpr ⟨by omega, hP2⟩
      · have hm := Finset.mem_sdiff.mp (hchosen_pf q hq')
        have hne1 : q ≠ P1 := fun h => hm.2 (by simp [h])
        exact Finset.mem_erase.mpr ⟨hne1, hm.1⟩
    obtain ⟨hbase_le, hbase_ev⟩ := minExpFor_sound h_floor h_qpn hP2 h3
    obtain ⟨heP2_le, heP2_ev⟩ :=
      checkExpGap_sound h_qpn hP2 hbase_ev hbase_le h3 hS_all hc.1.2
    have hP2_not_map : P2 ∉ entries.map (·.p) := by
      intro hmem
      have hfin : P2 ∈ (entries.map (·.p)).toFinset := List.mem_toFinset.mpr hmem
      rw [hfull] at hfin
      exact (Finset.mem_sdiff.mp hfin).2 (by simp)
    have hv' : ValidEntries N ({ p := P2, e := eP2, fixed := false } :: entries) := {
      nodup := List.nodup_cons.mpr ⟨hP2_not_map, hv.nodup⟩
      mem_pf := fun ent hent => by
        rcases List.mem_cons.mp hent with rfl | hent'
        · exact hP2
        · exact hv.mem_pf ent hent'
      exp_le := fun ent hent => by
        rcases List.mem_cons.mp hent with rfl | hent'
        · exact heP2_le
        · exact hv.exp_le ent hent'
      exp_even := fun ent hent => by
        rcases List.mem_cons.mp hent with rfl | hent'
        · exact heP2_ev
        · exact hv.exp_even ent hent'
      fixed_eq := fun ent hent hfix => by
        rcases List.mem_cons.mp hent with rfl | hent'
        · cases hfix
        · exact hv.fixed_eq ent hent' hfix
    }
    have hfull' : (({ p := P2, e := eP2, fixed := false } :: entries).map (·.p)).toFinset =
        N.primeFactors.erase P1 := by
      simp only [List.map_cons, List.toFinset_cons, hfull]
      ext q
      simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_erase]
      constructor
      · rintro (rfl | ⟨hq_pf, hnot⟩)
        · exact ⟨by omega, hP2⟩
        · exact ⟨fun h => hnot (Or.inl h), hq_pf⟩
      · rintro ⟨hq_ne1, hq_pf⟩
        by_cases hq2 : q = P2
        · exact Or.inl hq2
        · exact Or.inr ⟨hq_pf, fun h => h.elim hq_ne1 hq2⟩
    have hP1_odd : P1 % 2 = 1 := qpn_prime_odd h_qpn hP1
    have hP2_odd : P2 % 2 = 1 := qpn_prime_odd h_qpn hP2
    have hP1_ge : P2 + 2 ≤ P1 := by omega
    have hp1Min_ge2 : 2 ≤ P2 + 2 := by omega
    have hstarveDen_pos : 0 < P2 + 2 := by omega
    have hstarve_ratio : 2 * (P2 + 1) * (P2 + 2) ≤ 2 * (P2 + 2 - 1) * (P2 + 2) := by
      have hsub1 : P2 + 2 - 1 = P2 + 1 := by omega
      rw [hsub1]
    exact checkSecondLargestTree_sound h_floor h_qpn hP1 hp1Min_ge2 hP1_ge hstarveDen_pos hstarve_ratio
      h3 hS_erase hv' hfull' hc.2

private lemma checkP2Interval_sound
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    {N P1 P2 fuel cur p2Hi : ℕ} {has3 : Bool} {chosen : List ℕ}
    {entries : List Entry} {cands : List PCandidateCert}
    (h_qpn : IsQuasiperfect N)
    (hP1 : P1 ∈ N.primeFactors) (hP2 : P2 ∈ N.primeFactors) (hlt : P2 < P1)
    (h3 : has3 = true → 3 ∣ N)
    (hchosen_pf : ∀ q ∈ chosen, q ∈ N.primeFactors \ {P1, P2})
    (hv : ValidEntries N entries)
    (hfull : (entries.map (·.p)).toFinset = N.primeFactors \ {P1, P2})
    (hcur_odd : cur % 2 = 1)
    (hcur_le : cur ≤ P2) (hP2_le : P2 ≤ p2Hi)
    (hcheck : checkP2Interval has3 chosen entries fuel cur p2Hi cands = true) :
    False := by
  have hP2_odd : P2 % 2 = 1 := qpn_prime_odd h_qpn hP2
  induction cands generalizing cur with
  | nil =>
    unfold checkP2Interval at hcheck
    have hlt' : p2Hi < cur := Nat.blt_eq.mp hcheck
    omega
  | cons c cs ih =>
    unfold checkP2Interval at hcheck
    simp only [Bool.and_eq_true, Nat.ble_eq, nat_add_eq] at hcheck
    by_cases hEq : P2 = cur
    · subst hEq
      exact checkP2Candidate_sound h_floor h_qpn hP1 hP2 hlt h3 hchosen_pf hv hfull hcheck.1.2
    · exact ih (by omega) (by omega) hcheck.2

/-- Soundness of `checkMultiPrimeTree 2` for a two-prime stripped cofactor
    `N.primeFactors \ {P1, P2}` with `p2Min ≤ P2 < P1`, supporting `.secondLargestStarve`,
    `.secondLargestOverflow`, `.splitExpGap`, and `.p2Interval`. -/
lemma checkTwoPrimeTree_sound
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    {N P1 P2 p2Min starveNum starveDen fuel : ℕ}
    {has3 : Bool} {chosen : List ℕ} {entries : List Entry} {t : SecondLargestTree}
    (h_qpn : IsQuasiperfect N)
    (hP1 : P1 ∈ N.primeFactors) (hP2 : P2 ∈ N.primeFactors) (hlt : P2 < P1)
    (hP2_ge : p2Min ≤ P2)
    (hstarve : starveNum * prodPow N (N.primeFactors \ {P1, P2}) <
      starveDen * prodSigma N (N.primeFactors \ {P1, P2}))
    (hovf : prodSigma N (N.primeFactors \ {P1, P2}) <
      2 * prodPow N (N.primeFactors \ {P1, P2}))
    (h3 : has3 = true → 3 ∣ N)
    (hchosen_pf : ∀ q ∈ chosen, q ∈ N.primeFactors \ {P1, P2})
    (hv : ValidEntries N entries)
    (hfull : (entries.map (·.p)).toFinset = N.primeFactors \ {P1, P2})
    (hcheck : checkMultiPrimeTree 2 p2Min starveNum starveDen has3 chosen entries fuel t = true) :
    False := by
  have hchosen_pf_full : ∀ q ∈ chosen, q ∈ N.primeFactors := fun q hq =>
    (Finset.mem_sdiff.mp (hchosen_pf q hq)).1
  induction fuel generalizing entries t with
  | zero => simp [checkMultiPrimeTree] at hcheck
  | succ fuel ih =>
    cases t with
    | leaf plugin =>
      cases plugin with
      | secondLargestStarve =>
        unfold checkMultiPrimeTree at hcheck
        simp only [Nat.ble_eq, nat_mul_eq] at hcheck
        have hle := prodSigma_uDenOf_le hv
        rw [hfull] at hle
        have hpos : 0 < uDenOf entries := uDenOf_pos hv
        have h1 : starveDen * prodSigma N (N.primeFactors \ {P1, P2}) * uDenOf entries ≤
            starveNum * prodPow N (N.primeFactors \ {P1, P2}) * uDenOf entries := by
          calc starveDen * prodSigma N (N.primeFactors \ {P1, P2}) * uDenOf entries
              = starveDen * (prodSigma N (N.primeFactors \ {P1, P2}) * uDenOf entries) := by ring
            _ ≤ starveDen * (prodPow N (N.primeFactors \ {P1, P2}) * uNumOf entries) :=
                Nat.mul_le_mul_left starveDen hle
            _ = prodPow N (N.primeFactors \ {P1, P2}) * (starveDen * uNumOf entries) := by ring
            _ ≤ prodPow N (N.primeFactors \ {P1, P2}) * (starveNum * uDenOf entries) :=
                Nat.mul_le_mul_left _ hcheck
            _ = starveNum * prodPow N (N.primeFactors \ {P1, P2}) * uDenOf entries := by ring
        have h2 := Nat.le_of_mul_le_mul_right h1 hpos
        omega
      | secondLargestOverflow =>
        unfold checkMultiPrimeTree at hcheck
        simp only [Nat.ble_eq, nat_mul_eq] at hcheck
        have hlo := lNumOf_lDenOf_le hv
        rw [hfull] at hlo
        have hlD_pos : 0 < lDenOf entries :=
          (ReflectiveCertSoundness.validEntries_bounds hv.toShared).1
        have h1 : 2 * prodPow N (N.primeFactors \ {P1, P2}) * lDenOf entries ≤
            prodSigma N (N.primeFactors \ {P1, P2}) * lDenOf entries := by
          calc 2 * prodPow N (N.primeFactors \ {P1, P2}) * lDenOf entries
              = (2 * lDenOf entries) * prodPow N (N.primeFactors \ {P1, P2}) := by ring
            _ ≤ lNumOf entries * prodPow N (N.primeFactors \ {P1, P2}) :=
                Nat.mul_le_mul_right _ hcheck
            _ ≤ lDenOf entries * prodSigma N (N.primeFactors \ {P1, P2}) := hlo
            _ = prodSigma N (N.primeFactors \ {P1, P2}) * lDenOf entries := by ring
        have h2 := Nat.le_of_mul_le_mul_right h1 hlD_pos
        omega
      | omegaCeiling =>
        have hrem : (N.primeFactors \ (entries.map (·.p)).toFinset).card ≤ 2 := by
          rw [hfull]
          have hsub : N.primeFactors \ (N.primeFactors \ {P1, P2}) ⊆ ({P1, P2} : Finset ℕ) := by
            intro q hq
            simp only [Finset.mem_sdiff, not_and, not_not] at hq
            exact hq.2 hq.1
          exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
        exact UALBF.QPN.ReflectiveCertSoundness.checkOmegaCeilingEntries_sound
          h_qpn hv.toShared hrem hcheck
      | cofactorPowDvd idx =>
        have hrem : (N.primeFactors \ (entries.map (·.p)).toFinset).card ≤ 2 := by
          rw [hfull]
          have hsub : N.primeFactors \ (N.primeFactors \ {P1, P2}) ⊆ ({P1, P2} : Finset ℕ) := by
            intro q hq
            simp only [Finset.mem_sdiff, not_and, not_not] at hq
            exact hq.2 hq.1
          exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
        exact UALBF.QPN.ReflectiveCertSoundness.checkCofactorPowDvdEntries_sound
          h_qpn hv.toShared hrem hcheck
      | _ => simp [checkMultiPrimeTree] at hcheck
    | p2Interval p2Hi p2Cands =>
      unfold checkMultiPrimeTree at hcheck
      dsimp only at hcheck
      simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq, nat_mul_eq, nat_add_eq] at hcheck
      have hu := prodSigma_uDenOf_le hv
      rw [hfull] at hu
      have hP2_le : P2 ≤ p2Hi :=
        p2_interval_trap h_qpn hP1 hP2 hlt hcheck.1.1.2 (uDenOf_pos hv) hu hcheck.1.2
      have hP2_odd : P2 % 2 = 1 := qpn_prime_odd h_qpn hP2
      set startOdd := cond (Nat.beq (Nat.mod p2Min 2) 0) (p2Min + 1) p2Min
      have hstart_odd : startOdd % 2 = 1 := by
        dsimp only [startOdd]
        cases hm : Nat.beq (Nat.mod p2Min 2) 0 with
        | true =>
          have hm0 : p2Min % 2 = 0 := by simpa [Nat.beq_eq, nat_mod_eq] using hm
          simp only [cond_true]; omega
        | false =>
          have hm1 : p2Min % 2 ≠ 0 := by
            intro h; have := Nat.beq_eq.mpr h; rw [nat_mod_eq] at hm; rw [this] at hm; cases hm
          simp only [cond_false]; omega
      have hstart_le : startOdd ≤ P2 := by
        dsimp only [startOdd]
        cases hm : Nat.beq (Nat.mod p2Min 2) 0 with
        | true =>
          have hm0 : p2Min % 2 = 0 := by simpa [Nat.beq_eq, nat_mod_eq] using hm
          simp only [cond_true]; omega
        | false =>
          simp only [cond_false]; exact hP2_ge
      exact checkP2Interval_sound h_floor h_qpn hP1 hP2 hlt h3 hchosen_pf hv hfull hstart_odd hstart_le
        hP2_le hcheck.2
    | splitExpGap idx nextE gapWits loFixed hiGe =>
      unfold checkMultiPrimeTree at hcheck
      dsimp only at hcheck
      cases hget : getEntry? idx entries with
      | none => rw [hget] at hcheck; cases hcheck
      | some ent =>
        rw [hget] at hcheck
        cases hfix : ent.fixed with
        | true => simp [hfix] at hcheck
        | false =>
          simp only [hfix, cond_false, Bool.and_eq_true, Nat.blt_eq, nat_add_eq] at hcheck
          have hent_mem : ent ∈ entries := getEntry_mem hget
          have hent_pf : ent.p ∈ N.primeFactors := hv.mem_pf ent hent_mem
          have hent_le : ent.e ≤ N.factorization ent.p := hv.exp_le ent hent_mem
          have hent_even : 2 ∣ ent.e := hv.exp_even ent hent_mem
          by_cases hEq : N.factorization ent.p = ent.e
          · have hv_lo := validEntries_updateEntry (f' := true) hv hget hent_le hent_even (fun _ => hEq)
            have hfull_lo : (updateEntry idx ent.e true entries |>.map (·.p)).toFinset =
                N.primeFactors \ {P1, P2} := by
              rw [map_p_updateEntry]; exact hfull
            exact ih hv_lo hfull_lo hcheck.1.2
          · obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn ent.p
            obtain ⟨c, hc⟩ := hent_even
            have hnext_le : ent.e + 2 ≤ N.factorization ent.p := by omega
            have hnext_even : 2 ∣ ent.e + 2 := ⟨c + 1, by omega⟩
            obtain ⟨hge_next, heven_next⟩ :=
              checkExpGap_sound h_qpn hent_pf hnext_even hnext_le h3 hchosen_pf_full hcheck.1.1.2
            have hv_hi := validEntries_updateEntry (f' := false) hv hget hge_next heven_next
              (fun h => by cases h)
            have hfull_hi : (updateEntry idx nextE false entries |>.map (·.p)).toFinset =
                N.primeFactors \ {P1, P2} := by
              rw [map_p_updateEntry]; exact hfull
            exact ih hv_hi hfull_hi hcheck.2
    | _ => simp [checkMultiPrimeTree] at hcheck

end UALBF.QPN.SecondLargest
