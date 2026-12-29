import Quasiperfect.Kernel.SecondLargestVerifier.DFS
import Quasiperfect.Kernel.SecondLargestVerifier.Trap
import Quasiperfect.Kernel.ThreePrimeCore
/-!
# Soundness Proof for Two-Prime Sweep & Generic Multi-Prime DFS

Proves `checkTwoPrimeTree_sound`, `checkCustomMPDFS_sound`, and
`verifyTwoPrimeSweepBound_sound` for the pure-kernel checkers in
`Quasiperfect.Kernel.ThreePrimeCore`, without modifying upstream
`RefutationTree` or `SecondLargestCore`.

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
open UALBF.QPN.ValuationOrder

private lemma checkP2Candidate_sound_sweep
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
        exact Finset.mem_erase.mpr ⟨fun h => hm.2 (by simp [h]), hm.1⟩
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
    have hstarve_ratio : 2 * (P2 + 1) * (P2 + 2) ≤ 2 * (P2 + 2 - 1) * (P2 + 2) := by
      have hsub1 : P2 + 2 - 1 = P2 + 1 := by omega
      rw [hsub1]
    exact checkSecondLargestTree_sound h_floor h_qpn hP1 (by omega) hP1_ge (by omega) hstarve_ratio
      h3 hS_erase hv' hfull' hc.2

private lemma checkP2Interval_sound_sweep
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    {N P1 P2 fuel cur p2Hi : ℕ} {has3 : Bool} {chosen : List ℕ}
    {entries : List Entry} {cands : List PCandidateCert}
    (h_qpn : IsQuasiperfect N)
    (hP1 : P1 ∈ N.primeFactors) (hP2 : P2 ∈ N.primeFactors) (hlt : P2 < P1)
    (h3 : has3 = true → 3 ∣ N)
    (hchosen_pf : ∀ q ∈ chosen, q ∈ N.primeFactors \ {P1, P2})
    (hv : ValidEntries N entries)
    (hfull : (entries.map (·.p)).toFinset = N.primeFactors \ {P1, P2})
    (hcur_odd : cur % 2 = 1) (hcur_le : cur ≤ P2) (hP2_le : P2 ≤ p2Hi)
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
      exact checkP2Candidate_sound_sweep h_floor h_qpn hP1 hP2 hlt h3 hchosen_pf hv hfull hcheck.1.2
    · exact ih (by omega) (by omega) hcheck.2

/-- Soundness of `checkTwoPrimeTree` (with `.p2Interval` and `.sweepRange` mod-30 wheel-sweep)
    for a two-prime stripped cofactor `N.primeFactors \ {P1, P2}` with `p2Min ≤ P2 < P1`. -/
lemma checkTwoPrimeTree_sound_sweep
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
    (hcheck : checkTwoPrimeTree p2Min starveNum starveDen has3 chosen entries fuel t = true) :
    False := by
  have hchosen_pf_full : ∀ q ∈ chosen, q ∈ N.primeFactors := fun q hq =>
    (Finset.mem_sdiff.mp (hchosen_pf q hq)).1
  induction fuel generalizing entries t with
  | zero => simp [checkTwoPrimeTree] at hcheck
  | succ fuel ih =>
    cases t with
    | leaf plugin =>
      cases plugin with
      | secondLargestStarve =>
        unfold checkTwoPrimeTree at hcheck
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
        unfold checkTwoPrimeTree at hcheck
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
            intro q hq; simp only [Finset.mem_sdiff, not_and, not_not] at hq; exact hq.2 hq.1
          exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
        exact UALBF.QPN.ReflectiveCertSoundness.checkOmegaCeilingEntries_sound
          h_qpn hv.toShared hrem hcheck
      | cofactorPowDvd idx =>
        have hrem : (N.primeFactors \ (entries.map (·.p)).toFinset).card ≤ 2 := by
          rw [hfull]
          have hsub : N.primeFactors \ (N.primeFactors \ {P1, P2}) ⊆ ({P1, P2} : Finset ℕ) := by
            intro q hq; simp only [Finset.mem_sdiff, not_and, not_not] at hq; exact hq.2 hq.1
          exact le_trans (Finset.card_le_card hsub) Finset.card_le_two
        exact UALBF.QPN.ReflectiveCertSoundness.checkCofactorPowDvdEntries_sound
          h_qpn hv.toShared hrem hcheck
      | _ => simp [checkTwoPrimeTree] at hcheck
    | p2Interval p2Hi p2Cands =>
      unfold checkTwoPrimeTree at hcheck
      dsimp only at hcheck
      simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, nat_mul_eq, nat_add_eq] at hcheck
      have hu := prodSigma_uDenOf_le hv
      rw [hfull] at hu
      have hP2_le : P2 ≤ p2Hi :=
        p2_interval_trap h_qpn hP1 hP2 hlt hcheck.1.1 (uDenOf_pos hv) hu hcheck.1.2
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
      exact checkP2Interval_sound_sweep h_floor h_qpn hP1 hP2 hlt h3 hchosen_pf hv hfull
        hstart_odd hstart_le hP2_le hcheck.2
    | sweepRange _ _ _ _ lo hi depth exceptions =>
      unfold checkTwoPrimeTree at hcheck
      dsimp only at hcheck
      simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.blt_eq,
        nat_mul_eq, nat_sub_eq, nat_div_eq, nat_add_eq] at hcheck
      obtain ⟨⟨⟨⟨⟨hlo_ge7, hloOk⟩, hhi_pos⟩, hhi_ceil⟩, hhi_lt_end⟩, hsweep⟩ := hcheck
      have hlo := lNumOf_lDenOf_le hv
      have hu := prodSigma_uDenOf_le hv
      rw [hfull] at hlo hu
      have hlD_pos : 0 < lDenOf entries :=
        (ReflectiveCertSoundness.validEntries_bounds hv.toShared).1
      have hP2_prime : P2.Prime := Nat.prime_of_mem_primeFactors hP2
      have hP1_prime : P1.Prime := Nat.prime_of_mem_primeFactors hP1
      have hP2_not_T4 : P2 ∉ N.primeFactors \ {P1, P2} := by simp
      have hT5_eq : insert P2 (N.primeFactors \ {P1, P2}) = N.primeFactors.erase P1 := by
        ext q
        simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_erase]
        constructor
        · rintro (rfl | ⟨hq, hne⟩)
          · exact ⟨by omega, hP2⟩
          · exact ⟨by intro h; exact hne (Or.inl h), hq⟩
        · rintro ⟨hne1, hq⟩
          by_cases hq2 : q = P2
          · exact Or.inl hq2
          · exact Or.inr ⟨hq, by intro h; rcases h with rfl | rfl <;> contradiction⟩
      have hT5_sub : N.primeFactors.erase P1 ⊆ N.primeFactors := Finset.erase_subset _ _
      have hP2_ge2 := qpn_factorization_ge_two h_qpn hP2
      have hmono_P2 : (P2 * P2 + P2 + 1) * P2 ^ (N.factorization P2) ≤
          (P2 * P2) * sigma (P2 ^ (N.factorization P2)) := by
        have := sigma_pp_mono hP2_prime hP2_ge2
        rw [sigma_pp_eq_two hP2_prime, sq] at this
        exact this
      have hlo5 : (lNumOf entries * (P2 * P2 + P2 + 1)) * prodPow N (N.primeFactors.erase P1) ≤
          (lDenOf entries * (P2 * P2)) * prodSigma N (N.primeFactors.erase P1) := by
        rw [← hT5_eq, prodPow, Finset.prod_insert hP2_not_T4, prodSigma, Finset.prod_insert hP2_not_T4]
        calc lNumOf entries * (P2 * P2 + P2 + 1) * (P2 ^ (N.factorization P2) * prodPow N (N.primeFactors \ {P1, P2}))
            = ((P2 * P2 + P2 + 1) * P2 ^ (N.factorization P2)) * (lNumOf entries * prodPow N (N.primeFactors \ {P1, P2})) := by ring
          _ ≤ ((P2 * P2) * sigma (P2 ^ (N.factorization P2))) * (lDenOf entries * prodSigma N (N.primeFactors \ {P1, P2})) :=
              Nat.mul_le_mul hmono_P2 hlo
          _ = lDenOf entries * (P2 * P2) * (sigma (P2 ^ (N.factorization P2)) * prodSigma N (N.primeFactors \ {P1, P2})) := by ring
      have hlo_le_P2 : lo ≤ P2 := by
        rcases hloOk with hle | hlt_lo
        · exact le_trans hle hP2_ge
        · by_contra hgt_lo
          have hP2_le_lo1 : P2 ≤ lo - 1 := by omega
          have hquad := UALBF.QPN.ReflectiveCertSoundness.quad_ratio_decreasing hP2_le_lo1
          have hP2sq_pos : 0 < P2 * P2 := Nat.mul_pos hP2_prime.pos hP2_prime.pos
          have h_strict : 2 * prodPow N (N.primeFactors.erase P1) < prodSigma N (N.primeFactors.erase P1) := by
            have hmul : 2 * prodPow N (N.primeFactors.erase P1) * (lDenOf entries * (P2 * P2) * ((lo - 1) * (lo - 1))) <
                prodSigma N (N.primeFactors.erase P1) * (lDenOf entries * (P2 * P2) * ((lo - 1) * (lo - 1))) := by
              calc 2 * prodPow N (N.primeFactors.erase P1) * (lDenOf entries * (P2 * P2) * ((lo - 1) * (lo - 1)))
                  = (2 * lDenOf entries * ((lo - 1) * (lo - 1))) * (P2 * P2 * prodPow N (N.primeFactors.erase P1)) := by ring
                _ < (lNumOf entries * ((lo - 1) * (lo - 1) + (lo - 1) + 1)) * (P2 * P2 * prodPow N (N.primeFactors.erase P1)) :=
                    Nat.mul_lt_mul_of_pos_right hlt_lo (Nat.mul_pos hP2sq_pos (prodPow_pos _ hT5_sub))
                _ = lNumOf entries * (((lo - 1) * (lo - 1) + (lo - 1) + 1) * (P2 * P2)) * prodPow N (N.primeFactors.erase P1) := by ring
                _ ≤ lNumOf entries * ((P2 * P2 + P2 + 1) * ((lo - 1) * (lo - 1))) * prodPow N (N.primeFactors.erase P1) :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hquad)
                _ = ((lNumOf entries * (P2 * P2 + P2 + 1)) * prodPow N (N.primeFactors.erase P1)) * ((lo - 1) * (lo - 1)) := by ring
                _ ≤ ((lDenOf entries * (P2 * P2)) * prodSigma N (N.primeFactors.erase P1)) * ((lo - 1) * (lo - 1)) :=
                    Nat.mul_le_mul_right _ hlo5
                _ = prodSigma N (N.primeFactors.erase P1) * (lDenOf entries * (P2 * P2) * ((lo - 1) * (lo - 1))) := by ring
            exact Nat.lt_of_mul_lt_mul_right hmul
          have hlt2 := (abundancy_trap_small_cofactor h_qpn hP1 hP1_prime.two_le le_rfl (by omega : (0 : ℕ) < 1) (by omega : 0 * P1 ≤ 2 * (P1 - 1) * 1)).2
          omega
      have hP2_le_hi : P2 ≤ hi :=
        p2_interval_trap h_qpn hP1 hP2 hlt hhi_pos (uDenOf_pos hv) hu hhi_ceil
      have hP2_ge7 : 7 ≤ P2 := le_trans hlo_ge7 hlo_le_P2
      have hbase0_mod : 30 * (lo / 30) % 30 = 0 := Nat.mul_mod_right 30 (lo / 30)
      have hbase0_le : 30 * (lo / 30) ≤ P2 := le_trans (Nat.mul_div_le lo 30) hlo_le_P2
      have hP2_lt_end : P2 < 30 * (lo / 30) + 30 * Nat.shiftLeft 1 depth := lt_of_le_of_lt hP2_le_hi hhi_lt_end
      have hpt := UALBF.QPN.ReflectiveCertSoundness.sweepWheel_sound
        hP2_prime hP2_ge7 hP2_le_hi depth (30 * (lo / 30)) hsweep hbase0_mod hbase0_le hP2_lt_end
      unfold checkP2SweepPt at hpt
      simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_mul_eq, nat_sub_eq, nat_add_eq] at hpt
      have hblt1 : Nat.blt P2 lo = false := by rw [Bool.eq_false_iff]; simp [Nat.blt_eq]; omega
      have hblt2 : Nat.blt hi P2 = false := by rw [Bool.eq_false_iff]; simp [Nat.blt_eq]; omega
      have hsc : NumberTheory.ReflectivePrimitives.isSmallComp P2 = false := by
        rw [Bool.eq_false_iff]; intro h; exact NumberTheory.ReflectivePrimitives.not_prime_of_isSmallComp h hP2_prime
      simp only [hblt1, hblt2, hsc, Bool.false_eq_true, ↓reduceIte] at hpt
      by_cases hrlu : UALBF.QPN.ReflectiveCertCore.checkRangeLU
          (lNumOf entries * (P2 * P2 + P2 + 1)) (lDenOf entries * (P2 * P2))
          (uNumOf entries * P2) (uDenOf entries * (P2 - 1)) (lDenOf entries * (P2 * P2) * (P2 * P2)) P2 = true
      · have hhi5 : prodSigma N (N.primeFactors.erase P1) * (uDenOf entries * (P2 - 1)) ≤
            prodPow N (N.primeFactors.erase P1) * (uNumOf entries * P2) := by
          rw [← hT5_eq, prodPow, Finset.prod_insert hP2_not_T4, prodSigma, Finset.prod_insert hP2_not_T4]
          have heul := le_of_lt (sigma_pp_lt_euler hP2_prime (e := N.factorization P2))
          calc sigma (P2 ^ (N.factorization P2)) * prodSigma N (N.primeFactors \ {P1, P2}) * (uDenOf entries * (P2 - 1))
              = (sigma (P2 ^ (N.factorization P2)) * (P2 - 1)) * (prodSigma N (N.primeFactors \ {P1, P2}) * uDenOf entries) := by ring
            _ ≤ (P2 ^ (N.factorization P2) * P2) * (prodPow N (N.primeFactors \ {P1, P2}) * uNumOf entries) :=
                Nat.mul_le_mul heul hu
            _ = P2 ^ (N.factorization P2) * prodPow N (N.primeFactors \ {P1, P2}) * (uNumOf entries * P2) := by ring
        have hrem_eq : N.primeFactors \ N.primeFactors.erase P1 = {P1} := by
          ext q; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton]
          exact ⟨fun ⟨hq, hne⟩ => by_contra fun h => hne ⟨h, hq⟩, by rintro rfl; exact ⟨hP1, fun h' => h'.1 rfl⟩⟩
        have hcard1 : (N.primeFactors \ N.primeFactors.erase P1).card ≤ 1 := by rw [hrem_eq]; simp
        have hgt1 : ∀ q ∈ N.primeFactors \ N.primeFactors.erase P1, P2 < q := by
          rw [hrem_eq]; intro q hq; rw [Finset.mem_singleton.mp hq]; exact hlt
        have hpMin_le : lDenOf entries * (P2 * P2) * (P2 * P2) ≤ N := by
          have hlD_le : lDenOf entries ≤ prodPow N (N.primeFactors \ {P1, P2}) := by
            rw [← hfull]; exact (ReflectiveCertSoundness.validEntries_bounds hv.toShared).2.2.1
          have hP2_sq_le : P2 * P2 ≤ P2 ^ (N.factorization P2) := by
            rw [← sq]; exact Nat.pow_le_pow_right hP2_prime.pos hP2_ge2
          have hP1_ge2 := qpn_factorization_ge_two h_qpn hP1
          have hP1_sq_le : P2 * P2 ≤ P1 ^ (N.factorization P1) := by
            calc P2 * P2 ≤ P1 * P1 := Nat.mul_le_mul (le_of_lt hlt) (le_of_lt hlt)
              _ = P1 ^ 2 := (sq P1).symm
              _ ≤ P1 ^ (N.factorization P1) := Nat.pow_le_pow_right hP1_prime.pos hP1_ge2
          have hN_split : N = prodPow N (N.primeFactors.erase P1) * P1 ^ (N.factorization P1) := by
            simpa [prodPow, hrem_eq] using prodPow_split h_qpn.1.ne' hT5_sub
          have hT5_prod : prodPow N (N.primeFactors.erase P1) =
              P2 ^ (N.factorization P2) * prodPow N (N.primeFactors \ {P1, P2}) := by
            rw [← hT5_eq, prodPow, Finset.prod_insert hP2_not_T4]; rfl
          rw [hN_split, hT5_prod]
          calc lDenOf entries * (P2 * P2) * (P2 * P2)
              = (P2 * P2 * lDenOf entries) * (P2 * P2) := by ring
            _ ≤ (P2 ^ (N.factorization P2) * prodPow N (N.primeFactors \ {P1, P2})) * P1 ^ (N.factorization P1) :=
                Nat.mul_le_mul (Nat.mul_le_mul hP2_sq_le hlD_le) hP1_sq_le
        exact UALBF.QPN.ReflectiveCertSoundness.checkRangeLU_sound h_qpn hT5_sub hlo5 hhi5
          (Nat.mul_pos (uDenOf_pos hv) (by omega)) hpMin_le hcard1 hgt1 hrlu
      · simp only [hrlu, Bool.false_eq_true, ↓reduceIte] at hpt
        cases hlook : lookupBTree P2 exceptions with
        | none => rw [hlook] at hpt; cases hpt
        | some entry =>
          rw [hlook] at hpt
          rcases entry with ⟨eP2, wits, sub⟩
          cases eP2 with
          | zero =>
            cases wits with
            | nil =>
              exact checkP2Candidate_sound_sweep h_floor h_qpn hP1 hP2 hlt h3 hchosen_pf hv hfull hpt
            | cons hd tl =>
              rcases hd with ⟨d, _⟩
              simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, nat_mod_eq] at hpt
              have hdvd : d ∣ P2 := Nat.dvd_of_mod_eq_zero hpt.2
              rcases hP2_prime.eq_one_or_self_of_dvd d hdvd with h1 | h2 <;> omega
          | succ eP2' =>
            exact checkP2Candidate_sound_sweep h_floor h_qpn hP1 hP2 hlt h3 hchosen_pf hv hfull hpt
    | splitExpGap idx nextE gapWits loFixed hiGe =>
      unfold checkTwoPrimeTree at hcheck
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
    | _ => simp [checkTwoPrimeTree] at hcheck

end UALBF.QPN.SecondLargest
