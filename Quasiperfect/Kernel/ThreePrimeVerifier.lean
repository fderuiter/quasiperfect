import Quasiperfect.Kernel.ThreePrimeVerifier.DFS
/-!
# Soundness Proof for the Pure-Kernel Three-Prime Interval Trap Verifier

Proves `p3_interval_trap`, `checkThreePrimeTree_sound`, and `verifyThreePrimeBound_sound`
for `ThreePrimeTree` in `Quasiperfect.Kernel.ThreePrimeCore`.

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

/-- Exact finite `P3`-interval upper bound for three stripped odd primes `P3 < P2 < P1`:
    if `S_s * uD ≤ N_s * uN` on `N.primeFactors \ {P1, P2, P3}` and
    `uN * ((p3Hi + 1) * ((p3Hi + 3) * (p3Hi + 5))) ≤ 2 * (uD * (p3Hi * ((p3Hi + 2) * (p3Hi + 4))))`
    with `0 < p3Hi`, `0 < uD`, then `P3 ≤ p3Hi`. -/
theorem p3_interval_trap {N P1 P2 P3 p3Hi uN uD : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hP1 : P1 ∈ N.primeFactors) (hP2 : P2 ∈ N.primeFactors) (hP3 : P3 ∈ N.primeFactors)
    (hlt21 : P2 < P1) (hlt32 : P3 < P2)
    (hp3Hi_pos : 0 < p3Hi) (hu_pos : 0 < uD)
    (hu_bound : prodSigma N (N.primeFactors \ {P1, P2, P3}) * uD ≤
      prodPow N (N.primeFactors \ {P1, P2, P3}) * uN)
    (hceil : uN * ((p3Hi + 1) * ((p3Hi + 3) * (p3Hi + 5))) ≤
      2 * (uD * (p3Hi * ((p3Hi + 2) * (p3Hi + 4))))) :
    P3 ≤ p3Hi := by
  by_contra hgt
  have hP3_ge : p3Hi + 1 ≤ P3 := by omega
  have hP1_odd : P1 % 2 = 1 := qpn_prime_odd h_qpn hP1
  have hP2_odd : P2 % 2 = 1 := qpn_prime_odd h_qpn hP2
  have hP3_odd : P3 % 2 = 1 := qpn_prime_odd h_qpn hP3
  have hP2_ge : p3Hi + 3 ≤ P2 := by omega
  have hP1_ge : p3Hi + 5 ≤ P1 := by omega
  have h12 : P1 ≠ P2 := by omega
  have h13 : P1 ≠ P3 := by omega
  have h23 : P2 ≠ P3 := by omega
  have hsub : ({P1, P2, P3} : Finset ℕ) ⊆ N.primeFactors := by
    intro q hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  have hN_ne : N ≠ 0 := h_qpn.1.ne'
  have hS_sub : N.primeFactors \ {P1, P2, P3} ⊆ N.primeFactors := Finset.sdiff_subset
  have hsdiff_sdiff : N.primeFactors \ (N.primeFactors \ ({P1, P2, P3} : Finset ℕ)) = {P1, P2, P3} :=
    Finset.sdiff_sdiff_eq_self hsub
  set N_s := prodPow N (N.primeFactors \ {P1, P2, P3})
  set S_s := prodSigma N (N.primeFactors \ {P1, P2, P3})
  set a1 := N.factorization P1
  set a2 := N.factorization P2
  set a3 := N.factorization P3
  have hP1_not : P1 ∉ ({P2, P3} : Finset ℕ) := by simp [h12, h13]
  have hN_eq : N = N_s * (P1 ^ a1 * (P2 ^ a2 * P3 ^ a3)) := by
    have h := prodPow_split hN_ne hS_sub
    rw [hsdiff_sdiff] at h
    simpa [N_s, a1, a2, a3, prodPow, Finset.prod_insert hP1_not, Finset.prod_pair h23] using h
  have hS_eq : 2 * N + 1 = S_s * (sigma (P1 ^ a1) * (sigma (P2 ^ a2) * sigma (P3 ^ a3))) := by
    have h := sigma_split hN_ne hS_sub
    rw [hsdiff_sdiff, h_qpn.2] at h
    simpa [S_s, a1, a2, a3, prodSigma, Finset.prod_insert hP1_not, Finset.prod_pair h23] using h
  have h_euler_step : ∀ {P a k : ℕ}, P.Prime → 0 < k → k + 1 ≤ P →
      k * sigma (P ^ a) < (k + 1) * P ^ a := by
    intro P a k hP_pr hk hP_ge
    have heuler := sigma_pp_lt_euler hP_pr (e := a)
    have hineq : k * P ≤ (k + 1) * (P - 1) := by
      have h1 : (k + 1) * P = k * P + P := by ring
      rw [Nat.mul_sub, mul_one]; omega
    have hstep : k * P * sigma (P ^ a) < (k + 1) * P * P ^ a := by
      calc k * P * sigma (P ^ a)
          ≤ (k + 1) * (P - 1) * sigma (P ^ a) := Nat.mul_le_mul_right _ hineq
        _ = (k + 1) * (sigma (P ^ a) * (P - 1)) := by ring
        _ < (k + 1) * (P ^ a * P) := Nat.mul_lt_mul_of_pos_left heuler (by omega)
        _ = (k + 1) * P * P ^ a := by ring
    have hmul : (k * sigma (P ^ a)) * P < ((k + 1) * P ^ a) * P := by linarith
    exact Nat.lt_of_mul_lt_mul_right hmul
  have h1_lt : (p3Hi + 4) * sigma (P1 ^ a1) < (p3Hi + 5) * P1 ^ a1 :=
    h_euler_step (Nat.prime_of_mem_primeFactors hP1) (by omega) hP1_ge
  have h2_lt : (p3Hi + 2) * sigma (P2 ^ a2) < (p3Hi + 3) * P2 ^ a2 :=
    h_euler_step (Nat.prime_of_mem_primeFactors hP2) (by omega) hP2_ge
  have h3_lt : p3Hi * sigma (P3 ^ a3) < (p3Hi + 1) * P3 ^ a3 :=
    h_euler_step (Nat.prime_of_mem_primeFactors hP3) hp3Hi_pos hP3_ge
  have hprod_lt :
      p3Hi * ((p3Hi + 2) * (p3Hi + 4)) * (sigma (P1 ^ a1) * (sigma (P2 ^ a2) * sigma (P3 ^ a3))) <
      (p3Hi + 1) * ((p3Hi + 3) * (p3Hi + 5)) * (P1 ^ a1 * (P2 ^ a2 * P3 ^ a3)) := by
    have hm12 := Nat.mul_lt_mul'' h2_lt h1_lt
    have hm123 := Nat.mul_lt_mul'' h3_lt hm12
    calc p3Hi * ((p3Hi + 2) * (p3Hi + 4)) * (sigma (P1 ^ a1) * (sigma (P2 ^ a2) * sigma (P3 ^ a3)))
        = (p3Hi * sigma (P3 ^ a3)) * (((p3Hi + 2) * sigma (P2 ^ a2)) * ((p3Hi + 4) * sigma (P1 ^ a1))) := by ring
      _ < ((p3Hi + 1) * P3 ^ a3) * (((p3Hi + 3) * P2 ^ a2) * ((p3Hi + 5) * P1 ^ a1)) := hm123
      _ = (p3Hi + 1) * ((p3Hi + 3) * (p3Hi + 5)) * (P1 ^ a1 * (P2 ^ a2 * P3 ^ a3)) := by ring
  have hS_pos : 0 < S_s :=
    lt_of_lt_of_le (prodPow_pos _ hS_sub) (prodPow_le_prodSigma N _ hS_sub)
  have hcomb :
      uD * (p3Hi * ((p3Hi + 2) * (p3Hi + 4))) * (2 * N + 1) <
      2 * (uD * (p3Hi * ((p3Hi + 2) * (p3Hi + 4)))) * N := by
    calc uD * (p3Hi * ((p3Hi + 2) * (p3Hi + 4))) * (2 * N + 1)
        = S_s * uD * (p3Hi * ((p3Hi + 2) * (p3Hi + 4)) *
            (sigma (P1 ^ a1) * (sigma (P2 ^ a2) * sigma (P3 ^ a3)))) := by
          rw [hS_eq]; ring
      _ < S_s * uD * ((p3Hi + 1) * ((p3Hi + 3) * (p3Hi + 5)) * (P1 ^ a1 * (P2 ^ a2 * P3 ^ a3))) :=
          Nat.mul_lt_mul_of_pos_left hprod_lt (Nat.mul_pos hS_pos hu_pos)
      _ ≤ N_s * uN * ((p3Hi + 1) * ((p3Hi + 3) * (p3Hi + 5)) * (P1 ^ a1 * (P2 ^ a2 * P3 ^ a3))) :=
          Nat.mul_le_mul_right _ hu_bound
      _ = uN * ((p3Hi + 1) * ((p3Hi + 3) * (p3Hi + 5))) * (N_s * (P1 ^ a1 * (P2 ^ a2 * P3 ^ a3))) := by ring
      _ = uN * ((p3Hi + 1) * ((p3Hi + 3) * (p3Hi + 5))) * N := by rw [← hN_eq]
      _ ≤ 2 * (uD * (p3Hi * ((p3Hi + 2) * (p3Hi + 4)))) * N := Nat.mul_le_mul_right N hceil
  have hpos : 0 < uD * (p3Hi * ((p3Hi + 2) * (p3Hi + 4))) :=
    Nat.mul_pos hu_pos (Nat.mul_pos hp3Hi_pos (Nat.mul_pos (by omega) (by omega)))
  nlinarith

private lemma checkP3Candidate_sound
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    {N P1 P2 P3 fuel : ℕ} {has3 : Bool} {chosen : List ℕ}
    {entries : List Entry} {c : PCandidateCert}
    (h_qpn : IsQuasiperfect N)
    (hP1 : P1 ∈ N.primeFactors) (hP2 : P2 ∈ N.primeFactors) (hP3 : P3 ∈ N.primeFactors)
    (hlt21 : P2 < P1) (hlt32 : P3 < P2)
    (h3 : has3 = true → 3 ∣ N)
    (hchosen_pf : ∀ q ∈ chosen, q ∈ N.primeFactors \ {P1, P2, P3})
    (hv : ValidEntries N entries)
    (hfull : (entries.map (·.p)).toFinset = N.primeFactors \ {P1, P2, P3})
    (hc : checkP3Candidate has3 chosen entries fuel P3 c = true) :
    False := by
  have hP3_prime : P3.Prime := Nat.prime_of_mem_primeFactors hP3
  cases c with
  | composite d =>
    unfold checkP3Candidate at hc
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, nat_mod_eq] at hc
    have hdvd : d ∣ P3 := Nat.dvd_of_mod_eq_zero hc.2
    rcases hP3_prime.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega
  | primeRefute eP3 wits subTree =>
    unfold checkP3Candidate at hc
    simp only [Bool.and_eq_true, nat_add_eq, nat_mul_eq] at hc
    have hS_all : ∀ q ∈ P3 :: chosen, q ∈ N.primeFactors := fun q hq => by
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact hP3
      · exact (Finset.mem_sdiff.mp (hchosen_pf q hq')).1
    have hS_sdiff2 : ∀ q ∈ P3 :: chosen, q ∈ N.primeFactors \ {P1, P2} := fun q hq => by
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact Finset.mem_sdiff.mpr ⟨hP3, by simp [show q ≠ P1 by omega, show q ≠ P2 by omega]⟩
      · have hm := Finset.mem_sdiff.mp (hchosen_pf q hq')
        exact Finset.mem_sdiff.mpr ⟨hm.1, fun h => hm.2 (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at h ⊢
          rcases h with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl))⟩
    obtain ⟨hbase_le, hbase_ev⟩ := minExpFor_sound h_floor h_qpn hP3 h3
    obtain ⟨heP3_le, heP3_ev⟩ :=
      checkExpGap_sound h_qpn hP3 hbase_ev hbase_le h3 hS_all hc.1.2
    have hP3_not_map : P3 ∉ entries.map (·.p) := by
      intro hmem
      have hfin : P3 ∈ (entries.map (·.p)).toFinset := List.mem_toFinset.mpr hmem
      rw [hfull] at hfin
      exact (Finset.mem_sdiff.mp hfin).2 (by simp)
    have hv' : ValidEntries N ({ p := P3, e := eP3, fixed := false } :: entries) := {
      nodup := List.nodup_cons.mpr ⟨hP3_not_map, hv.nodup⟩
      mem_pf := fun ent hent => by
        rcases List.mem_cons.mp hent with rfl | hent'
        · exact hP3
        · exact hv.mem_pf ent hent'
      exp_le := fun ent hent => by
        rcases List.mem_cons.mp hent with rfl | hent'
        · exact heP3_le
        · exact hv.exp_le ent hent'
      exp_even := fun ent hent => by
        rcases List.mem_cons.mp hent with rfl | hent'
        · exact heP3_ev
        · exact hv.exp_even ent hent'
      fixed_eq := fun ent hent hfix => by
        rcases List.mem_cons.mp hent with rfl | hent'
        · cases hfix
        · exact hv.fixed_eq ent hent' hfix
    }
    have hfull' : (({ p := P3, e := eP3, fixed := false } :: entries).map (·.p)).toFinset =
        N.primeFactors \ {P1, P2} := by
      simp only [List.map_cons, List.toFinset_cons, hfull]
      ext q
      simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
      constructor
      · rintro (rfl | ⟨hq_pf, hnot⟩)
        · exact ⟨hP3, by rintro (h | h) <;> omega⟩
        · exact ⟨hq_pf, fun h => hnot (h.elim Or.inl (fun h2 => Or.inr (Or.inl h2)))⟩
      · rintro ⟨hq_pf, hnot⟩
        by_cases hq3 : q = P3
        · exact Or.inl hq3
        · exact Or.inr ⟨hq_pf, by rintro (h | h | h); exact hnot (Or.inl h); exact hnot (Or.inr h); exact hq3 h⟩
    have hP1_odd : P1 % 2 = 1 := qpn_prime_odd h_qpn hP1
    have hP2_odd : P2 % 2 = 1 := qpn_prime_odd h_qpn hP2
    have hP3_odd : P3 % 2 = 1 := qpn_prime_odd h_qpn hP3
    have hP2_ge : P3 + 2 ≤ P2 := by omega
    have hP1_ge : P3 + 4 ≤ P1 := by omega
    have hratio : 2 * ((P3 + 1) * (P3 + 3)) * ((P3 + 4) * (P3 + 2)) ≤
        2 * ((P3 + 4 - 1) * (P3 + 2 - 1)) * ((P3 + 2) * (P3 + 4)) := by
      have hs1 : P3 + 4 - 1 = P3 + 3 := by omega
      have hs2 : P3 + 2 - 1 = P3 + 1 := by omega
      rw [hs1, hs2]; exact le_of_eq (by ring)
    obtain ⟨hstarve_in, hovf_in⟩ := abundancy_trap_cofactor_two_primes h_qpn hP1 hP2 (by omega)
      (by omega) (by omega) hP1_ge hP2_ge (Nat.mul_pos (by omega) (by omega)) hratio
    exact checkTwoPrimeTree_sound_sweep h_floor h_qpn hP1 hP2 hlt21 hP2_ge hstarve_in hovf_in
      h3 hS_sdiff2 hv' hfull' hc.2

private lemma checkP3Interval_sound
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    {N P1 P2 P3 fuel cur p3Hi : ℕ} {has3 : Bool} {chosen : List ℕ}
    {entries : List Entry} {cands : List PCandidateCert}
    (h_qpn : IsQuasiperfect N)
    (hP1 : P1 ∈ N.primeFactors) (hP2 : P2 ∈ N.primeFactors) (hP3 : P3 ∈ N.primeFactors)
    (hlt21 : P2 < P1) (hlt32 : P3 < P2)
    (h3 : has3 = true → 3 ∣ N)
    (hchosen_pf : ∀ q ∈ chosen, q ∈ N.primeFactors \ {P1, P2, P3})
    (hv : ValidEntries N entries)
    (hfull : (entries.map (·.p)).toFinset = N.primeFactors \ {P1, P2, P3})
    (hcur_odd : cur % 2 = 1) (hcur_le : cur ≤ P3) (hP3_le : P3 ≤ p3Hi)
    (hcheck : checkP3Interval has3 chosen entries fuel cur p3Hi cands = true) :
    False := by
  have hP3_odd : P3 % 2 = 1 := qpn_prime_odd h_qpn hP3
  induction cands generalizing cur with
  | nil =>
    unfold checkP3Interval at hcheck
    have hlt' : p3Hi < cur := Nat.blt_eq.mp hcheck
    omega
  | cons c cs ih =>
    unfold checkP3Interval at hcheck
    simp only [Bool.and_eq_true, Nat.ble_eq, nat_add_eq] at hcheck
    by_cases hEq : P3 = cur
    · subst hEq
      exact checkP3Candidate_sound h_floor h_qpn hP1 hP2 hP3 hlt21 hlt32 h3 hchosen_pf hv hfull hcheck.1.2
    · exact ih (by omega) (by omega) hcheck.2

/-- Soundness of `checkThreePrimeTree` for a three-prime stripped cofactor
    `N.primeFactors \ {P1, P2, P3}` with `p3Min ≤ P3 < P2 < P1`. -/
lemma checkThreePrimeTree_sound
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    {N P1 P2 P3 p3Min starveNum starveDen fuel : ℕ}
    {has3 : Bool} {chosen : List ℕ} {entries : List Entry} {t : ThreePrimeTree}
    (h_qpn : IsQuasiperfect N)
    (hP1 : P1 ∈ N.primeFactors) (hP2 : P2 ∈ N.primeFactors) (hP3 : P3 ∈ N.primeFactors)
    (hlt21 : P2 < P1) (hlt32 : P3 < P2)
    (hP3_ge : p3Min ≤ P3)
    (hstarve : starveNum * prodPow N (N.primeFactors \ {P1, P2, P3}) <
      starveDen * prodSigma N (N.primeFactors \ {P1, P2, P3}))
    (hovf : prodSigma N (N.primeFactors \ {P1, P2, P3}) <
      2 * prodPow N (N.primeFactors \ {P1, P2, P3}))
    (h3 : has3 = true → 3 ∣ N)
    (hchosen_pf : ∀ q ∈ chosen, q ∈ N.primeFactors \ {P1, P2, P3})
    (hv : ValidEntries N entries)
    (hfull : (entries.map (·.p)).toFinset = N.primeFactors \ {P1, P2, P3})
    (hcheck : checkThreePrimeTree p3Min starveNum starveDen has3 chosen entries fuel t = true) :
    False := by
  have hchosen_pf_full : ∀ q ∈ chosen, q ∈ N.primeFactors := fun q hq =>
    (Finset.mem_sdiff.mp (hchosen_pf q hq)).1
  induction fuel generalizing entries t with
  | zero => simp [checkThreePrimeTree] at hcheck
  | succ fuel ih =>
    cases t with
    | starve =>
      unfold checkThreePrimeTree at hcheck
      simp only [Nat.ble_eq, nat_mul_eq] at hcheck
      have hle := prodSigma_uDenOf_le hv
      rw [hfull] at hle
      have hpos : 0 < uDenOf entries := uDenOf_pos hv
      have h1 : starveDen * prodSigma N (N.primeFactors \ {P1, P2, P3}) * uDenOf entries ≤
          starveNum * prodPow N (N.primeFactors \ {P1, P2, P3}) * uDenOf entries := by
        calc starveDen * prodSigma N (N.primeFactors \ {P1, P2, P3}) * uDenOf entries
            = starveDen * (prodSigma N (N.primeFactors \ {P1, P2, P3}) * uDenOf entries) := by ring
          _ ≤ starveDen * (prodPow N (N.primeFactors \ {P1, P2, P3}) * uNumOf entries) :=
              Nat.mul_le_mul_left starveDen hle
          _ = prodPow N (N.primeFactors \ {P1, P2, P3}) * (starveDen * uNumOf entries) := by ring
          _ ≤ prodPow N (N.primeFactors \ {P1, P2, P3}) * (starveNum * uDenOf entries) :=
              Nat.mul_le_mul_left _ hcheck
          _ = starveNum * prodPow N (N.primeFactors \ {P1, P2, P3}) * uDenOf entries := by ring
      have h2 := Nat.le_of_mul_le_mul_right h1 hpos
      omega
    | overflow =>
      unfold checkThreePrimeTree at hcheck
      simp only [Nat.ble_eq, nat_mul_eq] at hcheck
      have hlo := lNumOf_lDenOf_le hv
      rw [hfull] at hlo
      have hlD_pos : 0 < lDenOf entries :=
        (ReflectiveCertSoundness.validEntries_bounds hv.toShared).1
      have h1 : 2 * prodPow N (N.primeFactors \ {P1, P2, P3}) * lDenOf entries ≤
          prodSigma N (N.primeFactors \ {P1, P2, P3}) * lDenOf entries := by
        calc 2 * prodPow N (N.primeFactors \ {P1, P2, P3}) * lDenOf entries
            = (2 * lDenOf entries) * prodPow N (N.primeFactors \ {P1, P2, P3}) := by ring
          _ ≤ lNumOf entries * prodPow N (N.primeFactors \ {P1, P2, P3}) :=
              Nat.mul_le_mul_right _ hcheck
          _ ≤ lDenOf entries * prodSigma N (N.primeFactors \ {P1, P2, P3}) := hlo
          _ = prodSigma N (N.primeFactors \ {P1, P2, P3}) * lDenOf entries := by ring
      have h2 := Nat.le_of_mul_le_mul_right h1 hlD_pos
      omega
    | omegaCeiling =>
      have hrem : (N.primeFactors \ (entries.map (·.p)).toFinset).card ≤ 3 := by
        rw [hfull]
        have hsub : N.primeFactors \ (N.primeFactors \ {P1, P2, P3}) ⊆ ({P1, P2, P3} : Finset ℕ) := by
          intro q hq; simp only [Finset.mem_sdiff, not_and, not_not] at hq; exact hq.2 hq.1
        have hle3 : ({P1, P2, P3} : Finset ℕ).card ≤ 3 :=
          le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ Finset.card_le_two)
        exact le_trans (Finset.card_le_card hsub) hle3
      exact UALBF.QPN.ReflectiveCertSoundness.checkOmegaCeilingEntries_sound
        h_qpn hv.toShared hrem hcheck
    | cofactorPowDvd idx =>
      have hrem : (N.primeFactors \ (entries.map (·.p)).toFinset).card ≤ 3 := by
        rw [hfull]
        have hsub : N.primeFactors \ (N.primeFactors \ {P1, P2, P3}) ⊆ ({P1, P2, P3} : Finset ℕ) := by
          intro q hq; simp only [Finset.mem_sdiff, not_and, not_not] at hq; exact hq.2 hq.1
        have hle3 : ({P1, P2, P3} : Finset ℕ).card ≤ 3 :=
          le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ Finset.card_le_two)
        exact le_trans (Finset.card_le_card hsub) hle3
      exact UALBF.QPN.ReflectiveCertSoundness.checkCofactorPowDvdEntries_sound
        h_qpn hv.toShared hrem hcheck
    | p3Interval p3Hi p3Cands =>
      unfold checkThreePrimeTree at hcheck
      dsimp only at hcheck
      simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, nat_mul_eq, nat_add_eq] at hcheck
      have hu := prodSigma_uDenOf_le hv
      rw [hfull] at hu
      have hP3_le : P3 ≤ p3Hi :=
        p3_interval_trap h_qpn hP1 hP2 hP3 hlt21 hlt32 hcheck.1.1 (uDenOf_pos hv) hu hcheck.1.2
      have hP3_odd : P3 % 2 = 1 := qpn_prime_odd h_qpn hP3
      set startOdd := cond (Nat.beq (Nat.mod p3Min 2) 0) (p3Min + 1) p3Min
      have hstart_odd : startOdd % 2 = 1 := by
        dsimp only [startOdd]
        cases hm : Nat.beq (Nat.mod p3Min 2) 0 with
        | true =>
          have hm0 : p3Min % 2 = 0 := by simpa [Nat.beq_eq, nat_mod_eq] using hm
          simp only [cond_true]; omega
        | false =>
          have hm1 : p3Min % 2 ≠ 0 := by
            intro h; have := Nat.beq_eq.mpr h; rw [nat_mod_eq] at hm; rw [this] at hm; cases hm
          simp only [cond_false]; omega
      have hstart_le : startOdd ≤ P3 := by
        dsimp only [startOdd]
        cases hm : Nat.beq (Nat.mod p3Min 2) 0 with
        | true =>
          have hm0 : p3Min % 2 = 0 := by simpa [Nat.beq_eq, nat_mod_eq] using hm
          simp only [cond_true]; omega
        | false =>
          simp only [cond_false]; exact hP3_ge
      exact checkP3Interval_sound h_floor h_qpn hP1 hP2 hP3 hlt21 hlt32 h3 hchosen_pf hv hfull
        hstart_odd hstart_le hP3_le hcheck.2
    | splitExpGap idx nextE gapWits loFixed hiGe =>
      unfold checkThreePrimeTree at hcheck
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
                N.primeFactors \ {P1, P2, P3} := by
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
                N.primeFactors \ {P1, P2, P3} := by
              rw [map_p_updateEntry]; exact hfull
            exact ih hv_hi hfull_hi hcheck.2

/-- Pure-kernel soundness theorem for unsharded three-prime cofactor verification with
    `ThreePrimeTree.p3Interval` triple-trapping leaf certificates (`stripped = {P1, P2, P3}`). -/
@[ualbf_core_theorem]
theorem verifyThreePrimeBound_sound
    (h_omega : OmegaBoundsHyp)
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    (B p3Min starveNum starveDen : ℕ)
    (useDiv3No5Omega8 : Bool) (primes : List ℕ) (fuel : ℕ)
    (certs : BTree ThreePrimeSubsetCert)
    (hpool : checkOddPrimePool B primes = true)
    (hdfs : checkThreePrimeBound p3Min starveNum starveDen useDiv3No5Omega8
              primes fuel certs = true)
    (hdiv3no5 : useDiv3No5Omega8 = true →
      ∀ N : ℕ, IsQuasiperfect N → 3 ∣ N → ¬(5 ∣ N) → 8 ≤ N.primeFactors.card) :
    ∀ N P1 P2 P3 : ℕ,
      IsQuasiperfect N → P1 ∈ N.primeFactors → P2 ∈ N.primeFactors → P3 ∈ N.primeFactors →
      P2 < P1 → P3 < P2 → p3Min ≤ P3 →
      starveNum * prodPow N (N.primeFactors \ {P1, P2, P3}) <
        starveDen * prodSigma N (N.primeFactors \ {P1, P2, P3}) →
      prodSigma N (N.primeFactors \ {P1, P2, P3}) <
        2 * prodPow N (N.primeFactors \ {P1, P2, P3}) →
      ∃ p ∈ N.primeFactors \ {P1, P2, P3}, B ≤ p := by
  intro N P1 P2 P3 h_qpn hP1 hP2 hP3 hlt21 hlt32 hp3Min hstarve hovf
  have h12 : P1 ≠ P2 := by omega
  have h13 : P1 ≠ P3 := by omega
  have h23 : P2 ≠ P3 := by omega
  have hsub : ({P1, P2, P3} : Finset ℕ) ⊆ N.primeFactors := by
    intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> assumption
  have hcard : ({P1, P2, P3} : Finset ℕ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
  have hge : ∀ q ∈ ({P1, P2, P3} : Finset ℕ), p3Min ≤ q := by
    intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl <;> omega
  by_contra h_no; push Not at h_no
  exact checkCustomMPDFS_sound h_omega h_floor
    (α := ThreePrimeSubsetCert)
    (getInitExps := (·.initExps))
    (checkTree := fun h3 ch ent f sc => checkThreePrimeTree p3Min starveNum starveDen h3 ch ent f sc.tree)
    h_qpn hsub hcard hge hstarve hovf
    (fun h => hdiv3no5 h N h_qpn)
    (fun _ h3 hch hv hfull htree =>
      checkThreePrimeTree_sound h_floor h_qpn hP1 hP2 hP3 hlt21 hlt32 hp3Min hstarve hovf h3 hch hv hfull htree)
    (validMPState_root_custom h_qpn hpool h_no) hdfs

end UALBF.QPN.SecondLargest
