import Quasiperfect.Kernel.LRATBridge.QPNRulesVal

/-!
# Reflective `QPNClauseRule` Soundness & End-to-End Reflective LRAT Bridge

Proves:
- `checkQPNClauseRule_sound`: every rule accepted by `checkQPNClauseRule`
  implies `ClauseHolds N atoms clause` under `IsQuasiperfect N` and `hassum`.
- `checkQPNClauseRules_sound`: discharges `∀ entry ∈ db, ClauseHolds N atoms entry.2`
  in a single reflective `decide` check.
- `lrat_qpn_reflective_sound`: end-to-end pure-kernel QPN refutation theorem
  combining `checkQPNClauseRules` and `checkLRAT` with zero manual `rcases`
  clause dispatch.
-/

namespace UALBF.Certificate.LRATBridge

open UALBF
open UALBF.QPN.BasicProperties
open UALBF.QPN.Obstruction
open UALBF.QPN.Valuation
open UALBF.QPN.ValuationObstruction
open UALBF.QPN.ValuationConservation

/-- **Pure-Kernel Soundness of Single `QPNClauseRule`**:
    If `checkQPNClauseRule atoms assumptions clause rule = true`, then `clause`
    holds semantically for any quasiperfect `N` satisfying `assumptions`. -/
@[ualbf_core_theorem]
theorem checkQPNClauseRule_sound {N : ℕ} (h_qpn : IsQuasiperfect N)
    {atoms : List QPNAtom} {assumptions : List Clause}
    (hassum : ∀ c ∈ assumptions, ClauseHolds N atoms c)
    {clause : Clause} {rule : QPNClauseRule}
    (hrule : checkQPNClauseRule atoms assumptions clause rule = true) :
    ClauseHolds N atoms clause := by
  cases rule with
  | assumption idx =>
    unfold checkQPNClauseRule at hrule
    have hget : assumptions[idx]? = some clause :=
      (option_clause_beq_eq_true_iff _ _).mp hrule
    exact hassum clause (List.mem_of_getElem? hget)
  | mod8_5ForbidsExp2 _ => exact rule_sound_mod8_5ForbidsExp2 h_qpn hrule
  | mod8_3ForbidsExp2 _ => exact rule_sound_mod8_3ForbidsExp2 h_qpn hrule
  | mod8_5ValGe6 _ _ => exact rule_sound_mod8_5ValGe6 h_qpn hrule
  | mod8_3ValGe4 _ _ => exact rule_sound_mod8_3ValGe4 h_qpn hrule
  | div3Mod3ForbidsExp2 _ _ => exact rule_sound_div3Mod3ForbidsExp2 h_qpn hrule
  | div3Mod3ValGe4 _ _ _ => exact rule_sound_div3Mod3ValGe4 h_qpn hrule
  | val3Ge4 _ _ => exact rule_sound_val3Ge4 h_qpn hrule
  | val5Ge6 _ _ => exact rule_sound_val5Ge6 h_qpn hrule
  | primeDivValGe2 _ _ => exact rule_sound_primeDivValGe2 h_qpn hrule
  | exactValImpliesPrimeDiv _ _ => exact rule_sound_exactValImpliesPrimeDiv hrule
  | exactValLtValGeMutex _ _ => exact rule_sound_exactValLtValGeMutex h_qpn hrule
  | valGeMonotone _ _ => exact rule_sound_valGeMonotone hrule
  | cyclotomicExcl _ _ => exact rule_sound_cyclotomicExcl h_qpn hrule
  | div3SigmaMod1296 v3 vSig =>
    unfold checkQPNClauseRule at hrule
    simp only [Bool.and_eq_true, clause_beq_eq_true_iff] at hrule
    rcases hrule with ⟨rfl, hm⟩
    cases hv1 : atoms[v3]? with
    | none => rw [hv1] at hm; simp at hm
    | some a1 =>
      cases hv2 : atoms[vSig]? with
      | none => rw [hv1, hv2] at hm; simp at hm
      | some a2 =>
        rw [hv1, hv2] at hm
        match a1, a2, hm with
        | .primeDiv p, .sigmaMod m r, hm' =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hm'
          rcases hm' with ⟨⟨rfl, rfl⟩, rfl⟩
          exact impl_clause_holds hv1 hv2 (qpn_sigma_mod_1296_of_3_dvd h_qpn)
  | div5SigmaMod250000 v5 vSig =>
    unfold checkQPNClauseRule at hrule
    simp only [Bool.and_eq_true, clause_beq_eq_true_iff] at hrule
    rcases hrule with ⟨rfl, hm⟩
    cases hv1 : atoms[v5]? with
    | none => rw [hv1] at hm; simp at hm
    | some a1 =>
      cases hv2 : atoms[vSig]? with
      | none => rw [hv1, hv2] at hm; simp at hm
      | some a2 =>
        rw [hv1, hv2] at hm
        match a1, a2, hm with
        | .primeDiv p, .sigmaMod m r, hm' =>
          simp only [Bool.and_eq_true, beq_iff_eq] at hm'
          rcases hm' with ⟨⟨rfl, rfl⟩, rfl⟩
          exact impl_clause_holds hv1 hv2 (qpn_sigma_mod_250000_of_5_dvd h_qpn)
  | sigmaMod16Eq3 vSig =>
    unfold checkQPNClauseRule at hrule
    simp only [Bool.and_eq_true, clause_beq_eq_true_iff] at hrule
    rcases hrule with ⟨rfl, hm⟩
    cases hv : atoms[vSig]? with
    | none => rw [hv] at hm; simp at hm
    | some a =>
      rw [hv] at hm
      match a, hm with
      | .sigmaMod m r, hm' =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hm'
        rcases hm' with ⟨rfl, rfl⟩
        exact unit_pos_clause_holds hv (qpn_mod_16_eq_3 h_qpn)
  | sigmaModCompat v1 v2 =>
    unfold checkQPNClauseRule at hrule
    simp only [Bool.and_eq_true, clause_beq_eq_true_iff] at hrule
    rcases hrule with ⟨rfl, hm⟩
    cases hv1 : atoms[v1]? with
    | none => rw [hv1] at hm; simp at hm
    | some a1 =>
      cases hv2 : atoms[v2]? with
      | none => rw [hv1, hv2] at hm; simp at hm
      | some a2 =>
        rw [hv1, hv2] at hm
        match a1, a2, hm with
        | .sigmaMod m1 r1, .sigmaMod m2 r2, hm' =>
          simp only [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hm'
          rcases hm' with ⟨⟨_, hdvd0⟩, hr⟩
          refine impl_clause_holds hv1 hv2 fun h1 => ?_
          have h := nat_mod_compat (Nat.dvd_of_mod_eq_zero hdvd0) h1
          rw [hr] at h
          exact h
  | sigmaModMutex v1 v2 =>
    unfold checkQPNClauseRule at hrule
    simp only [Bool.and_eq_true, clause_beq_eq_true_iff] at hrule
    rcases hrule with ⟨rfl, hm⟩
    cases hv1 : atoms[v1]? with
    | none => rw [hv1] at hm; simp at hm
    | some a1 =>
      cases hv2 : atoms[v2]? with
      | none => rw [hv1, hv2] at hm; simp at hm
      | some a2 =>
        rw [hv1, hv2] at hm
        match a1, a2, hm with
        | .sigmaMod m1 r1, .sigmaMod m2 r2, hm' =>
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, Nat.blt_eq] at hm'
          exact mutex_clause_holds hv1 hv2 (nat_mod_mutex hm'.2)
  | nMod8Eq1 vN =>
    unfold checkQPNClauseRule at hrule
    simp only [Bool.and_eq_true, clause_beq_eq_true_iff] at hrule
    rcases hrule with ⟨rfl, hm⟩
    cases hv : atoms[vN]? with
    | none => rw [hv] at hm; simp at hm
    | some a =>
      rw [hv] at hm
      match a, hm with
      | .nMod m r, hm' =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hm'
        rcases hm' with ⟨rfl, rfl⟩
        exact unit_pos_clause_holds hv (qpn_nMod_8_eq_1 h_qpn)
  | primeDivImpliesNMod0 vDiv vN =>
    unfold checkQPNClauseRule at hrule
    simp only [Bool.and_eq_true, clause_beq_eq_true_iff] at hrule
    rcases hrule with ⟨rfl, hm⟩
    cases hv1 : atoms[vDiv]? with
    | none => rw [hv1] at hm; simp at hm
    | some a1 =>
      cases hv2 : atoms[vN]? with
      | none => rw [hv1, hv2] at hm; simp at hm
      | some a2 =>
        rw [hv1, hv2] at hm
        match a1, a2, hm with
        | .primeDiv p, .nMod m r, hm' =>
          simp only [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hm'
          rcases hm' with ⟨⟨rfl, rfl⟩, _⟩
          exact impl_clause_holds hv1 hv2 Nat.mod_eq_zero_of_dvd
  | valGeImpliesNMod0 vGe vN =>
    unfold checkQPNClauseRule at hrule
    simp only [Bool.and_eq_true, clause_beq_eq_true_iff] at hrule
    rcases hrule with ⟨rfl, hm⟩
    cases hv1 : atoms[vGe]? with
    | none => rw [hv1] at hm; simp at hm
    | some a1 =>
      cases hv2 : atoms[vN]? with
      | none => rw [hv1, hv2] at hm; simp at hm
      | some a2 =>
        rw [hv1, hv2] at hm
        match a1, a2, hm with
        | .valGe p k, .nMod m r, hm' =>
          simp only [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hm'
          rcases hm' with ⟨⟨⟨hp, rfl⟩, _⟩, rfl⟩
          refine impl_clause_holds hv1 hv2 fun hge => ?_
          have hpow : p ^ k ∣ N :=
            ((isPrimeBool_sound hp).pow_dvd_iff_le_factorization h_qpn.1.ne').mpr hge
          exact Nat.mod_eq_zero_of_dvd hpow
  | nModImpliesSigmaMod vN vSig =>
    unfold checkQPNClauseRule at hrule
    simp only [Bool.and_eq_true, clause_beq_eq_true_iff] at hrule
    rcases hrule with ⟨rfl, hm⟩
    cases hv1 : atoms[vN]? with
    | none => rw [hv1] at hm; simp at hm
    | some a1 =>
      cases hv2 : atoms[vSig]? with
      | none => rw [hv1, hv2] at hm; simp at hm
      | some a2 =>
        rw [hv1, hv2] at hm
        match a1, a2, hm with
        | .nMod m1 r1, .sigmaMod m2 r2, hm' =>
          simp only [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hm'
          rcases hm' with ⟨⟨rfl, _⟩, hr⟩
          refine impl_clause_holds hv1 hv2 fun hn => ?_
          rw [← hr]
          exact qpn_nMod_implies_sigmaMod h_qpn hn
  | nModMutex v1 v2 =>
    unfold checkQPNClauseRule at hrule
    simp only [Bool.and_eq_true, clause_beq_eq_true_iff] at hrule
    rcases hrule with ⟨rfl, hm⟩
    cases hv1 : atoms[v1]? with
    | none => rw [hv1] at hm; simp at hm
    | some a1 =>
      cases hv2 : atoms[v2]? with
      | none => rw [hv1, hv2] at hm; simp at hm
      | some a2 =>
        rw [hv1, hv2] at hm
        match a1, a2, hm with
        | .nMod m1 r1, .nMod m2 r2, hm' =>
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, Nat.blt_eq] at hm'
          exact mutex_clause_holds hv1 hv2 (nat_mod_mutex hm'.2)
  | notDiv3NMod9 v3 vN1 vN7 vN4 =>
    unfold checkQPNClauseRule at hrule
    simp only [Bool.and_eq_true, clause_beq_eq_true_iff] at hrule
    rcases hrule with ⟨rfl, hm⟩
    cases hv1 : atoms[v3]? with
    | none => rw [hv1] at hm; simp at hm
    | some a1 =>
      cases hv2 : atoms[vN1]? with
      | none => rw [hv1, hv2] at hm; simp at hm
      | some a2 =>
        cases hv3 : atoms[vN7]? with
        | none => rw [hv1, hv2, hv3] at hm; simp at hm
        | some a3 =>
          cases hv4 : atoms[vN4]? with
          | none => rw [hv1, hv2, hv3, hv4] at hm; simp at hm
          | some a4 =>
            rw [hv1, hv2, hv3, hv4] at hm
            match a1, a2, a3, a4, hm with
            | .primeDiv p, .nMod m1 r1, .nMod m2 r2, .nMod m3 r3, hm' =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hm'
              rcases hm' with ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩
              unfold ClauseHolds
              by_cases h3 : 3 ∣ N
              · simp [Clause.eval, Lit.eval, (qpnVal_eq_true_iff N atoms hv1).mpr h3]
              · rcases qpn_mod_nine_of_not_three_dvd h_qpn h3 with h1 | h7 | h4
                · simp [Clause.eval, Lit.eval, (qpnVal_eq_true_iff N atoms hv2).mpr h1]
                · simp [Clause.eval, Lit.eval, (qpnVal_eq_true_iff N atoms hv3).mpr h7]
                · simp [Clause.eval, Lit.eval, (qpnVal_eq_true_iff N atoms hv4).mpr h4]
  | nMod9_17ForbidsDualMod3Exp2 vN vEx1 vEx2 =>
    unfold checkQPNClauseRule at hrule
    simp only [Bool.and_eq_true, clause_beq_eq_true_iff] at hrule
    rcases hrule with ⟨rfl, hm⟩
    cases hv1 : atoms[vN]? with
    | none => rw [hv1] at hm; simp at hm
    | some a1 =>
      cases hv2 : atoms[vEx1]? with
      | none => rw [hv1, hv2] at hm; simp at hm
      | some a2 =>
        cases hv3 : atoms[vEx2]? with
        | none => rw [hv1, hv2, hv3] at hm; simp at hm
        | some a3 =>
          rw [hv1, hv2, hv3] at hm
          match a1, a2, a3, hm with
          | .nMod m r, .exactVal p1 e1, .exactVal p2 e2, hm' =>
            simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
              beq_iff_eq, beq_eq_false_iff_ne] at hm'
            rcases hm' with ⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hr⟩, hp1⟩, hp2⟩, hne⟩, hm1⟩, hm2⟩
            refine mutex3_clause_holds hv1 hv2 hv3 fun hmod hex1 hex2 => ?_
            have h17 : N % 9 = 1 ∨ N % 9 = 7 := by
              rcases hr with rfl | rfl
              · exact Or.inl hmod
              · exact Or.inr hmod
            exact qpn_mod9_17_forbids_dual_mod3_exp2 h_qpn h17
              (isPrimeBool_sound hp1) (isPrimeBool_sound hp2) hne hm1 hm2 hex1 hex2

/-- **Pure-Kernel Soundness of `checkQPNClauseRules`**:
    Discharges `∀ entry ∈ db, ClauseHolds N atoms entry.2` automatically from a
    single `checkQPNClauseRules atoms assumptions db rules = true` check. -/
@[ualbf_core_theorem]
theorem checkQPNClauseRules_sound {N : ℕ} (h_qpn : IsQuasiperfect N)
    {atoms : List QPNAtom} {assumptions : List Clause}
    (hassum : ∀ c ∈ assumptions, ClauseHolds N atoms c)
    {db : CNF} {rules : List QPNClauseRule}
    (hrules : checkQPNClauseRules atoms assumptions db rules = true) :
    ∀ entry ∈ db, ClauseHolds N atoms entry.2 := by
  induction db generalizing rules with
  | nil => intro _ h; exact nomatch h
  | cons entry restDb ih =>
    cases rules with
    | nil => simp [checkQPNClauseRules] at hrules
    | cons r restRules =>
      unfold checkQPNClauseRules at hrules
      simp only [Bool.and_eq_true] at hrules
      intro e he
      rcases List.mem_cons.mp he with rfl | hmem
      · exact checkQPNClauseRule_sound h_qpn hassum hrules.1
      · exact ih hrules.2 e hmem

/-- **End-to-End Reflective Pure-Kernel QPN LRAT Refutation Soundness**:
    Given `atoms`, `assumptions`, a CNF `db` verified by `checkQPNClauseRules`,
    and an LRAT refutation `proof` (RUP + RAT + deletion) verified by `checkLRAT`,
    conclude `¬ IsQuasiperfect N` with zero manual per-clause `rcases` boilerplate. -/
@[ualbf_core_theorem]
theorem lrat_qpn_reflective_sound {N : ℕ}
    (atoms : List QPNAtom) (assumptions : List Clause)
    (db : CNF) (rules : List QPNClauseRule) (proof : LRATProof)
    (hrules : checkQPNClauseRules atoms assumptions db rules = true)
    (hcheck : checkLRAT db proof = true)
    (hassum : ∀ c ∈ assumptions, ClauseHolds N atoms c) :
    ¬ IsQuasiperfect N :=
  lrat_qpn_refutation_sound atoms db proof hcheck
    (fun h_qpn => checkQPNClauseRules_sound h_qpn hassum hrules)

end UALBF.Certificate.LRATBridge
