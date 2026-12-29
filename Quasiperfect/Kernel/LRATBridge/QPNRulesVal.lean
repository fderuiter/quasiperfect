import Quasiperfect.Kernel.LRATBridge.QPNLemmas

/-!
# Reflective `QPNClauseRule` Soundness Helpers (Valuation, Mod-8, LTE, Cyclotomic)

Per-rule soundness helpers for valuation, mod-8, mod-3 LTE, and cyclotomic
`QPNClauseRule` constructors, keeping `LRATBridge/QPNRules.lean` strictly `< 500` LOC.
-/

namespace UALBF.Certificate.LRATBridge

open UALBF
open UALBF.QPN.BasicProperties
open UALBF.QPN.Obstruction
open UALBF.QPN.Valuation
open UALBF.QPN.ValuationObstruction
open UALBF.QPN.ValuationConservation

lemma clause_beq_eq_true_iff (a b : Clause) : (a == b) = true ↔ a = b := by
  induction a generalizing b with
  | nil => cases b <;> simp
  | cons x xs ih =>
    cases b with
    | nil => simp
    | cons y ys =>
      change ((x == y) && (xs == ys)) = true ↔ x :: xs = y :: ys
      simp only [Bool.and_eq_true, Lit.beq_eq_true_iff, ih, List.cons.injEq]

lemma option_clause_beq_eq_true_iff (a b : Option Clause) :
    (a == b) = true ↔ a = b := by
  cases a with
  | none => cases b <;> simp
  | some c1 =>
    cases b with
    | none => simp
    | some c2 =>
      change (c1 == c2) = true ↔ some c1 = some c2
      simp [clause_beq_eq_true_iff]

lemma rule_sound_mod8_5ForbidsExp2 {N : ℕ} (h_qpn : IsQuasiperfect N)
    {atoms : List QPNAtom} {assumptions : List Clause} {clause : Clause} {vEx : Nat}
    (h : checkQPNClauseRule atoms assumptions clause (.mod8_5ForbidsExp2 vEx) = true) :
    ClauseHolds N atoms clause := by
  unfold checkQPNClauseRule at h
  simp only [Bool.and_eq_true, clause_beq_eq_true_iff] at h
  rcases h with ⟨rfl, hm⟩
  cases hv : atoms[vEx]? with
  | none => rw [hv] at hm; simp at hm
  | some a =>
    rw [hv] at hm
    match a, hm with
    | .exactVal p 1, hm' =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hm'
      exact unit_neg_clause_holds hv
        (qpn_mod8_5_forbids_exp2 h_qpn (isPrimeBool_sound hm'.1) hm'.2)

lemma rule_sound_mod8_3ForbidsExp2 {N : ℕ} (h_qpn : IsQuasiperfect N)
    {atoms : List QPNAtom} {assumptions : List Clause} {clause : Clause} {vEx : Nat}
    (h : checkQPNClauseRule atoms assumptions clause (.mod8_3ForbidsExp2 vEx) = true) :
    ClauseHolds N atoms clause := by
  unfold checkQPNClauseRule at h
  simp only [Bool.and_eq_true, clause_beq_eq_true_iff] at h
  rcases h with ⟨rfl, hm⟩
  cases hv : atoms[vEx]? with
  | none => rw [hv] at hm; simp at hm
  | some a =>
    rw [hv] at hm
    match a, hm with
    | .exactVal p 1, hm' =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hm'
      exact unit_neg_clause_holds hv
        (qpn_mod8_3_forbids_exp2 h_qpn (isPrimeBool_sound hm'.1) hm'.2)

lemma rule_sound_mod8_5ValGe6 {N : ℕ} (h_qpn : IsQuasiperfect N)
    {atoms : List QPNAtom} {assumptions : List Clause} {clause : Clause} {vDiv vGe : Nat}
    (h : checkQPNClauseRule atoms assumptions clause (.mod8_5ValGe6 vDiv vGe) = true) :
    ClauseHolds N atoms clause := by
  unfold checkQPNClauseRule at h
  simp only [Bool.and_eq_true, clause_beq_eq_true_iff] at h
  rcases h with ⟨rfl, hm⟩
  cases hv1 : atoms[vDiv]? with
  | none => rw [hv1] at hm; simp at hm
  | some a1 =>
    cases hv2 : atoms[vGe]? with
    | none => rw [hv1, hv2] at hm; simp at hm
    | some a2 =>
      rw [hv1, hv2] at hm
      match a1, a2, hm with
      | .primeDiv p, .valGe p' k, hm' =>
        simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hm'
        rcases hm' with ⟨⟨⟨rfl, hp⟩, hmod⟩, hk⟩
        refine impl_clause_holds hv1 hv2 fun hdvd => ?_
        have hmem : p ∈ N.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨isPrimeBool_sound hp, hdvd, h_qpn.1.ne'⟩
        exact le_trans hk (val_ge_6_of_mod8_5 h_qpn hmem hmod)

lemma rule_sound_mod8_3ValGe4 {N : ℕ} (h_qpn : IsQuasiperfect N)
    {atoms : List QPNAtom} {assumptions : List Clause} {clause : Clause} {vDiv vGe : Nat}
    (h : checkQPNClauseRule atoms assumptions clause (.mod8_3ValGe4 vDiv vGe) = true) :
    ClauseHolds N atoms clause := by
  unfold checkQPNClauseRule at h
  simp only [Bool.and_eq_true, clause_beq_eq_true_iff] at h
  rcases h with ⟨rfl, hm⟩
  cases hv1 : atoms[vDiv]? with
  | none => rw [hv1] at hm; simp at hm
  | some a1 =>
    cases hv2 : atoms[vGe]? with
    | none => rw [hv1, hv2] at hm; simp at hm
    | some a2 =>
      rw [hv1, hv2] at hm
      match a1, a2, hm with
      | .primeDiv p, .valGe p' k, hm' =>
        simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hm'
        rcases hm' with ⟨⟨⟨rfl, hp⟩, hmod⟩, hk⟩
        refine impl_clause_holds hv1 hv2 fun hdvd => ?_
        exact le_trans hk (qpn_valGe_4_of_mod8_3 h_qpn (isPrimeBool_sound hp) hmod hdvd)

lemma rule_sound_div3Mod3ForbidsExp2 {N : ℕ} (h_qpn : IsQuasiperfect N)
    {atoms : List QPNAtom} {assumptions : List Clause} {clause : Clause} {v3 vEx : Nat}
    (h : checkQPNClauseRule atoms assumptions clause (.div3Mod3ForbidsExp2 v3 vEx) = true) :
    ClauseHolds N atoms clause := by
  unfold checkQPNClauseRule at h
  simp only [Bool.and_eq_true, clause_beq_eq_true_iff] at h
  rcases h with ⟨rfl, hm⟩
  cases hv1 : atoms[v3]? with
  | none => rw [hv1] at hm; simp at hm
  | some a1 =>
    cases hv2 : atoms[vEx]? with
    | none => rw [hv1, hv2] at hm; simp at hm
    | some a2 =>
      rw [hv1, hv2] at hm
      match a1, a2, hm with
      | .primeDiv 3, .exactVal p 1, hm' =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hm'
        refine mutex_clause_holds hv1 hv2 fun h3 => ?_
        exact qpn_div3_mod3_forbids_exp2 h_qpn h3 (isPrimeBool_sound hm'.1) hm'.2

lemma rule_sound_div3Mod3ValGe4 {N : ℕ} (h_qpn : IsQuasiperfect N)
    {atoms : List QPNAtom} {assumptions : List Clause} {clause : Clause} {v3 vDiv vGe : Nat}
    (h : checkQPNClauseRule atoms assumptions clause (.div3Mod3ValGe4 v3 vDiv vGe) = true) :
    ClauseHolds N atoms clause := by
  unfold checkQPNClauseRule at h
  simp only [Bool.and_eq_true, clause_beq_eq_true_iff] at h
  rcases h with ⟨rfl, hm⟩
  cases hv1 : atoms[v3]? with
  | none => rw [hv1] at hm; simp at hm
  | some a1 =>
    cases hv2 : atoms[vDiv]? with
    | none => rw [hv1, hv2] at hm; simp at hm
    | some a2 =>
      cases hv3 : atoms[vGe]? with
      | none => rw [hv1, hv2, hv3] at hm; simp at hm
      | some a3 =>
        rw [hv1, hv2, hv3] at hm
        match a1, a2, a3, hm with
        | .primeDiv 3, .primeDiv p, .valGe p' k, hm' =>
          simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hm'
          rcases hm' with ⟨⟨⟨rfl, hp⟩, hmod⟩, hk⟩
          refine impl2_clause_holds hv1 hv2 hv3 fun h3 hdvd => ?_
          exact le_trans hk
            (qpn_valGe_4_of_div3_mod3 h_qpn h3 (isPrimeBool_sound hp) hmod hdvd)

lemma rule_sound_val3Ge4 {N : ℕ} (h_qpn : IsQuasiperfect N)
    {atoms : List QPNAtom} {assumptions : List Clause} {clause : Clause} {v3 vGe : Nat}
    (h : checkQPNClauseRule atoms assumptions clause (.val3Ge4 v3 vGe) = true) :
    ClauseHolds N atoms clause := by
  unfold checkQPNClauseRule at h
  simp only [Bool.and_eq_true, clause_beq_eq_true_iff] at h
  rcases h with ⟨rfl, hm⟩
  cases hv1 : atoms[v3]? with
  | none => rw [hv1] at hm; simp at hm
  | some a1 =>
    cases hv2 : atoms[vGe]? with
    | none => rw [hv1, hv2] at hm; simp at hm
    | some a2 =>
      rw [hv1, hv2] at hm
      match a1, a2, hm with
      | .primeDiv 3, .valGe 3 k, hm' =>
        have hk : k ≤ 4 := Nat.ble_eq.mp hm'
        refine impl_clause_holds hv1 hv2 fun h3 => ?_
        have hmem : 3 ∈ N.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3, h_qpn.1.ne'⟩
        exact le_trans hk (val_3_ge_4 h_qpn hmem)

lemma rule_sound_val5Ge6 {N : ℕ} (h_qpn : IsQuasiperfect N)
    {atoms : List QPNAtom} {assumptions : List Clause} {clause : Clause} {v5 vGe : Nat}
    (h : checkQPNClauseRule atoms assumptions clause (.val5Ge6 v5 vGe) = true) :
    ClauseHolds N atoms clause := by
  unfold checkQPNClauseRule at h
  simp only [Bool.and_eq_true, clause_beq_eq_true_iff] at h
  rcases h with ⟨rfl, hm⟩
  cases hv1 : atoms[v5]? with
  | none => rw [hv1] at hm; simp at hm
  | some a1 =>
    cases hv2 : atoms[vGe]? with
    | none => rw [hv1, hv2] at hm; simp at hm
    | some a2 =>
      rw [hv1, hv2] at hm
      match a1, a2, hm with
      | .primeDiv 5, .valGe 5 k, hm' =>
        have hk : k ≤ 6 := Nat.ble_eq.mp hm'
        refine impl_clause_holds hv1 hv2 fun h5 => ?_
        have hmem : 5 ∈ N.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨by decide, h5, h_qpn.1.ne'⟩
        exact le_trans hk (val_5_ge_6 h_qpn hmem)

lemma rule_sound_primeDivValGe2 {N : ℕ} (h_qpn : IsQuasiperfect N)
    {atoms : List QPNAtom} {assumptions : List Clause} {clause : Clause} {vDiv vGe : Nat}
    (h : checkQPNClauseRule atoms assumptions clause (.primeDivValGe2 vDiv vGe) = true) :
    ClauseHolds N atoms clause := by
  unfold checkQPNClauseRule at h
  simp only [Bool.and_eq_true, clause_beq_eq_true_iff] at h
  rcases h with ⟨rfl, hm⟩
  cases hv1 : atoms[vDiv]? with
  | none => rw [hv1] at hm; simp at hm
  | some a1 =>
    cases hv2 : atoms[vGe]? with
    | none => rw [hv1, hv2] at hm; simp at hm
    | some a2 =>
      rw [hv1, hv2] at hm
      match a1, a2, hm with
      | .primeDiv p, .valGe p' k, hm' =>
        simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hm'
        rcases hm' with ⟨⟨rfl, hp⟩, hk⟩
        refine impl_clause_holds hv1 hv2 fun hdvd => ?_
        have hmem : p ∈ N.primeFactors :=
          Nat.mem_primeFactors.mpr ⟨isPrimeBool_sound hp, hdvd, h_qpn.1.ne'⟩
        exact le_trans hk (qpn_factorization_ge_two h_qpn hmem)

lemma rule_sound_exactValImpliesPrimeDiv {N : ℕ}
    {atoms : List QPNAtom} {assumptions : List Clause} {clause : Clause} {vEx vDiv : Nat}
    (h : checkQPNClauseRule atoms assumptions clause (.exactValImpliesPrimeDiv vEx vDiv) = true) :
    ClauseHolds N atoms clause := by
  unfold checkQPNClauseRule at h
  simp only [Bool.and_eq_true, clause_beq_eq_true_iff] at h
  rcases h with ⟨rfl, hm⟩
  cases hv1 : atoms[vEx]? with
  | none => rw [hv1] at hm; simp at hm
  | some a1 =>
    cases hv2 : atoms[vDiv]? with
    | none => rw [hv1, hv2] at hm; simp at hm
    | some a2 =>
      rw [hv1, hv2] at hm
      match a1, a2, hm with
      | .exactVal p e, .primeDiv p', hm' =>
        simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hm'
        rcases hm' with ⟨rfl, he⟩
        refine impl_clause_holds hv1 hv2 fun hex => ?_
        exact dvd_trans (dvd_pow_self p (by omega)) hex.1

lemma rule_sound_exactValLtValGeMutex {N : ℕ} (h_qpn : IsQuasiperfect N)
    {atoms : List QPNAtom} {assumptions : List Clause} {clause : Clause} {vEx vGe : Nat}
    (h : checkQPNClauseRule atoms assumptions clause (.exactValLtValGeMutex vEx vGe) = true) :
    ClauseHolds N atoms clause := by
  unfold checkQPNClauseRule at h
  simp only [Bool.and_eq_true, clause_beq_eq_true_iff] at h
  rcases h with ⟨rfl, hm⟩
  cases hv1 : atoms[vEx]? with
  | none => rw [hv1] at hm; simp at hm
  | some a1 =>
    cases hv2 : atoms[vGe]? with
    | none => rw [hv1, hv2] at hm; simp at hm
    | some a2 =>
      rw [hv1, hv2] at hm
      match a1, a2, hm with
      | .exactVal p e, .valGe p' k, hm' =>
        simp only [Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at hm'
        rcases hm' with ⟨⟨rfl, hp⟩, hlt⟩
        refine mutex_clause_holds hv1 hv2 fun hex hge => ?_
        exact qpn_exactVal_valGe_mutex h_qpn (isPrimeBool_sound hp) hlt hex hge

lemma rule_sound_valGeMonotone {N : ℕ}
    {atoms : List QPNAtom} {assumptions : List Clause} {clause : Clause} {vHi vLo : Nat}
    (h : checkQPNClauseRule atoms assumptions clause (.valGeMonotone vHi vLo) = true) :
    ClauseHolds N atoms clause := by
  unfold checkQPNClauseRule at h
  simp only [Bool.and_eq_true, clause_beq_eq_true_iff] at h
  rcases h with ⟨rfl, hm⟩
  cases hv1 : atoms[vHi]? with
  | none => rw [hv1] at hm; simp at hm
  | some a1 =>
    cases hv2 : atoms[vLo]? with
    | none => rw [hv1, hv2] at hm; simp at hm
    | some a2 =>
      rw [hv1, hv2] at hm
      match a1, a2, hm with
      | .valGe p k1, .valGe p' k2, hm' =>
        simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at hm'
        rcases hm' with ⟨rfl, hle⟩
        exact impl_clause_holds hv1 hv2 (fun h => le_trans hle h)

lemma rule_sound_cyclotomicExcl {N : ℕ} (h_qpn : IsQuasiperfect N)
    {atoms : List QPNAtom} {assumptions : List Clause} {clause : Clause} {vEx vDivQ : Nat}
    (h : checkQPNClauseRule atoms assumptions clause (.cyclotomicExcl vEx vDivQ) = true) :
    ClauseHolds N atoms clause := by
  unfold checkQPNClauseRule at h
  simp only [Bool.and_eq_true, clause_beq_eq_true_iff] at h
  rcases h with ⟨rfl, hm⟩
  cases hv1 : atoms[vEx]? with
  | none => rw [hv1] at hm; simp at hm
  | some a1 =>
    cases hv2 : atoms[vDivQ]? with
    | none => rw [hv1, hv2] at hm; simp at hm
    | some a2 =>
      rw [hv1, hv2] at hm
      match a1, a2, hm with
      | .exactVal p e, .primeDiv q, hm' =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hm'
        rcases hm' with ⟨⟨hp, hq⟩, h0⟩
        have hp' := isPrimeBool_sound hp
        have hq' := isPrimeBool_sound hq
        have hdvd := geomSumMod_zero_dvd_sigma hp' h0
        refine mutex_clause_holds hv1 hv2 fun hex => ?_
        exact qpn_exact_val_sigma_not_dvd h_qpn hp' hq' hex hdvd

end UALBF.Certificate.LRATBridge
