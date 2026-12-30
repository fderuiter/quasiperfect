import Quasiperfect.Kernel.FarkasLP.LogBounds

/-!
# General Typed Row Soundness for Pure-Kernel QPN Farkas LP Certificates

Proves row-level real-valued soundness for every constructor of `QPNLinearRow`
(abundancy, cardinality, unit bounds, cyclotomic/pairwise prime exclusions, and
Pace Nielsen discharging cuts) and combines them into `qpn_general_farkas_sound`.
-/

namespace UALBF.Certificate.FarkasLP
open UALBF
open NumberTheory.EulerProduct
open UALBF.QPN.BasicProperties
open Finset

/-! ### Part 1: Dot-Product Evaluation Lemmas for Lowered Rows -/

lemma dotReal_unit_vec (j : ℕ) (x : Nat → ℝ) :
    dotReal (List.replicate j QNum.zero ++ [QNum.one]) x = x j := by
  have hlen : (List.replicate j QNum.zero ++ [QNum.one]).length ≤ j + 1 := by simp
  rw [dotReal_eq_sum _ x (j + 1) hlen, Finset.sum_range_succ]
  have hzero : ∑ i ∈ Finset.range j,
      (coeffAt (List.replicate j QNum.zero ++ [QNum.one]) i).toReal * x i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hi_lt : i < j := Finset.mem_range.mp hi
    unfold coeffAt
    have hget : (List.replicate j QNum.zero ++ [QNum.one])[i]? = some QNum.zero := by
      rw [List.getElem?_append_left (by simp [hi_lt])]
      simp [hi_lt]
    rw [hget, QNum.zero_toReal, zero_mul]
  rw [hzero, zero_add]
  unfold coeffAt
  have hget : (List.replicate j QNum.zero ++ [QNum.one])[j]? = some QNum.one := by
    rw [List.getElem?_append_right (by simp)]
    simp
  rw [hget, QNum.one_toReal, one_mul]

lemma dotReal_replicate_one (n : ℕ) (x : Nat → ℝ) :
    dotReal (List.replicate n QNum.one) x = ∑ j ∈ Finset.range n, x j := by
  rw [dotReal_eq_sum _ x n (by simp)]
  apply Finset.sum_congr rfl
  intro j hj
  have hj_lt : j < n := Finset.mem_range.mp hj
  unfold coeffAt
  rw [List.getElem?_replicate, if_pos hj_lt, QNum.one_toReal, one_mul]

lemma dotReal_abund_row (basis : List ℕ) (tailPrime : ℕ) (x : Nat → ℝ) :
    dotReal ((basis.map (fun p => QNum.neg (QNum.logEulerUpperPade p))) ++
        [QNum.neg (QNum.logEulerUpperPade tailPrime)]) x =
      -((∑ j ∈ Finset.range basis.length,
          (QNum.logEulerUpperPade (basis.getD j 0)).toReal * x j) +
        (QNum.logEulerUpperPade tailPrime).toReal * x basis.length) := by
  set cs := (basis.map (fun p => QNum.neg (QNum.logEulerUpperPade p))) ++
    [QNum.neg (QNum.logEulerUpperPade tailPrime)]
  have hlen : cs.length ≤ basis.length + 1 := by simp [cs]
  rw [dotReal_eq_sum cs x (basis.length + 1) hlen, Finset.sum_range_succ]
  have hsum : ∑ j ∈ Finset.range basis.length, (coeffAt cs j).toReal * x j =
      -(∑ j ∈ Finset.range basis.length,
        (QNum.logEulerUpperPade (basis.getD j 0)).toReal * x j) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hj_lt : j < basis.length := Finset.mem_range.mp hj
    unfold coeffAt
    have hget : cs[j]? = some (QNum.neg (QNum.logEulerUpperPade basis[j])) := by
      unfold cs
      rw [List.getElem?_append_left (by simp [hj_lt])]
      simp [List.getElem?_map, List.getElem?_eq_getElem hj_lt]
    have hgetD : basis.getD j 0 = basis[j] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt]
    rw [hget, hgetD, QNum.neg_toReal]
    ring
  have hlast : (coeffAt cs basis.length).toReal * x basis.length =
      -((QNum.logEulerUpperPade tailPrime).toReal * x basis.length) := by
    unfold coeffAt
    have hget : cs[basis.length]? = some (QNum.neg (QNum.logEulerUpperPade tailPrime)) := by
      unfold cs
      rw [List.getElem?_append_right (by simp)]
      simp
    rw [hget, QNum.neg_toReal]
    ring
  rw [hsum, hlast]
  ring

lemma dotReal_pairExclusion (numVars a b : ℕ) (hab : a ≠ b)
    (ha : a < numVars) (hb : b < numVars) (x : Nat → ℝ) :
    dotReal ((List.range numVars).map fun j =>
        if j == a || j == b then QNum.one else QNum.zero) x = x a + x b := by
  set cs := (List.range numVars).map fun j =>
    if j == a || j == b then QNum.one else QNum.zero
  have hlen : cs.length ≤ numVars := by simp [cs]
  rw [dotReal_eq_sum cs x numVars hlen]
  have hterm : ∀ j ∈ Finset.range numVars,
      (coeffAt cs j).toReal * x j = if j = a ∨ j = b then x j else 0 := by
    intro j hj
    have hj_lt : j < numVars := Finset.mem_range.mp hj
    unfold coeffAt
    have hget : cs[j]? = some (if j == a || j == b then QNum.one else QNum.zero) := by
      unfold cs
      simp [List.getElem?_map, List.getElem?_range hj_lt]
    rw [hget]
    by_cases hja : j = a
    · subst hja
      simp [QNum.one_toReal]
    · by_cases hjb : j = b
      · subst hjb
        simp [QNum.one_toReal]
      · have hcond : (j == a || j == b) = false := by
          simp [hja, hjb]
        simp [hcond, hja, hjb, QNum.zero_toReal]
  rw [Finset.sum_congr rfl hterm]
  have hsplit : ∑ j ∈ Finset.range numVars, (if j = a ∨ j = b then x j else 0) =
      ∑ j ∈ (Finset.range numVars).filter (fun j => j = a ∨ j = b), x j := by
    rw [Finset.sum_filter]
  rw [hsplit]
  have hfilt : (Finset.range numVars).filter (fun j => j = a ∨ j = b) = {a, b} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact fun h => h.2
    · rintro (rfl | rfl)
      · exact ⟨ha, Or.inl rfl⟩
      · exact ⟨hb, Or.inr rfl⟩
  rw [hfilt, Finset.sum_pair hab]

/-! ### Part 2: Row-Level QPN Soundness Lemmas -/

/-- Domain justification predicate for each typed `QPNLinearRow` on a quasiperfect number `N`. -/
def QPNRowJustified (N : ℕ) (basis : List ℕ) : QPNLinearRow → Prop
  | .abundancy tailPrime =>
      basis.Nodup ∧ (∀ p ∈ basis, 2 ≤ p) ∧ 2 ≤ tailPrime ∧
        (∀ p ∈ N.primeFactors, p ∉ basis → tailPrime ≤ p)
  | .cardinality k =>
      basis.Nodup ∧ N.primeFactors.card ≤ k
  | .unitBound j =>
      j < basis.length
  | .pairExclusion a b =>
      a ≠ b ∧ ∃ pa pb, basis[a]? = some pa ∧ basis[b]? = some pb ∧ ¬ (pa ∣ N ∧ pb ∣ N)
  | .dischargingCut coeffs rhs =>
      dotReal coeffs (qpnIndicator N basis) ≤ rhs.toReal

/-- Cyclotomic bridge: if every occurrence of `pa ∣ N` forces an exact valuation `pa^(2e) ‖ N`
    with `pb ∣ σ(pa^(2e))`, then `pa` and `pb` cannot both divide `N`. -/
@[ualbf_core_theorem]
theorem qpn_pair_exclusion_of_cyclotomic {N pa pb : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hpa : pa.Prime) (hpb : pb.Prime)
    (hcyc : pa ∣ N → ∃ e : ℕ, ExactValuation pa (2 * e) N ∧ pb ∣ sigma (pa ^ (2 * e))) :
    ¬ (pa ∣ N ∧ pb ∣ N) := by
  rintro ⟨hdvd_a, hdvd_b⟩
  obtain ⟨e, hexact, hpb_sig⟩ := hcyc hdvd_a
  exact qpn_exact_val_sigma_not_dvd h_qpn hpa hpb hexact hpb_sig hdvd_b

/-- Row soundness for `.abundancy tailPrime`. -/
lemma row_sound_abundancy {N : ℕ} (h_qpn : IsQuasiperfect N) (basis : List ℕ) (tailPrime : ℕ)
    (h : QPNRowJustified N basis (.abundancy tailPrime)) :
    ConstraintSatisfied (QPNLinearRow.toLinearConstraint basis (.abundancy tailPrime))
      (qpnIndicator N basis) := by
  obtain ⟨hnodup, hge2, htail_ge2, htail⟩ := h
  unfold ConstraintSatisfied QPNLinearRow.toLinearConstraint
  rw [dotReal_abund_row, QNum.neg_toReal]
  have hab := qpn_log_abundancy_linear_bound h_qpn basis hnodup hge2 tailPrime htail_ge2 htail
  linarith

/-- Row soundness for `.cardinality k`. -/
lemma row_sound_cardinality {N : ℕ} (basis : List ℕ) (k : ℕ)
    (h : QPNRowJustified N basis (.cardinality k)) :
    ConstraintSatisfied (QPNLinearRow.toLinearConstraint basis (.cardinality k))
      (qpnIndicator N basis) := by
  obtain ⟨hnodup, hk⟩ := h
  unfold ConstraintSatisfied QPNLinearRow.toLinearConstraint
  rw [dotReal_replicate_one]
  have hcard := qpn_cardinality_linear_bound N basis hnodup k hk
  have hrhs : (QNum.ofNat k).toReal = (k : ℝ) := by
    unfold QNum.ofNat QNum.toReal
    simp
  rw [hrhs]
  exact hcard

/-- Row soundness for `.unitBound j`. -/
lemma row_sound_unitBound {N : ℕ} (basis : List ℕ) (j : ℕ)
    (h : QPNRowJustified N basis (.unitBound j)) :
    ConstraintSatisfied (QPNLinearRow.toLinearConstraint basis (.unitBound j))
      (qpnIndicator N basis) := by
  unfold ConstraintSatisfied QPNLinearRow.toLinearConstraint
  rw [dotReal_unit_vec, QNum.one_toReal]
  exact qpnIndicator_le_one N basis (List.getElem?_eq_getElem h)

/-- Row soundness for `.pairExclusion a b` (`x_a + x_b ≤ 1`). -/
lemma row_sound_pairExclusion {N : ℕ} (basis : List ℕ) (a b : ℕ)
    (h : QPNRowJustified N basis (.pairExclusion a b)) :
    ConstraintSatisfied (QPNLinearRow.toLinearConstraint basis (.pairExclusion a b))
      (qpnIndicator N basis) := by
  obtain ⟨hab, pa, pb, ha_eq, hb_eq, hnot_both⟩ := h
  have ha_lt : a < basis.length := (List.getElem?_eq_some_iff.mp ha_eq).1
  have hb_lt : b < basis.length := (List.getElem?_eq_some_iff.mp hb_eq).1
  unfold ConstraintSatisfied QPNLinearRow.toLinearConstraint
  rw [dotReal_pairExclusion (basis.length + 1) a b hab (by omega) (by omega), QNum.one_toReal]
  unfold qpnIndicator primeIndicator
  rw [ha_eq, hb_eq]
  dsimp only
  by_cases hpa : pa ∈ N.primeFactors
  · have hpb : pb ∉ N.primeFactors := by
      intro hpb_mem
      exact hnot_both ⟨Nat.dvd_of_mem_primeFactors hpa, Nat.dvd_of_mem_primeFactors hpb_mem⟩
    rw [if_pos hpa, if_neg hpb]
    norm_num
  · rw [if_neg hpa]
    split_ifs <;> norm_num

/-- Row soundness for `.dischargingCut coeffs rhs` (Pace Nielsen discharging cuts). -/
lemma row_sound_dischargingCut {N : ℕ} (basis : List ℕ) (coeffs : List QNum) (rhs : QNum)
    (h : QPNRowJustified N basis (.dischargingCut coeffs rhs)) :
    ConstraintSatisfied (QPNLinearRow.toLinearConstraint basis (.dischargingCut coeffs rhs))
      (qpnIndicator N basis) :=
  h

/-- Dispatch row soundness for any `QPNLinearRow`. -/
lemma qpn_row_sound {N : ℕ} (h_qpn : IsQuasiperfect N) (basis : List ℕ) (r : QPNLinearRow)
    (h : QPNRowJustified N basis r) :
    ConstraintSatisfied (QPNLinearRow.toLinearConstraint basis r) (qpnIndicator N basis) := by
  cases r with
  | abundancy tailPrime => exact row_sound_abundancy h_qpn basis tailPrime h
  | cardinality k => exact row_sound_cardinality basis k h
  | unitBound j => exact row_sound_unitBound basis j h
  | pairExclusion a b => exact row_sound_pairExclusion basis a b h
  | dischargingCut coeffs rhs => exact row_sound_dischargingCut basis coeffs rhs h

/-! ### Part 3: General Pure-Kernel QPN Farkas Soundness Theorem -/

/-- **General QPN Farkas-Dual LP Soundness Theorem**:
    If every typed `QPNLinearRow` in `rows` is justified for a quasiperfect number `N`
    and pure-kernel `checkQPNFarkasCert basis rows multipliers = true`, then `False`. -/
@[ualbf_core_theorem]
theorem qpn_general_farkas_sound {N : ℕ} (h_qpn : IsQuasiperfect N)
    (basis : List ℕ) (rows : List QPNLinearRow) (multipliers : List QNum)
    (hcert : checkQPNFarkasCert basis rows multipliers = true)
    (hrows : ∀ r ∈ rows, QPNRowJustified N basis r) :
    False := by
  refine checkFarkasCert_sound (lowerQPNFarkasCert basis rows multipliers) hcert
    (qpnIndicator N basis) (qpnIndicator_nonneg N basis) ?_
  intro c hc
  unfold lowerQPNFarkasCert at hc
  simp only [List.mem_map] at hc
  obtain ⟨r, hr_mem, rfl⟩ := hc
  exact qpn_row_sound h_qpn basis r (hrows r hr_mem)

end UALBF.Certificate.FarkasLP
