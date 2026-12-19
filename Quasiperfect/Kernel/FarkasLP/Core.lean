import NumberTheory.Attributes
import NumberTheory.EulerProduct
import Quasiperfect.Basic
import Quasiperfect.BasicProperties
import Quasiperfect.Kernel.CompressionCore
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

/-!
# Pure-Kernel Farkas-Dual LP Discharging Verifier

Provides a pure-kernel rational Farkas-dual linear programming refutation checker
and soundness theorems connecting nonnegative rational Farkas witnesses to
quasiperfect number (QPN) impossibility.

## Architecture
1. **Exact rational arithmetic (`QNum`)**: integer-numerator / positive-natural-denominator
   rationals with pure-`Init` arithmetic and `Nat.gcd` normalization so `decide` / `rfl`
   checks Farkas certificates directly inside the Lean kernel without `Lean.ofReduceBool`.
2. **Farkas-dual LP soundness (`checkFarkasCert_sound`)**: for any finite system
   `A x ≤ b` with `x ≥ 0`, a nonnegative dual vector `y ≥ 0` satisfying `yᵀ A ≥ 0`
   and `yᵀ b < 0` refutes feasibility over `ℝ`.
3. **QPN discharging bridge (`qpn_farkas_discharging_sound`)**: combines the logarithmic
   Euler-product abundancy inequality `log 2 < ∑_{p ∣ N} log(p/(p-1))`, the cubic
   rational upper bound `log(p/(p-1)) ≤ 1/(p-1) - 1/(2(p-1)^2) + 1/(3(p-1)^3)`,
   cardinality bounds `ω(N) ≤ k`, residue-class exclusions, and cyclotomic exclusion
   edges `x_p + x_q ≤ 1` (`q ∣ σ(p^(2e)) → q ∤ N`).
4. **Proof-compression demonstrations**: single-certificate Farkas refutations for
   `ω(N) ≥ 8`, `ω(N) ≥ 9`, and `ω(N) ≥ 15` verified by pure-kernel `rfl`.
-/

namespace UALBF.Certificate.FarkasLP

open UALBF
open NumberTheory.EulerProduct
open UALBF.QPN.BasicProperties
open Finset

/-! ### Part 1: Pure-Kernel Rational Representation (`QNum`) -/

namespace QNum

/-- Real-valued interpretation of `QNum`. -/
noncomputable def toReal (q : QNum) : ℝ :=
  (q.num : ℝ) / (q.den : ℝ)

private lemma natAbs_dvd_of_gcd (n : Int) (d : Nat) :
    Int.ofNat (Nat.gcd n.natAbs d) ∣ n := by
  have h1 : Nat.gcd n.natAbs d ∣ n.natAbs := Nat.gcd_dvd_left n.natAbs d
  have h2 : (Int.ofNat (Nat.gcd n.natAbs d) : Int) ∣ (Int.ofNat n.natAbs) :=
    Int.ofNat_dvd.mpr h1
  exact dvd_trans h2 (Int.natAbs_dvd_self)

private lemma norm_valid {n : Int} {d : Nat} (hd : 0 < d) :
    (norm n d).valid = true := by
  unfold norm valid
  dsimp only
  have hg_pos : 0 < Nat.gcd n.natAbs d := Nat.gcd_pos_of_pos_right n.natAbs hd
  have hg_ne : Nat.beq (Nat.gcd n.natAbs d) 0 = false :=
    Bool.eq_false_iff.mpr fun h => Nat.ne_of_gt hg_pos (Nat.eq_of_beq_eq_true h)
  rw [hg_ne]
  simp only [Bool.cond_false]
  have hle : Nat.gcd n.natAbs d ≤ d := Nat.le_of_dvd hd (Nat.gcd_dvd_right n.natAbs d)
  have hdiv_pos : 0 < Nat.div d (Nat.gcd n.natAbs d) := Nat.div_pos hle hg_pos
  exact Nat.blt_eq.mpr hdiv_pos

lemma norm_toReal {n : Int} {d : Nat} (hd : 0 < d) :
    (norm n d).toReal = (n : ℝ) / (d : ℝ) := by
  unfold norm toReal
  dsimp only
  have hg_pos : 0 < Nat.gcd n.natAbs d := Nat.gcd_pos_of_pos_right n.natAbs hd
  have hg_ne : Nat.beq (Nat.gcd n.natAbs d) 0 = false :=
    Bool.eq_false_iff.mpr fun h => Nat.ne_of_gt hg_pos (Nat.eq_of_beq_eq_true h)
  rw [hg_ne]
  simp only [Bool.cond_false]
  set g := Nat.gcd n.natAbs d
  have hg_dvd_n : Int.ofNat g ∣ n := natAbs_dvd_of_gcd n d
  have hg_dvd_d : g ∣ d := Nat.gcd_dvd_right n.natAbs d
  have hn_eq : (n / Int.ofNat g) * Int.ofNat g = n := Int.ediv_mul_cancel hg_dvd_n
  have hd_eq : Nat.div d g * g = d := Nat.div_mul_cancel hg_dvd_d
  have hd_real_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
  have hdg_pos : 0 < Nat.div d g := Nat.div_pos (Nat.le_of_dvd hd hg_dvd_d) hg_pos
  have hdg_real_ne : ((Nat.div d g : Nat) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hdg_pos)
  rw [div_eq_div_iff hdg_real_ne hd_real_ne]
  have hn_r : ((n / Int.ofNat g : Int) : ℝ) * (g : ℝ) = (n : ℝ) := by
    exact_mod_cast hn_eq
  have hd_r : ((Nat.div d g : Nat) : ℝ) * (g : ℝ) = (d : ℝ) := by
    exact_mod_cast hd_eq
  calc ((n / Int.ofNat g : Int) : ℝ) * (d : ℝ)
      = ((n / Int.ofNat g : Int) : ℝ) * (((Nat.div d g : Nat) : ℝ) * (g : ℝ)) := by rw [hd_r]
    _ = (((n / Int.ofNat g : Int) : ℝ) * (g : ℝ)) * ((Nat.div d g : Nat) : ℝ) := by ring
    _ = (n : ℝ) * ((Nat.div d g : Nat) : ℝ) := by rw [hn_r]

lemma valid_pos {q : QNum} (h : q.valid = true) : 0 < q.den := by
  unfold valid at h
  exact Nat.blt_eq.mp h

lemma add_valid {a b : QNum} (ha : a.valid = true) (hb : b.valid = true) :
    (add a b).valid = true :=
  norm_valid (Nat.mul_pos (valid_pos ha) (valid_pos hb))

lemma mul_valid {a b : QNum} (ha : a.valid = true) (hb : b.valid = true) :
    (mul a b).valid = true :=
  norm_valid (Nat.mul_pos (valid_pos ha) (valid_pos hb))

lemma add_toReal {a b : QNum} (ha : a.valid = true) (hb : b.valid = true) :
    (add a b).toReal = a.toReal + b.toReal := by
  unfold add
  have ha_pos : 0 < a.den := valid_pos ha
  have hb_pos : 0 < b.den := valid_pos hb
  have hmul_pos : 0 < Nat.mul a.den b.den := Nat.mul_pos ha_pos hb_pos
  rw [norm_toReal hmul_pos]
  unfold toReal
  have ha_ne : (a.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ha_pos)
  have hb_ne : (b.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hb_pos)
  change ((a.num * (b.den : Int) + b.num * (a.den : Int) : Int) : ℝ) / ((a.den * b.den : Nat) : ℝ) =
    (a.num : ℝ) / (a.den : ℝ) + (b.num : ℝ) / (b.den : ℝ)
  push_cast
  field_simp

lemma mul_toReal {a b : QNum} (ha : a.valid = true) (hb : b.valid = true) :
    (mul a b).toReal = a.toReal * b.toReal := by
  unfold mul
  have ha_pos : 0 < a.den := valid_pos ha
  have hb_pos : 0 < b.den := valid_pos hb
  have hmul_pos : 0 < Nat.mul a.den b.den := Nat.mul_pos ha_pos hb_pos
  rw [norm_toReal hmul_pos]
  unfold toReal
  change ((a.num * b.num : Int) : ℝ) / ((a.den * b.den : Nat) : ℝ) =
    (a.num : ℝ) / (a.den : ℝ) * ((b.num : ℝ) / (b.den : ℝ))
  push_cast
  ring

lemma neg_toReal (a : QNum) : (neg a).toReal = -a.toReal := by
  unfold neg toReal
  push_cast
  ring

lemma zero_toReal : zero.toReal = 0 := by
  unfold zero toReal
  simp

lemma one_toReal : one.toReal = 1 := by
  unfold one toReal
  simp

lemma isNonneg_toReal {q : QNum} (h : q.isNonneg = true) : 0 ≤ q.toReal := by
  unfold isNonneg at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  unfold toReal
  exact div_nonneg (by exact_mod_cast h.2) (Nat.cast_nonneg q.den)

lemma isNeg_toReal {q : QNum} (h : q.isNeg = true) : q.toReal < 0 := by
  unfold isNeg at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  unfold toReal
  exact div_neg_of_neg_of_pos (by exact_mod_cast h.2) (Nat.cast_pos.mpr (valid_pos h.1))

end QNum

/-! ### Part 2: Pure-Kernel Soundness of `checkFarkasCert` -/

/-- Dot product `∑_{k} cs[k] * x (idx + k)` over `ℝ`. -/
noncomputable def dotRealFrom (idx : Nat) : List QNum → (Nat → ℝ) → ℝ
  | [], _ => 0
  | c :: cs, x => c.toReal * x idx + dotRealFrom (idx + 1) cs x

/-- Dot product `∑_j cs[j] * x j` over `ℝ`. -/
noncomputable def dotReal (cs : List QNum) (x : Nat → ℝ) : ℝ :=
  dotRealFrom 0 cs x

/-- A point `x : Nat → ℝ` satisfies constraint `c` iff `dotReal c.coeffs x ≤ c.rhs.toReal`. -/
def ConstraintSatisfied (c : LinearConstraint) (x : Nat → ℝ) : Prop :=
  dotReal c.coeffs x ≤ c.rhs.toReal

private lemma coeffAt_valid {cs : List QNum} (hcs : allValidQ cs = true) (j : Nat) :
    (coeffAt cs j).valid = true := by
  induction cs generalizing j with
  | nil =>
    unfold coeffAt QNum.zero QNum.valid
    rfl
  | cons c cs ih =>
    unfold allValidQ at hcs
    simp only [Bool.and_eq_true] at hcs
    cases j with
    | zero =>
      unfold coeffAt
      simpa using hcs.1
    | succ j' =>
      unfold coeffAt
      exact ih hcs.2 j'

private lemma dualCol_valid {cs : List LinearConstraint} {ys : List QNum} {n : Nat}
    (hcs : allValidConstraints n cs = true) (hys : allNonnegQ ys = true) (j : Nat) :
    (dualCol cs ys j).valid = true := by
  induction cs generalizing ys with
  | nil =>
    unfold dualCol QNum.zero QNum.valid
    rfl
  | cons c cs ih =>
    cases ys with
    | nil =>
      unfold dualCol QNum.zero QNum.valid
      rfl
    | cons y ys =>
      unfold allValidConstraints at hcs
      unfold allNonnegQ at hys
      simp only [Bool.and_eq_true] at hcs hys
      have hy_val : y.valid = true := by
        unfold QNum.isNonneg at hys
        exact (Bool.and_eq_true _ _).mp hys.1 |>.1
      unfold dualCol
      exact QNum.add_valid (QNum.mul_valid hy_val (coeffAt_valid hcs.1.1.2 j)) (ih hcs.2 hys.2)

private lemma dualRhs_valid {cs : List LinearConstraint} {ys : List QNum} {n : Nat}
    (hcs : allValidConstraints n cs = true) (hys : allNonnegQ ys = true) :
    (dualRhs cs ys).valid = true := by
  induction cs generalizing ys with
  | nil =>
    unfold dualRhs QNum.zero QNum.valid
    rfl
  | cons c cs ih =>
    cases ys with
    | nil =>
      unfold dualRhs QNum.zero QNum.valid
      rfl
    | cons y ys =>
      unfold allValidConstraints at hcs
      unfold allNonnegQ at hys
      simp only [Bool.and_eq_true] at hcs hys
      have hy_val : y.valid = true := by
        unfold QNum.isNonneg at hys
        exact (Bool.and_eq_true _ _).mp hys.1 |>.1
      unfold dualRhs
      exact QNum.add_valid (QNum.mul_valid hy_val hcs.1.2) (ih hcs.2 hys.2)

private lemma dotRealFrom_eq_sum (cs : List QNum) (x : Nat → ℝ) (idx n : Nat)
    (hlen : cs.length ≤ n) :
    dotRealFrom idx cs x =
      ∑ j ∈ Finset.range n, (coeffAt cs j).toReal * x (idx + j) := by
  induction cs generalizing idx n with
  | nil =>
    simp only [dotRealFrom]
    symm
    apply Finset.sum_eq_zero
    intro j _
    unfold coeffAt
    simp [QNum.zero_toReal]
  | cons c cs ih =>
    cases n with
    | zero => simp at hlen
    | succ n' =>
      have hlen' : cs.length ≤ n' := by simpa using hlen
      rw [dotRealFrom, Finset.sum_range_succ']
      have h0 : (coeffAt (c :: cs) 0).toReal * x (idx + 0) = c.toReal * x idx := by
        simp [coeffAt]
      rw [h0, add_comm]
      congr 1
      rw [ih (idx + 1) n' hlen']
      apply Finset.sum_congr rfl
      intro j _
      have hidx : idx + (j + 1) = idx + 1 + j := by omega
      simp [coeffAt, hidx]

lemma dotReal_eq_sum (cs : List QNum) (x : Nat → ℝ) (n : Nat) (hlen : cs.length ≤ n) :
    dotReal cs x = ∑ j ∈ Finset.range n, (coeffAt cs j).toReal * x j := by
  unfold dotReal
  simpa using dotRealFrom_eq_sum cs x 0 n hlen

private lemma dualCol_sum_eq {cs : List LinearConstraint} {ys : List QNum} {n : Nat}
    (hlen : cs.length = ys.length)
    (hcs : allValidConstraints n cs = true)
    (hys : allNonnegQ ys = true)
    (x : Nat → ℝ) :
    ∑ j ∈ Finset.range n, (dualCol cs ys j).toReal * x j =
      (List.zipWith (fun c y => y.toReal * dotReal c.coeffs x) cs ys).sum := by
  induction cs generalizing ys with
  | nil =>
    cases ys with
    | nil =>
      simp [dualCol, QNum.zero_toReal]
    | cons _ _ => simp at hlen
  | cons c cs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hlen' : cs.length = ys.length := by simpa using hlen
      unfold allValidConstraints at hcs
      unfold allNonnegQ at hys
      simp only [Bool.and_eq_true] at hcs hys
      have hy_val : y.valid = true := by
        unfold QNum.isNonneg at hys
        exact (Bool.and_eq_true _ _).mp hys.1 |>.1
      have hc_len : c.coeffs.length ≤ n := Nat.ble_eq.mp hcs.1.1.1
      have h_step : ∀ j ∈ Finset.range n,
          (dualCol (c :: cs) (y :: ys) j).toReal * x j =
            y.toReal * ((coeffAt c.coeffs j).toReal * x j) +
              (dualCol cs ys j).toReal * x j := by
        intro j _
        rw [dualCol]
        rw [QNum.add_toReal (QNum.mul_valid hy_val (coeffAt_valid hcs.1.1.2 j))
          (dualCol_valid hcs.2 hys.2 j)]
        rw [QNum.mul_toReal hy_val (coeffAt_valid hcs.1.1.2 j)]
        ring
      rw [Finset.sum_congr rfl h_step, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [← dotReal_eq_sum c.coeffs x n hc_len]
      rw [ih hlen' hcs.2 hys.2]
      simp

private lemma dualRhs_ge_lhs {cs : List LinearConstraint} {ys : List QNum} {n : Nat}
    (hlen : cs.length = ys.length)
    (hcs : allValidConstraints n cs = true)
    (hys : allNonnegQ ys = true)
    (x : Nat → ℝ)
    (hsat : ∀ c ∈ cs, ConstraintSatisfied c x) :
    (List.zipWith (fun c y => y.toReal * dotReal c.coeffs x) cs ys).sum ≤
      (dualRhs cs ys).toReal := by
  induction cs generalizing ys with
  | nil =>
    cases ys with
    | nil =>
      simp [dualRhs, QNum.zero_toReal]
    | cons _ _ => simp at hlen
  | cons c cs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hlen' : cs.length = ys.length := by simpa using hlen
      unfold allValidConstraints at hcs
      unfold allNonnegQ at hys
      simp only [Bool.and_eq_true] at hcs hys
      have hy_nonneg : 0 ≤ y.toReal := QNum.isNonneg_toReal hys.1
      have hy_val : y.valid = true := by
        unfold QNum.isNonneg at hys
        exact (Bool.and_eq_true _ _).mp hys.1 |>.1
      have hc_sat : dotReal c.coeffs x ≤ c.rhs.toReal := hsat c (List.mem_cons_self ..)
      have hrest : ∀ c' ∈ cs, ConstraintSatisfied c' x :=
        fun c' hc' => hsat c' (List.mem_cons_of_mem c hc')
      have h_ih := ih hlen' hcs.2 hys.2 hrest
      unfold dualRhs
      rw [QNum.add_toReal (QNum.mul_valid hy_val hcs.1.2) (dualRhs_valid hcs.2 hys.2)]
      rw [QNum.mul_toReal hy_val hcs.1.2]
      simp only [List.zipWith_cons_cons, List.sum_cons]
      have hmul : y.toReal * dotReal c.coeffs x ≤ y.toReal * c.rhs.toReal :=
        mul_le_mul_of_nonneg_left hc_sat hy_nonneg
      linarith

private lemma checkDualColsAux_nonneg {cs : List LinearConstraint} {ys : List QNum} {k : Nat}
    (h : checkDualColsAux cs ys k = true) :
    ∀ j < k, 0 ≤ (dualCol cs ys j).toReal := by
  induction k with
  | zero =>
    intro j hj
    omega
  | succ k ih =>
    unfold checkDualColsAux at h
    simp only [Bool.and_eq_true] at h
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
    · exact ih h.2 j hlt
    · exact QNum.isNonneg_toReal h.1

/-- **Pure-Kernel Soundness of Farkas-Dual LP Refutation**:
    If `checkFarkasCert cert = true`, then no nonnegative vector `x : Nat → ℝ`
    can simultaneously satisfy every linear inequality in `cert.constraints`. -/
@[ualbf_core_theorem]
theorem checkFarkasCert_sound (cert : FarkasCert)
    (hcheck : checkFarkasCert cert = true)
    (x : Nat → ℝ)
    (hx_nonneg : ∀ j, 0 ≤ x j)
    (hsat : ∀ c ∈ cert.constraints, ConstraintSatisfied c x) :
    False := by
  unfold checkFarkasCert at hcheck
  simp only [Bool.and_eq_true, Nat.beq_eq] at hcheck
  obtain ⟨⟨⟨⟨hlen, hvalid⟩, hy_nonneg⟩, hcols⟩, hrhs_neg⟩ := hcheck
  have h_sum_nonneg : 0 ≤ ∑ j ∈ Finset.range cert.numVars,
      (dualCol cert.constraints cert.multipliers j).toReal * x j := by
    apply Finset.sum_nonneg
    intro j hj
    have hj_lt : j < cert.numVars := Finset.mem_range.mp hj
    exact mul_nonneg (checkDualColsAux_nonneg hcols j hj_lt) (hx_nonneg j)
  have h_eq := dualCol_sum_eq hlen hvalid hy_nonneg x
  have h_le := dualRhs_ge_lhs hlen hvalid hy_nonneg x hsat
  have h_lt : (dualRhs cert.constraints cert.multipliers).toReal < 0 :=
    QNum.isNeg_toReal hrhs_neg
  linarith


end UALBF.Certificate.FarkasLP
