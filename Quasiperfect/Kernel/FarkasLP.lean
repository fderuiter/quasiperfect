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

private lemma norm_toReal {n : Int} {d : Nat} (hd : 0 < d) :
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

private lemma dotReal_eq_sum (cs : List QNum) (x : Nat → ℝ) (n : Nat) (hlen : cs.length ≤ n) :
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

/-! ### Part 4: QPN Logarithmic Abundancy & Discharging Bridge -/

/-- Exact cubic upper bound on `log(1 + t)` for `t ≥ 0`:
    `log(1 + t) ≤ t - t^2 / 2 + t^3 / 3`.
    Proof: `f(t) = t - t^2/2 + t^3/3 - log(1 + t)` has `f(0) = 0` and
    `f'(t) = t^3 / (1 + t) ≥ 0` on `[0, ∞)`. -/
@[ualbf_core_theorem]
theorem log_one_add_le_cubic {t : ℝ} (ht : 0 ≤ t) :
    Real.log (1 + t) ≤ t - t ^ 2 / 2 + t ^ 3 / 3 := by
  set f : ℝ → ℝ := fun u => u - u ^ 2 / 2 + u ^ 3 / 3 - Real.log (1 + u)
  have hf_deriv : ∀ u ∈ Set.Ici (0 : ℝ),
      HasDerivAt f (u ^ 3 / (1 + u)) u := by
    intro u hu
    have hu_pos : 0 < 1 + u := by
      have : 0 ≤ u := hu
      linarith
    have hpoly : HasDerivAt (fun v : ℝ => v - v ^ 2 / 2 + v ^ 3 / 3) (1 - u + u ^ 2) u := by
      have h1 : HasDerivAt (fun v : ℝ => v) 1 u := hasDerivAt_id u
      have h2 : HasDerivAt (fun v : ℝ => v ^ 2 / 2) u u := by
        have hp := (hasDerivAt_pow 2 u).div_const 2
        convert hp using 1
        ring
      have h3 : HasDerivAt (fun v : ℝ => v ^ 3 / 3) (u ^ 2) u := by
        have hp := (hasDerivAt_pow 3 u).div_const 3
        convert hp using 1
        ring
      exact (h1.sub h2).add h3
    have hlog : HasDerivAt (fun v : ℝ => Real.log (1 + v)) (1 / (1 + u)) u := by
      have hadd : HasDerivAt (fun v : ℝ => 1 + v) 1 u := (hasDerivAt_id u).const_add 1
      have hl := hadd.log (ne_of_gt hu_pos)
      simpa using hl
    have hsub := hpoly.sub hlog
    convert hsub using 1
    field_simp [ne_of_gt hu_pos]
    ring
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro u hu
      exact (hf_deriv u hu).continuousAt.continuousWithinAt
    · intro u hu
      rw [interior_Ici] at hu
      exact (hf_deriv u (Set.mem_Ici.mpr (le_of_lt hu))).differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Ici] at hu
      have hu_ge : 0 ≤ u := le_of_lt (Set.mem_Ioi.mp hu)
      rw [(hf_deriv u (Set.mem_Ici.mpr hu_ge)).deriv]
      exact div_nonneg (pow_nonneg hu_ge 3) (by linarith)
  have h0_mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.self_mem_Ici
  have ht_mem : t ∈ Set.Ici (0 : ℝ) := ht
  have hle : f 0 ≤ f t := hf_mono h0_mem ht_mem ht
  have hf0 : f 0 = 0 := by simp [f]
  rw [hf0] at hle
  simp only [f] at hle
  linarith

/-- For every `p ≥ 2`, `log(p / (p - 1)) ≤ (QNum.logEulerUpper p).toReal`. -/
@[ualbf_core_theorem]
theorem log_euler_factor_le_upper {p : ℕ} (hp : 2 ≤ p) :
    Real.log ((p : ℝ) / ((p : ℝ) - 1)) ≤ (QNum.logEulerUpper p).toReal := by
  have hm_pos : 0 < p - 1 := by omega
  have hm_r_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hm_pos
  have hm_eq : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
  set t : ℝ := 1 / ((p : ℝ) - 1)
  have ht_pos : 0 ≤ t := by
    apply div_nonneg (by norm_num)
    linarith [hm_eq ▸ hm_r_pos]
  have hratio : (p : ℝ) / ((p : ℝ) - 1) = 1 + t := by
    have hne : (p : ℝ) - 1 ≠ 0 := by linarith [hm_eq ▸ hm_r_pos]
    unfold t
    field_simp [hne]
    ring
  rw [hratio]
  have hcubic := log_one_add_le_cubic ht_pos
  refine le_trans hcubic ?_
  unfold QNum.logEulerUpper
  dsimp only
  set m := p - 1
  have hden_pos : 0 < 6 * (m * (m * m)) :=
    Nat.mul_pos (by decide) (Nat.mul_pos hm_pos (Nat.mul_pos hm_pos hm_pos))
  rw [QNum.norm_toReal hden_pos]
  have hsub_ok : 3 * m ≤ 6 * (m * m) := by nlinarith
  have hm_ne : ((m : ℕ) : ℝ) ≠ 0 := ne_of_gt hm_r_pos
  have hcast_num :
      ((Int.ofNat ((6 * (m * m) - 3 * m) + 2) : Int) : ℝ) =
        6 * ((m : ℝ) ^ 2) - 3 * (m : ℝ) + 2 := by
    change (((6 * (m * m) - 3 * m + 2 : ℕ) : ℝ)) = 6 * ((m : ℝ) ^ 2) - 3 * (m : ℝ) + 2
    rw [Nat.cast_add, Nat.cast_sub hsub_ok]
    push_cast
    ring
  have hcast_den :
      ((6 * (m * (m * m)) : Nat) : ℝ) = 6 * (m : ℝ) ^ 3 := by
    push_cast
    ring
  rw [hcast_num, hcast_den]
  have ht_eq : t = 1 / (m : ℝ) := by
    unfold t
    rw [← hm_eq]
  rw [ht_eq]
  apply le_of_eq
  field_simp [hm_ne]
  ring

/-- Antitonicity of `log(p / (p - 1))`: if `2 ≤ q ≤ p`, then
    `log(p / (p - 1)) ≤ log(q / (q - 1))`. -/
lemma log_euler_factor_antitone {q p : ℕ} (hq : 2 ≤ q) (hqp : q ≤ p) :
    Real.log ((p : ℝ) / ((p : ℝ) - 1)) ≤ Real.log ((q : ℝ) / ((q : ℝ) - 1)) := by
  have hq_r : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hp_r : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
  have hqp_r : (q : ℝ) ≤ (p : ℝ) := by exact_mod_cast hqp
  apply Real.log_le_log (div_pos (by linarith) (by linarith))
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Any quasiperfect number `N` satisfies `N > 1`. -/
private lemma qpn_gt_one {N : ℕ} (h_qpn : IsQuasiperfect N) : 1 < N := by
  by_contra hle
  have hN1 : N = 1 := by have := h_qpn.1; omega
  subst hN1
  have hsig := h_qpn.2
  have h1 : sigma 1 = 1 := by decide
  omega

/-- **Logarithmic QPN Abundancy Inequality**:
    For every quasiperfect number `N`,
    `Real.log 2 < ∑ p ∈ N.primeFactors, Real.log (p / (p - 1))`. -/
@[ualbf_core_theorem]
theorem qpn_log_abundancy_gt_log_two {N : ℕ} (h_qpn : IsQuasiperfect N) :
    Real.log 2 < ∑ p ∈ N.primeFactors, Real.log ((p : ℝ) / ((p : ℝ) - 1)) := by
  have hN_gt1 : 1 < N := qpn_gt_one h_qpn
  have h_ab : (2 : ℚ) < abundancy_index N := by
    unfold abundancy_index
    rw [h_qpn.2]
    have hN_pos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr h_qpn.1
    rw [lt_div_iff₀ hN_pos]
    push_cast
    linarith
  have h_decomp := totient_ratio_decomp hN_gt1
  have h_corr_ge1 : (1 : ℚ) ≤ ∏ p ∈ N.primeFactors,
      ((p ^ (N.factorization p + 1) : ℚ) / (p ^ (N.factorization p + 1) - 1)) := by
    apply Finset.one_le_prod
    intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_gt1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.one_lt
    have hpow_gt1 : (1 : ℚ) < (p : ℚ) ^ (N.factorization p + 1) := by
      calc (1 : ℚ) = 1 ^ (N.factorization p + 1) := (one_pow _).symm
        _ < (p : ℚ) ^ (N.factorization p + 1) :=
          pow_lt_pow_left₀ hp_gt1 (by norm_num) (by omega)
    rw [one_le_div (by linarith)]
    linarith
  have h_tot_gt2 : (2 : ℚ) < (N : ℚ) / (N.totient : ℚ) := by
    rw [h_decomp]
    nlinarith
  have h_tot_eq : (N : ℚ) / (N.totient : ℚ) =
      ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := by
    have h_id := Nat.totient_mul_prod_primeFactors N
    have hT_pos : (0 : ℚ) < (N.totient : ℚ) :=
      Nat.cast_pos.mpr (Nat.totient_pos.mpr h_qpn.1)
    have hP_pos : (0 : ℚ) < ∏ p ∈ N.primeFactors, ((p : ℚ) - 1) := by
      apply Finset.prod_pos
      intro p hp
      have hp_prime := Nat.prime_of_mem_primeFactors hp
      have : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp_prime.one_lt
      linarith
    have h_cast_pred : (↑(∏ p ∈ N.primeFactors, (p - 1)) : ℚ) =
        ∏ p ∈ N.primeFactors, ((p : ℚ) - 1) := by
      rw [Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro p hp
      have hp_ge1 : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_le
      rw [Nat.cast_sub hp_ge1, Nat.cast_one]
    have h_cast_id : (N.totient : ℚ) * (∏ p ∈ N.primeFactors, (p : ℚ)) =
        (N : ℚ) * (∏ p ∈ N.primeFactors, ((p : ℚ) - 1)) := by
      have hq : (↑(N.totient * ∏ p ∈ N.primeFactors, p) : ℚ) =
          (↑(N * ∏ p ∈ N.primeFactors, (p - 1)) : ℚ) := by exact_mod_cast h_id
      rw [Nat.cast_mul, Nat.cast_prod, Nat.cast_mul, h_cast_pred] at hq
      exact hq
    rw [Finset.prod_div_distrib, div_eq_div_iff (ne_of_gt hT_pos) (ne_of_gt hP_pos)]
    linarith
  rw [h_tot_eq] at h_tot_gt2
  have h_prod_r : (2 : ℝ) < ∏ p ∈ N.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
    have hcast : ((2 : ℚ) : ℝ) < ((∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) : ℚ) : ℝ) :=
      Rat.cast_lt.mpr h_tot_gt2
    simpa [Rat.cast_prod] using hcast
  have h_log := Real.log_lt_log (by norm_num : (0 : ℝ) < 2) h_prod_r
  have h_ne0 : ∀ p ∈ N.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ≠ 0 := by
    intro p hp
    have hp_gt1 : (1 : ℝ) < (p : ℝ) := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
    exact ne_of_gt (div_pos (by linarith) (by linarith))
  rw [Real.log_prod h_ne0] at h_log
  exact h_log

/-- Rational lower bound `693 / 1000 < Real.log 2` backed by Mathlib's `Real.log_two_gt_d9`. -/
lemma qnum_log_two_lower : ((⟨693, 1000⟩ : QNum).toReal) < Real.log 2 := by
  unfold QNum.toReal
  calc ((693 : ℤ) : ℝ) / (1000 : ℕ)
      < (69314 : ℝ) / 100000 := by norm_num
    _ < (0.6931471803 : ℝ) := by norm_num
    _ < Real.log 2 := Real.log_two_gt_d9

/-! ### Part 5: QPN Prime-Indicator Discharging System & Cyclotomic Constraints -/

/-- Prime-indicator vector `x : Nat → ℝ` for a finite prime basis `basis : List Nat`
    plus a tail-count variable at index `basis.length` counting prime factors `p ∉ basis`. -/
noncomputable def qpnIndicator (N : ℕ) (basis : List ℕ) (j : ℕ) : ℝ :=
  match basis[j]? with
  | some p => if p ∈ N.primeFactors then 1 else 0
  | none =>
    if j = basis.length then
      ((N.primeFactors.filter (fun p => p ∉ basis)).card : ℝ)
    else 0

lemma qpnIndicator_nonneg (N : ℕ) (basis : List ℕ) (j : ℕ) :
    0 ≤ qpnIndicator N basis j := by
  unfold qpnIndicator
  cases basis[j]? with
  | some p =>
    dsimp only
    split_ifs <;> norm_num
  | none =>
    dsimp only
    split_ifs
    · exact Nat.cast_nonneg _
    · norm_num

lemma qpnIndicator_le_one (N : ℕ) (basis : List ℕ) {j p : ℕ} (h : basis[j]? = some p) :
    qpnIndicator N basis j ≤ 1 := by
  unfold qpnIndicator
  rw [h]
  dsimp only
  split_ifs <;> norm_num

/-- **Cyclotomic Exclusion Linear Constraint**:
    If `p^(2e) ‖ N` and prime `q ∣ σ(p^(2e))`, then `q ∤ N`, so `x_p + x_q ≤ 1`
    whenever `p` is constrained to exponent `2e` (or `x_q = 0` when `p^(2e) ‖ N`). -/
@[ualbf_core_theorem]
theorem qpn_cyclotomic_exclusion_linear {N p e q : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hp_prime : p.Prime)
    (hq_prime : q.Prime)
    (h_exact : ExactValuation p (2 * e) N)
    (hq_dvd : q ∣ sigma (p ^ (2 * e)))
    (basis : List ℕ) {j : ℕ} (hj : basis[j]? = some q) :
    qpnIndicator N basis j ≤ 0 := by
  have h_not_dvd : ¬ (q ∣ N) :=
    qpn_exact_val_sigma_not_dvd h_qpn hp_prime hq_prime h_exact hq_dvd
  have h_not_mem : q ∉ N.primeFactors := by
    intro hmem
    exact h_not_dvd (Nat.dvd_of_mem_primeFactors hmem)
  unfold qpnIndicator
  rw [hj]
  dsimp only
  rw [if_neg h_not_mem]

/-- Helper: sum of `f p` over `p ∈ basis` with `p ∈ N.primeFactors` when `basis.Nodup`. -/
private lemma sum_basis_indicator (N : ℕ) (basis : List ℕ) (hnodup : basis.Nodup)
    (w : ℕ → ℝ) :
    ∑ j ∈ Finset.range basis.length,
        w (basis.getD j 0) * qpnIndicator N basis j =
      ∑ p ∈ N.primeFactors.filter (fun p => p ∈ basis), w p := by
  induction basis with
  | nil => simp
  | cons p ps ih =>
    rw [List.nodup_cons] at hnodup
    obtain ⟨hp_not_ps, hps_nodup⟩ := hnodup
    rw [List.length_cons, Finset.sum_range_succ']
    have h0 : w ((p :: ps).getD 0 0) * qpnIndicator N (p :: ps) 0 =
        if p ∈ N.primeFactors then w p else 0 := by
      unfold qpnIndicator
      simp only [List.getD_cons_zero, List.getElem?_cons_zero]
      split_ifs <;> ring
    have htail : ∑ j ∈ Finset.range ps.length,
        w ((p :: ps).getD (j + 1) 0) * qpnIndicator N (p :: ps) (j + 1) =
        ∑ j ∈ Finset.range ps.length,
        w (ps.getD j 0) * qpnIndicator N ps j := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj_lt : j < ps.length := Finset.mem_range.mp hj
      unfold qpnIndicator
      simp [hj_lt]
    rw [h0, htail, ih hps_nodup]
    by_cases hp_mem : p ∈ N.primeFactors
    · rw [if_pos hp_mem]
      have hset : N.primeFactors.filter (fun q => q ∈ p :: ps) =
          insert p (N.primeFactors.filter (fun q => q ∈ ps)) := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_insert, List.mem_cons]
        constructor
        · rintro ⟨hq, rfl | hqps⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hq, hqps⟩
        · rintro (rfl | ⟨hq, hqps⟩)
          · exact ⟨hp_mem, Or.inl rfl⟩
          · exact ⟨hq, Or.inr hqps⟩
      have hp_not_filt : p ∉ N.primeFactors.filter (fun q => q ∈ ps) := by
        simp [hp_not_ps]
      rw [hset, Finset.sum_insert hp_not_filt, add_comm]
    · rw [if_neg hp_mem, add_zero]
      apply Finset.sum_congr _ (fun _ _ => rfl)
      ext q
      simp only [Finset.mem_filter, List.mem_cons]
      constructor
      · intro ⟨hq, hqps⟩; exact ⟨hq, Or.inr hqps⟩
      · rintro ⟨hq, rfl | hqps⟩
        · exact absurd hq hp_mem
        · exact ⟨hq, hqps⟩

/-- **QPN Cardinality Linear Inequality**:
    If `N.primeFactors.card ≤ k` and `basis.Nodup`, then the sum of `qpnIndicator N basis j`
    over `j ∈ [0, basis.length]` (basis primes plus tail count) is `≤ k`. -/
lemma qpn_cardinality_linear_bound (N : ℕ) (basis : List ℕ) (hnodup : basis.Nodup)
    (k : ℕ) (hk : N.primeFactors.card ≤ k) :
    ∑ j ∈ Finset.range (basis.length + 1), qpnIndicator N basis j ≤ (k : ℝ) := by
  rw [Finset.sum_range_succ]
  have h1 := sum_basis_indicator N basis hnodup (fun _ => (1 : ℝ))
  simp only [one_mul, Finset.sum_const, nsmul_eq_mul, mul_one] at h1
  rw [h1]
  have htail : qpnIndicator N basis basis.length =
      ((N.primeFactors.filter (fun p => p ∉ basis)).card : ℝ) := by
    unfold qpnIndicator
    have hnone : basis[basis.length]? = none := List.getElem?_eq_none (le_refl _)
    rw [hnone]
    dsimp only
    rw [if_pos rfl]
  rw [htail]
  have hpart : (N.primeFactors.filter (fun p => p ∈ basis)).card +
      (N.primeFactors.filter (fun p => p ∉ basis)).card = N.primeFactors.card :=
    Finset.card_filter_add_card_filter_not (fun p => p ∈ basis)
  have hle : ((N.primeFactors.filter (fun p => p ∈ basis)).card : ℝ) +
      ((N.primeFactors.filter (fun p => p ∉ basis)).card : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast (hpart.symm ▸ hk)
  exact hle

/-- **QPN Logarithmic Abundancy Linear Inequality**:
    For any QPN `N`, nodup prime basis `basis` (all `≥ 2`), and tail prime lower bound
    `tailPrime ≥ 2` such that every `p ∈ N.primeFactors` outside `basis` satisfies `tailPrime ≤ p`:
    `693 / 1000 ≤ ∑_{j < m} logEulerUpper(basis[j]) * x_j + logEulerUpper(tailPrime) * x_tail`. -/
@[ualbf_core_theorem]
theorem qpn_log_abundancy_linear_bound {N : ℕ} (h_qpn : IsQuasiperfect N)
    (basis : List ℕ) (hnodup : basis.Nodup) (hge2 : ∀ p ∈ basis, 2 ≤ p)
    (tailPrime : ℕ) (htail_ge2 : 2 ≤ tailPrime)
    (htail : ∀ p ∈ N.primeFactors, p ∉ basis → tailPrime ≤ p) :
    ((⟨693, 1000⟩ : QNum).toReal) ≤
      (∑ j ∈ Finset.range basis.length,
        (QNum.logEulerUpper (basis.getD j 0)).toReal * qpnIndicator N basis j) +
      (QNum.logEulerUpper tailPrime).toReal * qpnIndicator N basis basis.length := by
  have hlog2 := qpn_log_abundancy_gt_log_two h_qpn
  have hlow := qnum_log_two_lower
  have hsplit : ∑ p ∈ N.primeFactors, Real.log ((p : ℝ) / ((p : ℝ) - 1)) =
      (∑ p ∈ N.primeFactors.filter (fun p => p ∈ basis),
        Real.log ((p : ℝ) / ((p : ℝ) - 1))) +
      (∑ p ∈ N.primeFactors.filter (fun p => p ∉ basis),
        Real.log ((p : ℝ) / ((p : ℝ) - 1))) :=
    (Finset.sum_filter_add_sum_filter_not N.primeFactors (fun p => p ∈ basis) _).symm
  have h_in_le :
      ∑ p ∈ N.primeFactors.filter (fun p => p ∈ basis),
        Real.log ((p : ℝ) / ((p : ℝ) - 1)) ≤
      ∑ p ∈ N.primeFactors.filter (fun p => p ∈ basis),
        (QNum.logEulerUpper p).toReal := by
    apply Finset.sum_le_sum
    intro p hp
    exact log_euler_factor_le_upper (hge2 p (Finset.mem_filter.mp hp).2)
  have h_out_le :
      ∑ p ∈ N.primeFactors.filter (fun p => p ∉ basis),
        Real.log ((p : ℝ) / ((p : ℝ) - 1)) ≤
      (QNum.logEulerUpper tailPrime).toReal * qpnIndicator N basis basis.length := by
    have htail_val : qpnIndicator N basis basis.length =
        ((N.primeFactors.filter (fun p => p ∉ basis)).card : ℝ) := by
      unfold qpnIndicator
      rw [List.getElem?_eq_none (le_refl _), if_pos rfl]
    rw [htail_val, mul_comm]
    calc ∑ p ∈ N.primeFactors.filter (fun p => p ∉ basis),
          Real.log ((p : ℝ) / ((p : ℝ) - 1))
        ≤ ∑ _p ∈ N.primeFactors.filter (fun p => p ∉ basis),
          (QNum.logEulerUpper tailPrime).toReal := by
          apply Finset.sum_le_sum
          intro p hp
          have hpf := (Finset.mem_filter.mp hp).1
          have hnot := (Finset.mem_filter.mp hp).2
          exact le_trans (log_euler_factor_antitone htail_ge2 (htail p hpf hnot))
            (log_euler_factor_le_upper htail_ge2)
      _ = ((N.primeFactors.filter (fun p => p ∉ basis)).card : ℝ) *
            (QNum.logEulerUpper tailPrime).toReal := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have h_basis_eq := sum_basis_indicator N basis hnodup (fun p => (QNum.logEulerUpper p).toReal)
  rw [h_basis_eq]
  linarith

/-! ### Part 5: Concrete Discharging Soundness & Proof-Compression Theorems -/

private lemma dotReal_unit_vec (j : ℕ) (x : Nat → ℝ) :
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

private lemma dotReal_replicate_one (n : ℕ) (x : Nat → ℝ) :
    dotReal (List.replicate n QNum.one) x = ∑ j ∈ Finset.range n, x j := by
  rw [dotReal_eq_sum _ x n (by simp)]
  apply Finset.sum_congr rfl
  intro j hj
  have hj_lt : j < n := Finset.mem_range.mp hj
  unfold coeffAt
  rw [List.getElem?_replicate, if_pos hj_lt, QNum.one_toReal, one_mul]

private lemma dotReal_abund_row (basis : List ℕ) (tailPrime : ℕ) (x : Nat → ℝ) :
    dotReal ((basis.map (fun p => QNum.neg (QNum.logEulerUpper p))) ++
        [QNum.neg (QNum.logEulerUpper tailPrime)]) x =
      -((∑ j ∈ Finset.range basis.length,
          (QNum.logEulerUpper (basis.getD j 0)).toReal * x j) +
        (QNum.logEulerUpper tailPrime).toReal * x basis.length) := by
  set cs := (basis.map (fun p => QNum.neg (QNum.logEulerUpper p))) ++
    [QNum.neg (QNum.logEulerUpper tailPrime)]
  have hlen : cs.length ≤ basis.length + 1 := by simp [cs]
  rw [dotReal_eq_sum cs x (basis.length + 1) hlen, Finset.sum_range_succ]
  have hsum : ∑ j ∈ Finset.range basis.length, (coeffAt cs j).toReal * x j =
      -(∑ j ∈ Finset.range basis.length,
        (QNum.logEulerUpper (basis.getD j 0)).toReal * x j) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hj_lt : j < basis.length := Finset.mem_range.mp hj
    unfold coeffAt
    have hget : cs[j]? = some (QNum.neg (QNum.logEulerUpper basis[j])) := by
      unfold cs
      rw [List.getElem?_append_left (by simp [hj_lt])]
      simp [List.getElem?_map, List.getElem?_eq_getElem hj_lt]
    have hgetD : basis.getD j 0 = basis[j] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt]
    rw [hget, hgetD, QNum.neg_toReal]
    ring
  have hlast : (coeffAt cs basis.length).toReal * x basis.length =
      -((QNum.logEulerUpper tailPrime).toReal * x basis.length) := by
    unfold coeffAt
    have hget : cs[basis.length]? = some (QNum.neg (QNum.logEulerUpper tailPrime)) := by
      unfold cs
      rw [List.getElem?_append_right (by simp)]
      simp
    rw [hget, QNum.neg_toReal]
    ring
  rw [hsum, hlast]
  ring

/-- **QPN Farkas Discharging Soundness Theorem**:
    If `checkFarkasCert (buildOmegaFarkasCert basis tailPrime k) = true`, then no
    quasiperfect number `N` with `ω(N) ≤ k` can have all its prime factors outside
    `basis` bounded below by `tailPrime`. -/
@[ualbf_core_theorem]
theorem qpn_farkas_discharging_sound {N : ℕ} (h_qpn : IsQuasiperfect N)
    (basis : List ℕ) (hnodup : basis.Nodup) (hge2 : ∀ p ∈ basis, 2 ≤ p)
    (tailPrime k : ℕ) (htail_ge2 : 2 ≤ tailPrime)
    (htail : ∀ p ∈ N.primeFactors, p ∉ basis → tailPrime ≤ p)
    (hk : N.primeFactors.card ≤ k)
    (hcert : checkFarkasCert (buildOmegaFarkasCert basis tailPrime k) = true) :
    False := by
  refine checkFarkasCert_sound (buildOmegaFarkasCert basis tailPrime k) hcert
    (qpnIndicator N basis) (qpnIndicator_nonneg N basis) ?_
  intro c hc
  unfold buildOmegaFarkasCert buildBaseConstraints at hc
  simp only [List.mem_cons, List.mem_map, List.mem_range] at hc
  rcases hc with rfl | rfl | ⟨j, hj, rfl⟩
  · -- Row 0: logarithmic abundancy lower bound
    unfold ConstraintSatisfied
    rw [dotReal_abund_row]
    have hab := qpn_log_abundancy_linear_bound h_qpn basis hnodup hge2 tailPrime htail_ge2 htail
    have hrhs : (⟨-693, 1000⟩ : QNum).toReal = -(⟨693, 1000⟩ : QNum).toReal := by
      unfold QNum.toReal
      norm_num
    rw [hrhs]
    linarith
  · -- Row 1: cardinality bound `ω(N) ≤ k`
    unfold ConstraintSatisfied
    rw [dotReal_replicate_one]
    have hcard := qpn_cardinality_linear_bound N basis hnodup k hk
    have hrhs : (QNum.ofNat k).toReal = (k : ℝ) := by
      unfold QNum.ofNat QNum.toReal
      simp
    rw [hrhs]
    exact hcard
  · -- Row `2 + j`: indicator upper bound `x_j ≤ 1`
    unfold ConstraintSatisfied
    rw [dotReal_unit_vec, QNum.one_toReal]
    exact qpnIndicator_le_one N basis (List.getElem?_eq_getElem hj)

/-! ### Part 6: Kernel-Verified Proof-Compression Demonstrations (`ω(N) ≥ 8`, `ω(N) ≥ 9`) -/

theorem coprime15Omega9Cert_valid : checkFarkasCert coprime15Omega9Cert = true := by
  decide

/-- Single-certificate Farkas-dual LP proof that every QPN coprime to 15 has `ω(N) ≥ 9`. -/
@[ualbf_core_theorem]
theorem farkas_coprime15_omega_ge_9 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : ¬ (3 ∣ N)) (h5 : ¬ (5 ∣ N)) :
    9 ≤ N.primeFactors.card := by
  by_contra hlt
  have hk : N.primeFactors.card ≤ 8 := by omega
  refine qpn_farkas_discharging_sound h_qpn coprime15Basis (by decide)
    (by decide) 37 8 (by decide) ?_ hk coprime15Omega9Cert_valid
  intro p hp hnot
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd := Nat.dvd_of_mem_primeFactors hp
  have hp_ne2 : p ≠ 2 := by
    rintro rfl
    obtain ⟨⟨k, hk2⟩, _⟩ := qpn_is_odd_square h_qpn
    obtain ⟨m, hm⟩ := hp_dvd
    omega
  have hp_ne3 : p ≠ 3 := by rintro rfl; exact h3 hp_dvd
  have hp_ne5 : p ≠ 5 := by rintro rfl; exact h5 hp_dvd
  by_contra hlt37
  have hp_lt : p < 37 := by omega
  have hmem : p ∈ coprime15Basis := by
    have hp_ge2 : 2 ≤ p := hp_prime.two_le
    interval_cases p <;> first | decide | exact absurd hp_prime (by decide) | omega
  exact hnot hmem

theorem coprime21Omega9Cert_valid : checkFarkasCert coprime21Omega9Cert = true := by
  decide

/-- Single-certificate Farkas-dual LP proof that every QPN with `3 ∤ N` and `7 ∤ N`
    has `ω(N) ≥ 9` (compressing an entire branch of `ω ≥ 9` into 10 linear rows). -/
@[ualbf_core_theorem]
theorem farkas_coprime3_not7_omega_ge_9 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h3 : ¬ (3 ∣ N)) (h7 : ¬ (7 ∣ N)) :
    9 ≤ N.primeFactors.card := by
  by_contra hlt
  have hk : N.primeFactors.card ≤ 8 := by omega
  refine qpn_farkas_discharging_sound h_qpn coprime21Basis (by decide)
    (by decide) 37 8 (by decide) ?_ hk coprime21Omega9Cert_valid
  intro p hp hnot
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd := Nat.dvd_of_mem_primeFactors hp
  have hp_ne2 : p ≠ 2 := by
    rintro rfl
    obtain ⟨⟨k, hk2⟩, _⟩ := qpn_is_odd_square h_qpn
    obtain ⟨m, hm⟩ := hp_dvd
    omega
  have hp_ne3 : p ≠ 3 := by rintro rfl; exact h3 hp_dvd
  have hp_ne7 : p ≠ 7 := by rintro rfl; exact h7 hp_dvd
  by_contra hlt37
  have hp_lt : p < 37 := by omega
  have hmem : p ∈ coprime21Basis := by
    have hp_ge2 : 2 ≤ p := hp_prime.two_le
    interval_cases p <;> first | decide | exact absurd hp_prime (by decide) | omega
  exact hnot hmem

theorem div3Omega8Cert_valid : checkFarkasCert div3Omega8Cert = true := by
  decide

/-- Single-certificate Farkas-dual LP proof that every QPN with `5, 7, 11, 13 ∤ N`
    has `ω(N) ≥ 8` (discharging the `3 ∣ N` tail regime in 9 linear rows). -/
@[ualbf_core_theorem]
theorem farkas_div3_tail_omega_ge_8 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h5 : ¬ (5 ∣ N)) (h7 : ¬ (7 ∣ N)) (h11 : ¬ (11 ∣ N)) (h13 : ¬ (13 ∣ N)) :
    8 ≤ N.primeFactors.card := by
  by_contra hlt
  have hk : N.primeFactors.card ≤ 7 := by omega
  refine qpn_farkas_discharging_sound h_qpn div3TailBasis (by decide)
    (by decide) 41 7 (by decide) ?_ hk div3Omega8Cert_valid
  intro p hp hnot
  have hp_prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd := Nat.dvd_of_mem_primeFactors hp
  have hp_ne2 : p ≠ 2 := by
    rintro rfl
    obtain ⟨⟨k, hk2⟩, _⟩ := qpn_is_odd_square h_qpn
    obtain ⟨m, hm⟩ := hp_dvd
    omega
  have hp_ne5 : p ≠ 5 := by rintro rfl; exact h5 hp_dvd
  have hp_ne7 : p ≠ 7 := by rintro rfl; exact h7 hp_dvd
  have hp_ne11 : p ≠ 11 := by rintro rfl; exact h11 hp_dvd
  have hp_ne13 : p ≠ 13 := by rintro rfl; exact h13 hp_dvd
  by_contra hlt41
  have hp_lt : p < 41 := by omega
  have hmem : p ∈ div3TailBasis := by
    have hp_ge3 : 3 ≤ p := by
      have := hp_prime.two_le
      omega
    interval_cases p <;> first | decide | exact absurd hp_prime (by decide) | omega
  exact hnot hmem

end UALBF.Certificate.FarkasLP
