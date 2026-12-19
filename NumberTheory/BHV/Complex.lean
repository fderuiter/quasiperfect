import NumberTheory.BHV.Carmichael
import NumberTheory.BHV.DefectiveTable
import NumberTheory.BHV.RankOfApparition

/-!
# Bilu–Hanrot–Voutier (2001) Complex Case (`D < 0`) and Unified Theorem

For complex Lucas sequences (`D = P² - 4Q < 0`), the unconditional proof of the
Bilu–Hanrot–Voutier (2001) theorem for all `n > 30` relies on Baker's linear forms in
two logarithms, effective Thue equation solving, and Chabauty's method on modular curves
(none of which are currently in Mathlib4).

Following the project's strict zero-custom-axiom policy (mirroring `ABCConjectureStatement`
in `NumberTheory/ABCConjecture.lean`):
1. We prove **unconditionally**:
   - `bhv_complex_of_cyclotomic_gt` (`|Φ_n*(P, Q)| > n`, `n ≥ 4, n ≠ 6`),
   - `bhv_complex_of_cyclotomic_gt_rad` (`|Φ_n*(P, Q)| > ∏ p ∈ n.primeFactors, p`, `n ≥ 4, n ≠ 6`),
   - `bhv_complex_of_cyclotomic_gt_maxPrimeFac` (the sharp BHV criterion
     `|Φ_n*(P, Q)| > maxPrimeFac n` for `n > 12`, via rank of apparition and BHV Lemma 2.1 /
     Corollary 2.2 in `NumberTheory/BHV/RankOfApparition.lean`).
2. We state `BHVComplexCyclotomicBound : Prop` as an explicit `Prop` hypothesis (zero
   custom `axiom` declarations) restricted to non-degenerate complex pairs (`Q ≠ 1`,
   equivalently `1 < Q` when `D < 0`), capturing the analytic Baker/Thue/Chabauty lower bound
   `maxPrimeFac n < (lucasCyclotomic n P Q).natAbs` for all `n > 30`.
3. We prove `bhv_complex_primitive_divisor` (parameterized by `BHVComplexCyclotomicBound`)
   and the unified `bhv_general_primitive_divisor` combining Carmichael (1913, unconditional
   for all `D > 0, n > 12`) with the non-degenerate complex case (`D < 0, Q ≠ 1, n > 30`).
4. We include pure-kernel regression lemmas (zero `native_decide`) confirming why both
   `Q ≠ 1` and the sharp `maxPrimeFac n` threshold are necessary:
   - Degenerate `(P, Q, n) = (1, 1, 31)` has `|Φ_31*(1, 1)| = 1`.
   - Non-degenerate `(P, Q, n) = (1, 3, 42)` has `|Φ_42*(1, 3)| = 41 < 42` while
     `maxPrimeFac 42 = 7 < 41`.
-/

namespace NumberTheory.BHV

/-- **Unconditional Complex BHV Size Criterion**: for any coprime complex Lucas pair `(P, Q)`
    with `D = P² - 4Q < 0`, `n ≥ 4`, `n ≠ 6`, if `(lucasCyclotomic n P Q).natAbs > n`, then
    `U_n(P, Q)` has a primitive prime divisor. -/
@[ualbf_core_theorem]
theorem bhv_complex_of_cyclotomic_gt {P Q : ℤ}
    (hcop : IsCoprime P Q) (hD : lucasDisc P Q < 0) {n : ℕ}
    (hn4 : 4 ≤ n) (hn6 : n ≠ 6)
    (hgt : n < (lucasCyclotomic n P Q).natAbs) :
    ∃ q : ℕ, IsPrimitivePrimeDivisor P Q n q :=
  exists_primitive_of_natAbs_lucasCyclotomic_gt hcop (ne_of_lt hD) hn4 hn6 hgt

/-- **Unconditional Complex BHV Radical Criterion**: for any coprime complex Lucas pair `(P, Q)`
    with `D < 0`, `n ≥ 4`, `n ≠ 6`, if `(lucasCyclotomic n P Q).natAbs > ∏ p ∈ n.primeFactors, p`,
    then `U_n(P, Q)` has a primitive prime divisor. -/
@[ualbf_core_theorem]
theorem bhv_complex_of_cyclotomic_gt_rad {P Q : ℤ}
    (hcop : IsCoprime P Q) (hD : lucasDisc P Q < 0) {n : ℕ}
    (hn4 : 4 ≤ n) (hn6 : n ≠ 6)
    (hgt : ∏ p ∈ n.primeFactors, p < (lucasCyclotomic n P Q).natAbs) :
    ∃ q : ℕ, IsPrimitivePrimeDivisor P Q n q :=
  exists_primitive_of_natAbs_lucasCyclotomic_gt_rad hcop (ne_of_lt hD) hn4 hn6 hgt

/-- **Unconditional Complex BHV Sharp `P(n)` Criterion**: for any coprime complex Lucas pair
    `(P, Q)` with `D < 0` and `n > 12`, if `(lucasCyclotomic n P Q).natAbs > maxPrimeFac n`,
    then `U_n(P, Q)` has a primitive prime divisor. -/
@[ualbf_core_theorem]
theorem bhv_complex_of_cyclotomic_gt_maxPrimeFac {P Q : ℤ}
    (hcop : IsCoprime P Q) (hD : lucasDisc P Q < 0) {n : ℕ}
    (hn : 12 < n)
    (hgt : maxPrimeFac n < (lucasCyclotomic n P Q).natAbs) :
    ∃ q : ℕ, IsPrimitivePrimeDivisor P Q n q :=
  exists_primitive_of_natAbs_lucasCyclotomic_gt_maxPrimeFac hcop (ne_of_lt hD) hn hgt

/-- Analytic Baker/Thue/Chabauty cyclotomic lower bound of Bilu–Hanrot–Voutier (2001) for
    non-degenerate complex Lucas pairs (`D < 0`, `Q ≠ 1`, `n > 30`):
    `maxPrimeFac n < (lucasCyclotomic n P Q).natAbs`.
    Stated as an explicit `Prop` hypothesis rather than a custom `axiom`. -/
@[conditional_hypothesis]
def BHVComplexCyclotomicBound : Prop :=
  ∀ (P Q : ℤ) (n : ℕ),
    IsCoprime P Q → P ≠ 0 → Q ≠ 0 → Q ≠ 1 → lucasDisc P Q < 0 → 30 < n →
    maxPrimeFac n < (lucasCyclotomic n P Q).natAbs

/-- **Complex BHV Theorem (`D < 0`, `Q ≠ 1`, `n > 30`)**: assuming `BHVComplexCyclotomicBound`,
    every coprime non-degenerate complex Lucas sequence has a primitive prime divisor for `n > 30`. -/
@[ualbf_conjectural_theorem]
theorem bhv_complex_primitive_divisor (hBHV : BHVComplexCyclotomicBound)
    {P Q : ℤ} (hcop : IsCoprime P Q) (hP : P ≠ 0) (hQ : Q ≠ 0) (hQ1 : Q ≠ 1)
    (hD : lucasDisc P Q < 0) {n : ℕ} (hn : 30 < n) :
    ∃ q : ℕ, IsPrimitivePrimeDivisor P Q n q :=
  bhv_complex_of_cyclotomic_gt_maxPrimeFac hcop hD (by omega)
    (hBHV P Q n hcop hP hQ hQ1 hD hn)

/-- **Unified Bilu–Hanrot–Voutier Theorem (`n > 30`, arbitrary `D ≠ 0`)**:
    Combines unconditional Carmichael (1913) for `D > 0` with `BHVComplexCyclotomicBound`
    for non-degenerate complex pairs (`D < 0 → Q ≠ 1`). -/
@[ualbf_conjectural_theorem]
theorem bhv_general_primitive_divisor (hBHV : BHVComplexCyclotomicBound)
    {P Q : ℤ} (hcop : IsCoprime P Q) (hP : P ≠ 0) (hQ : Q ≠ 0) (hD : lucasDisc P Q ≠ 0)
    (hndeg : lucasDisc P Q < 0 → Q ≠ 1) {n : ℕ} (hn : 30 < n) :
    ∃ q : ℕ, IsPrimitivePrimeDivisor P Q n q := by
  rcases lt_or_gt_of_ne hD with hD_neg | hD_pos
  · exact bhv_complex_primitive_divisor hBHV hcop hP hQ (hndeg hD_neg) hD_neg hn
  · exact carmichael_primitive_divisor hcop hP hQ hD_pos (by omega)

/-! ### Pure-Kernel Regression Lemmas for Counterexamples `(1, 1, 31)` and `(1, 3, 42)` -/

/-- Pure-kernel evaluation of the degenerate complex triple `(P, Q, n) = (1, 1, 31)`:
    `(lucasCyclotomic 31 1 1).natAbs = 1`, confirming that omitting `Q ≠ 1` makes the
    complex cyclotomic bound false. -/
theorem lucasCyclotomic_31_1_1_natAbs :
    IsCoprime (1 : ℤ) 1 ∧ lucasDisc 1 1 < 0 ∧ (lucasCyclotomic 31 1 1).natAbs = 1 := by
  refine ⟨isCoprime_one_left, by unfold lucasDisc; norm_num, ?_⟩
  have hD : lucasDisc 1 1 ≠ 0 := by unfold lucasDisc; norm_num
  have hprod := prod_lucasCyclotomic_eq_lucasU hD (n := 31) (by decide)
  have hdiv : (31 : ℕ).divisors.erase 1 = {31} := by decide
  rw [hdiv, Finset.prod_singleton] at hprod
  have hU31 : lucasU 1 1 31 = 1 := by
    have hpair := congrArg Prod.fst (lucasUPair_eq 1 1 31)
    have heval : (lucasUPair 1 1 31).1 = 1 := rfl
    linarith
  rw [hprod, hU31]
  rfl

/-- Pure-kernel evaluation of the non-degenerate complex triple `(P, Q, n) = (1, 3, 42)`:
    `(lucasCyclotomic 42 1 3).natAbs = 41 < 42` while `maxPrimeFac 42 = 7 < 41`,
    confirming that `n < |Φ_n*|` fails on non-degenerate complex pairs while the sharp
    BHV criterion `maxPrimeFac n < |Φ_n*|` holds. -/
theorem lucasCyclotomic_42_1_3_natAbs :
    IsCoprime (1 : ℤ) 3 ∧ (3 : ℤ) ≠ 1 ∧ lucasDisc 1 3 < 0 ∧
      (lucasCyclotomic 42 1 3).natAbs = 41 ∧
      (lucasCyclotomic 42 1 3).natAbs < 42 ∧
      maxPrimeFac 42 = 7 ∧
      maxPrimeFac 42 < (lucasCyclotomic 42 1 3).natAbs := by
  have hD : lucasDisc 1 3 ≠ 0 := by unfold lucasDisc; norm_num
  have hprod42 := prod_lucasCyclotomic_eq_lucasU hD (n := 42) (by decide)
  have hprod21 := prod_lucasCyclotomic_eq_lucasU hD (n := 21) (by decide)
  have hprod14 := prod_lucasCyclotomic_eq_lucasU hD (n := 14) (by decide)
  have hprod7 := prod_lucasCyclotomic_eq_lucasU hD (n := 7) (by decide)
  have hprod6 := prod_lucasCyclotomic_eq_lucasU hD (n := 6) (by decide)
  have hprod3 := prod_lucasCyclotomic_eq_lucasU hD (n := 3) (by decide)
  have hprod2 := prod_lucasCyclotomic_eq_lucasU hD (n := 2) (by decide)
  have hd42 : (42 : ℕ).divisors.erase 1 = {2, 3, 6, 7, 14, 21, 42} := by decide
  have hd21 : (21 : ℕ).divisors.erase 1 = {3, 7, 21} := by decide
  have hd14 : (14 : ℕ).divisors.erase 1 = {2, 7, 14} := by decide
  have hd7 : (7 : ℕ).divisors.erase 1 = {7} := by decide
  have hd6 : (6 : ℕ).divisors.erase 1 = {2, 3, 6} := by decide
  have hd3 : (3 : ℕ).divisors.erase 1 = {3} := by decide
  have hd2 : (2 : ℕ).divisors.erase 1 = {2} := by decide
  rw [hd42] at hprod42
  rw [hd21] at hprod21
  rw [hd14] at hprod14
  rw [hd7] at hprod7
  rw [hd6] at hprod6
  rw [hd3] at hprod3
  rw [hd2] at hprod2
  simp only [Finset.prod_insert, Finset.mem_insert, Finset.mem_singleton, Finset.prod_singleton,
    Nat.reduceEqDiff, or_self, not_false_eq_true] at hprod42 hprod21 hprod14 hprod7 hprod6 hprod3 hprod2
  have hmobius :
      lucasU 1 3 42 * lucasU 1 3 7 * lucasU 1 3 3 * lucasU 1 3 2 =
      lucasU 1 3 21 * lucasU 1 3 14 * lucasU 1 3 6 * lucasCyclotomic 42 1 3 := by
    rw [← hprod42, ← hprod21, ← hprod14, ← hprod7, ← hprod6, ← hprod3, ← hprod2]
    ring
  have hU42 : lucasU 1 3 42 =
      lucasU 1 3 22 * lucasU 1 3 21 - 3 * lucasU 1 3 21 * lucasU 1 3 20 := by
    simpa using lucasU_add_succ 1 3 21 20
  have hU22 : lucasU 1 3 22 = (lucasUPair 1 3 21).2 := (congrArg Prod.snd (lucasUPair_eq 1 3 21)).symm
  have hU21 : lucasU 1 3 21 = (lucasUPair 1 3 21).1 := (congrArg Prod.fst (lucasUPair_eq 1 3 21)).symm
  have hU20 : lucasU 1 3 20 = (lucasUPair 1 3 20).1 := (congrArg Prod.fst (lucasUPair_eq 1 3 20)).symm
  have hU14 : lucasU 1 3 14 = (lucasUPair 1 3 14).1 := (congrArg Prod.fst (lucasUPair_eq 1 3 14)).symm
  have hU7 : lucasU 1 3 7 = (lucasUPair 1 3 7).1 := (congrArg Prod.fst (lucasUPair_eq 1 3 7)).symm
  have hU6 : lucasU 1 3 6 = (lucasUPair 1 3 6).1 := (congrArg Prod.fst (lucasUPair_eq 1 3 6)).symm
  have hU3 : lucasU 1 3 3 = (lucasUPair 1 3 3).1 := (congrArg Prod.fst (lucasUPair_eq 1 3 3)).symm
  have hU2 : lucasU 1 3 2 = (lucasUPair 1 3 2).1 := (congrArg Prod.fst (lucasUPair_eq 1 3 2)).symm
  have hv21 : lucasUPair 1 3 21 = (61126, 16951) := rfl
  have hv20 : (lucasUPair 1 3 20).1 = 14725 := rfl
  have hv14 : (lucasUPair 1 3 14).1 = -1079 := rfl
  have hv7 : (lucasUPair 1 3 7).1 = 13 := rfl
  have hv6 : (lucasUPair 1 3 6).1 = 16 := rfl
  have hv3 : (lucasUPair 1 3 3).1 = -2 := rfl
  have hv2 : (lucasUPair 1 3 2).1 = 1 := rfl
  rw [hU42, hU22, hU21, hU20, hU14, hU7, hU6, hU3, hU2,
      hv21, hv20, hv14, hv7, hv6, hv3, hv2] at hmobius
  have hPhi42 : lucasCyclotomic 42 1 3 = -41 := by linarith
  have hnatAbs : (lucasCyclotomic 42 1 3).natAbs = 41 := by rw [hPhi42]; rfl
  have hP42 : maxPrimeFac 42 = 7 := by
    apply maxPrimeFac_eq_of_mem_of_le (by decide) (by decide) (by decide)
    intro p hp hp42
    have hmem : p ∈ (42 : ℕ).divisors := Nat.mem_divisors.mpr ⟨hp42, by decide⟩
    have hdiv42 : (42 : ℕ).divisors = {1, 2, 3, 6, 7, 14, 21, 42} := by decide
    rw [hdiv42] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | omega | exact absurd hp (by decide)
  refine ⟨isCoprime_one_left, by norm_num, by unfold lucasDisc; norm_num,
    hnatAbs, by omega, hP42, by omega⟩

end NumberTheory.BHV
