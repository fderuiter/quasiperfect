import NumberTheory.BHV.Carmichael
import NumberTheory.BHV.DefectiveTable

/-!
# Bilu–Hanrot–Voutier (2001) Complex Case (`D < 0`) and Unified Theorem

For complex Lucas sequences (`D = P² - 4Q < 0`), the unconditional proof of the
Bilu–Hanrot–Voutier (2001) theorem for all `n > 30` relies on Baker's linear forms in
two logarithms, effective Thue equation solving, and Chabauty's method on modular curves
(none of which are currently in Mathlib4).

Following the project's strict zero-custom-axiom policy (mirroring `ABCConjectureStatement`
in `NumberTheory/ABCConjecture.lean`):
1. We prove **unconditionally** (`bhv_complex_of_cyclotomic_gt` and
   `bhv_complex_of_cyclotomic_gt_rad`) that for ANY coprime `(P, Q)` with `D < 0` and
   `n ≥ 4, n ≠ 6`, whenever `|Φ_n*(P, Q)| > n` (or `> ∏ p ∈ n.primeFactors, p`),
   `U_n(P, Q)` has a primitive prime divisor.
2. We state `BHVComplexCyclotomicBound : Prop` as an explicit `Prop` hypothesis (zero
   custom `axiom` declarations) capturing the analytic Baker/Thue/Chabauty lower bound
   `|Φ_n*(P, Q)| > n` for all `D < 0, n > 30`.
3. We prove `bhv_complex_primitive_divisor` (parameterized by `BHVComplexCyclotomicBound`)
   and the unified `bhv_general_primitive_divisor` combining Carmichael (1913, unconditional
   for all `D > 0, n > 12`) with the complex case (`D < 0, n > 30`).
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

/-- Analytic Baker/Thue/Chabauty cyclotomic lower bound of Bilu–Hanrot–Voutier (2001) for
    complex Lucas pairs (`D < 0`, `n > 30`). Stated as an explicit `Prop` hypothesis rather
    than a custom `axiom` (mirroring `ABCConjectureStatement`). -/
@[conditional_hypothesis]
def BHVComplexCyclotomicBound : Prop :=
  ∀ (P Q : ℤ) (n : ℕ),
    IsCoprime P Q → P ≠ 0 → Q ≠ 0 → lucasDisc P Q < 0 → 30 < n →
    n < (lucasCyclotomic n P Q).natAbs

/-- **Complex BHV Theorem (`D < 0`, `n > 30`)**: assuming `BHVComplexCyclotomicBound`, every
    coprime non-degenerate complex Lucas sequence has a primitive prime divisor for `n > 30`. -/
@[ualbf_conjectural_theorem]
theorem bhv_complex_primitive_divisor (hBHV : BHVComplexCyclotomicBound)
    {P Q : ℤ} (hcop : IsCoprime P Q) (hP : P ≠ 0) (hQ : Q ≠ 0) (hD : lucasDisc P Q < 0)
    {n : ℕ} (hn : 30 < n) :
    ∃ q : ℕ, IsPrimitivePrimeDivisor P Q n q :=
  bhv_complex_of_cyclotomic_gt hcop hD (by omega) (by omega) (hBHV P Q n hcop hP hQ hD hn)

/-- **Unified Bilu–Hanrot–Voutier Theorem (`n > 30`, arbitrary `D ≠ 0`)**:
    Combines unconditional Carmichael (1913) for `D > 0` with `BHVComplexCyclotomicBound`
    for `D < 0`. -/
@[ualbf_conjectural_theorem]
theorem bhv_general_primitive_divisor (hBHV : BHVComplexCyclotomicBound)
    {P Q : ℤ} (hcop : IsCoprime P Q) (hP : P ≠ 0) (hQ : Q ≠ 0) (hD : lucasDisc P Q ≠ 0)
    {n : ℕ} (hn : 30 < n) :
    ∃ q : ℕ, IsPrimitivePrimeDivisor P Q n q := by
  rcases lt_or_gt_of_ne hD with hD_neg | hD_pos
  · exact bhv_complex_primitive_divisor hBHV hcop hP hQ hD_neg hn
  · exact carmichael_primitive_divisor hcop hP hQ hD_pos (by omega)

end NumberTheory.BHV
