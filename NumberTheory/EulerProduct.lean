import NumberTheory.EulerProduct.Basic
import NumberTheory.EulerProduct.LogBounds
import NumberTheory.EulerProduct.Mod6Telescoping
import NumberTheory.EulerProduct.Sylvester

/-!
# Pure Euler Product Identities — Re-Export Module

Re-exports the modularized Euler product library in `NumberTheory/EulerProduct/`:
- `NumberTheory.EulerProduct.Basic`: Local prime-power decomposition,
  `totient_ratio_eq_prod_primeFactors`, `totient_ratio_decomp`, and odd Euler product bounds.
- `NumberTheory.EulerProduct.LogBounds`: Pure `Real.log` Euler-factor bounds (cubic and
  Padé series), `log_abundancy_le_sum_log_euler`, and prime-indicator cardinality lemmas.
- `NumberTheory.EulerProduct.Mod6Telescoping`: Mod-6 cubed telescoping Euler product bounds.
- `NumberTheory.EulerProduct.Sylvester`: Sylvester-type partial Euler product extraction
  and abundancy-gap bounds.
-/
