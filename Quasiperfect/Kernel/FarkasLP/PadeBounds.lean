import NumberTheory.EulerProduct.LogBounds
import Quasiperfect.Kernel.FarkasLP.Core

/-!
# Tight Rational Bounds for `log 2` and `log(p / (p - 1))` (Layer 2 Re-Exports)

Re-exports the Layer 1 Padé-series upper bounds on `Real.log (p / (p - 1))` and
9-digit `Real.log 2` lower bound from `NumberTheory.EulerProduct.LogBounds` into
`UALBF.Certificate.FarkasLP`.
-/

namespace UALBF.Certificate.FarkasLP

export NumberTheory.EulerProduct (log_one_add_div_one_sub_le_pade
  log_euler_factor_le_pade qnum_log_two_lower_tight)

end UALBF.Certificate.FarkasLP
