import NumberTheory.FarkasLP.Soundness
import Quasiperfect.Kernel.CompressionCore

/-!
# Pure-Kernel Farkas-Dual LP Soundness Re-Exports (Layer 2)

Re-exports the Layer 1 `QNum.toReal` soundness lemmas, `dotReal`,
`ConstraintSatisfied`, and `checkFarkasCert_sound` from
`NumberTheory.FarkasLP.Soundness` into `UALBF.Certificate.FarkasLP`.
-/

namespace UALBF.Certificate.FarkasLP

namespace QNum
export NumberTheory.FarkasLP.QNum (toReal norm_toReal valid_pos add_valid mul_valid
  add_toReal mul_toReal neg_toReal zero_toReal one_toReal isNonneg_toReal isNeg_toReal)
end QNum

export NumberTheory.FarkasLP (dotRealFrom dotReal ConstraintSatisfied dotReal_eq_sum
  checkFarkasCert_sound)

end UALBF.Certificate.FarkasLP
