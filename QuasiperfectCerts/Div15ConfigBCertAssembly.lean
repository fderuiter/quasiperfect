import Quasiperfect.Kernel.Div15ConfigBCore
import QuasiperfectCerts.Div15ConfigBCertShard0
import QuasiperfectCerts.Div15ConfigBCertShard1
import QuasiperfectCerts.Div15ConfigBCertShard2
import QuasiperfectCerts.Div15ConfigBCertShard3

/-!
# Zero-Mathlib Pure-Kernel Certificate Assembly for `15 ∣ N` Config B

Assembles the 4 zero-Mathlib `Div15ConfigB` shards into `div15ConfigB_full_ok`.
Zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.Div15ConfigB

theorem div15ConfigB_full_ok : checkDiv15ConfigB .full = true := by
  simp [checkDiv15ConfigB, no17_full_ok, pos0_full_ok, pos1_full_ok, pos2_full_ok, pos3_full_ok]

end UALBF.QPN.Div15ConfigB
