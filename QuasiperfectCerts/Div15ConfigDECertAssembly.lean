import Quasiperfect.Kernel.Div15ConfigDECore
import QuasiperfectCerts.Div15ConfigDECertShard0
import QuasiperfectCerts.Div15ConfigDECertShard1
import QuasiperfectCerts.Div15ConfigDECertShard2
/-! Pure-kernel assembly of the `Div15ConfigDE` certificate shards for Configs D and E.
    Zero Mathlib imports; zero `sorry`; zero `native_decide`. -/

namespace UALBF.QPN.Div15ConfigDE

theorem div15ConfigD_ok : checkDiv15ConfigDE .configD = true := by
  unfold checkDiv15ConfigDE
  rw [configD_cover_ok, configD_specs_ok]; rfl

theorem div15ConfigE_ok : checkDiv15ConfigDE .configE = true := by
  unfold checkDiv15ConfigDE
  rw [configE_cover_ok, configE_specs0_ok, configE_specs1_ok]; rfl

end UALBF.QPN.Div15ConfigDE
