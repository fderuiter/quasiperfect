import Quasiperfect.Kernel.Div15ConfigFCore
import QuasiperfectCerts.Div15ConfigFCertShard0
import QuasiperfectCerts.Div15ConfigFCertShard1
import QuasiperfectCerts.Div15ConfigFCertShard2
import QuasiperfectCerts.Div15ConfigFCertShard3
import QuasiperfectCerts.Div15ConfigFCertShard4
import QuasiperfectCerts.Div15ConfigFCertShard5
import QuasiperfectCerts.Div15ConfigFCertShard6
import QuasiperfectCerts.Div15ConfigFCertShard7
import QuasiperfectCerts.Div15ConfigFCertShard8
import QuasiperfectCerts.Div15ConfigFCertShard9
import QuasiperfectCerts.Div15ConfigFCertShard10
/-! Pure-kernel assembly of all `Div15ConfigF` certificate shards.
    Zero Mathlib imports; zero `sorry`; zero `native_decide`. -/

namespace UALBF.QPN.Div15ConfigF

theorem div15ConfigF_full_ok : checkDiv15ConfigF .full = true := by
  unfold checkDiv15ConfigF
  rw [configF_no17_cover_ok, configF_no17_q23_ok, configF_no17_q43_ok,
      configF_no17_ge67_ok, configF_q1_cover_ok, configF_p2_cover_ok,
      configF_o0_127_ok, configF_o0_rest_ok, configF_127_ub3_ok,
      configF_o1_127_0_ok, configF_o1_127_1_ok, configF_o1_127_2_ok,
      configF_o1_127_3_ok, configF_o1_rest_ok,
      configF_o2_127_0_ok, configF_o2_127_1_ok, configF_o2_127_2_ok,
      configF_o2_127_3_ok, configF_o2_rest_ok,
      configF_o3_ok, configF_o4_ok, configF_o5_ok]
  rfl

end UALBF.QPN.Div15ConfigF
