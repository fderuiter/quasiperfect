import Quasiperfect.Kernel.Div15ConfigCCore
import QuasiperfectCerts.Div15ConfigCCertShard0
import QuasiperfectCerts.Div15ConfigCCertShard1
import QuasiperfectCerts.Div15ConfigCCertShard2
import QuasiperfectCerts.Div15ConfigCCertShard3
import QuasiperfectCerts.Div15ConfigCCertShard4
/-! Pure-kernel assembly of the `Div15ConfigC` certificate shards.
    Zero Mathlib imports; zero `sorry`; zero `native_decide`. -/

namespace UALBF.QPN.Div15ConfigC

theorem div15ConfigC_full_ok : checkDiv15ConfigC .full = true := by
  unfold checkDiv15ConfigC
  rw [configC_no17_cover_ok, configC_no17_list_ok, configC_pos0_cover_ok,
      configC_pos0_0_ok, configC_pos0_1_ok, configC_p2_cover_ok,
      configC_pos1_ok, configC_pos2_head_ok, configC_pos2_tail_ok, configC_pos3_ok]
  rfl

end UALBF.QPN.Div15ConfigC
