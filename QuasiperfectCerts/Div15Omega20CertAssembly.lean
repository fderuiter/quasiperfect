import Quasiperfect.Kernel.Div15Omega20Core
import QuasiperfectCerts.Div15Omega20CertShard0
import QuasiperfectCerts.Div15Omega20CertShard1
import QuasiperfectCerts.Div15Omega20CertShard2
import QuasiperfectCerts.Div15Omega20CertShard3
import QuasiperfectCerts.Div15Omega20CertShard4
import QuasiperfectCerts.Div15Omega20CertShard5
import QuasiperfectCerts.Div15Omega20CertShard6
import QuasiperfectCerts.Div15Omega20CertShard7
import QuasiperfectCerts.Div15Omega20CertShard8
import QuasiperfectCerts.Div15Omega20CertShard9
import QuasiperfectCerts.Div15Omega20CertShard10
/-! Pure-kernel assembly of all 14 `Div15Omega20` certificate sweeps covering all 47
    surviving `(p_2, p_3)` pairs and 12,581 mod-24 triples. Zero Mathlib imports;
    zero `sorry`; zero `native_decide`. -/

namespace UALBF.QPN.Div15Omega20

/-- Pure-kernel certificate proving `checkDiv15Omega20 .full = true` by assembling
    the 14 sharded `by decide` sweeps without re-evaluating them. -/
theorem div15Omega20_full_ok : checkDiv15Omega20 .full = true := by
  unfold checkDiv15Omega20
  rw [p2_all_valid, p3_specs_all_valid, p3_specs_cover_valid, other_pairs_valid,
      pair_167_449_ub_valid, pair_167_449_chunk0, pair_167_449_chunk1,
      pair_167_449_chunk2, pair_167_449_chunk3, pair_167_449_chunk4,
      pair_167_449_chunk5, pair_167_449_chunk6, pair_167_449_chunk7,
      pair_167_449_chunk8]
  rfl

/-- Pure-kernel assembly of the sharded direct `m = 2` `omegaCeiling` and `cofactorPowDvd`
    frontier pruning checks (`7^42` over `3^4 * 5^6` and `5^12` over `3^4`). -/
theorem div15Omega20_frontier_pruning_ok :
    checkDiv15Omega20 (.omegaCeiling frontier_m2_omegaCeiling_entries 1) = true ∧
    checkDiv15Omega20 (.cofactorPowDvd frontier_cofactorPowDvd_entries 1 0) = true :=
  ⟨frontier_m2_omegaCeiling_valid, frontier_cofactorPowDvd_valid⟩

end UALBF.QPN.Div15Omega20
