import Quasiperfect.Kernel.Div15ConfigBCore

/-!
# Zero-Mathlib Pure-Kernel Certificate Shard 1 for `15 ∣ N` Config B (`pos1` & `pos23` cover)

Layer 3 certificate shard with ZERO Mathlib imports.
Proves `pos1_full_ok : checkPos1Full = true` and `pos23_cover_ok : checkPos23Cover = true`.
Zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.Div15ConfigB

open UALBF.QPN.Div15Omega20

theorem pos23_p1_ok : checkPos23P1All = true := by decide
theorem pos1_p2_cov_ok : checkSpecCovers p2Candidates pos1QSpecs = true := by decide
theorem pos1_q_pos_ok : checkSpecsPos pos1QSpecs = true := by decide
theorem pos1_q_specs_ok : checkPos1QSpecsAll pos1QSpecs = true := by decide
theorem pos1_q_cov_ok : checkSpecsCoverTriples pos1QSpecs pos1Pairs = true := by decide
theorem pos1_pairs_a_ok : checkPos1PairsList (pos1Pairs.take 24) = true := by decide
theorem pos1_pairs_b_ok : checkPos1PairsList (pos1Pairs.drop 24) = true := by decide

theorem pos1_full_ok : checkPos1Full = true := by
  simp [checkPos1Full, pos23_p1_ok, pos1_p2_cov_ok, pos1_q_pos_ok, pos1_q_specs_ok,
    pos1_q_cov_ok, pos1_pairs_a_ok, pos1_pairs_b_ok]

theorem pos23_p2_cov_ok : checkSpecCovers p2Candidates p3Specs = true := by decide
theorem pos23_p3_pos_ok : checkSpecsPos p3Specs = true := by decide
theorem pos23_p2_specs_ok : checkPos23P2SpecsAll p3Specs = true := by decide
theorem pos23_p3_cov_ok : checkSpecsCoverTriplesExcept 167 449 p3Specs otherPairs = true := by decide
theorem pos23_triples_pos_ok : checkTriplesPos otherPairs = true := by decide
theorem pos23_ub_167_449_ok : checkEulerUB2 N5_167_449 S5_167_449 107960 = true := by decide

theorem pos23_cover_ok : checkPos23Cover = true := by
  simp [checkPos23Cover, pos23_p1_ok, pos23_p2_cov_ok, pos23_p3_pos_ok, pos23_p2_specs_ok,
    pos23_p3_cov_ok, pos23_triples_pos_ok, pos23_ub_167_449_ok]

end UALBF.QPN.Div15ConfigB
