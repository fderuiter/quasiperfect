import Quasiperfect.Kernel.Div15ConfigBCore

/-!
# Zero-Mathlib Pure-Kernel Certificate Shard 0 for `15 ∣ N` Config B (`no17` & `pos0`)

Layer 3 certificate shard with ZERO Mathlib imports.
Proves `no17_full_ok : checkNo17Full = true` and `pos0_full_ok : checkPos0Full = true`.
Zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.Div15ConfigB

open UALBF.QPN.Div15Omega20

theorem no17_p1_ok : checkNo17P1All = true := by decide
theorem no17_p1_cov_ok : checkSpecCovers no17P1Candidates no17P2Specs = true := by decide
theorem no17_p2_specs_ok : checkNo17P2SpecsAll no17P2Specs = true := by decide
theorem no17_p2_cov_ok : checkSpecsCoverTriples no17P2Specs no17Pairs = true := by decide
theorem no17_pairs_ok : checkNo17PairsList no17Pairs = true := by decide

theorem no17_full_ok : checkNo17Full = true := by
  simp [checkNo17Full, no17_p1_ok, no17_p1_cov_ok, no17_p2_specs_ok, no17_p2_cov_ok, no17_pairs_ok]

theorem pos0_q_ok : checkPos0QAll = true := by decide
theorem pos0_q_cov_ok : checkSpecCovers pos0QCandidates pos0P1Specs = true := by decide
theorem pos0_p1_specs_ok : checkPos0P1SpecsAll pos0P1Specs = true := by decide
theorem pos0_p1_cov_ok : checkSpecsCoverTriplesExcept 179 383 pos0P1Specs pos0OtherPairs = true := by decide
theorem pos0_pairs_a_ok : checkPos0PairsList (pos0OtherPairs.take 28) = true := by decide
theorem pos0_pairs_b_ok : checkPos0PairsList (pos0OtherPairs.drop 28) = true := by decide
theorem pos0_ub_179_383_ok : checkP4UpperBound N5_179_383 S5_179_383 53532 = true := by decide
theorem pos0_chunk_15_ok : check179_383_Chunk 15 = true := by decide
theorem pos0_chunk_527_ok : check179_383_Chunk 527 = true := by decide
theorem pos0_chunk_1039_ok : check179_383_Chunk 1039 = true := by decide
theorem pos0_chunk_1551_ok : check179_383_Chunk 1551 = true := by decide
theorem pos0_chunk_2063_ok : check179_383_Chunk 2063 = true := by decide

theorem pos0_full_ok : checkPos0Full = true := by
  simp [checkPos0Full, pos0_q_ok, pos0_q_cov_ok, pos0_p1_specs_ok, pos0_p1_cov_ok,
    pos0_pairs_a_ok, pos0_pairs_b_ok, pos0_ub_179_383_ok,
    pos0_chunk_15_ok, pos0_chunk_527_ok, pos0_chunk_1039_ok, pos0_chunk_1551_ok, pos0_chunk_2063_ok]

end UALBF.QPN.Div15ConfigB
