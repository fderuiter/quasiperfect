import Quasiperfect.Kernel.Div15ConfigBCore
import QuasiperfectCerts.Div15ConfigBCertShard1

/-!
# Zero-Mathlib Pure-Kernel Certificate Shard 2 for `15 ∣ N` Config B (`pos2`)

Layer 3 certificate shard with ZERO Mathlib imports.
Proves `pos2_full_ok : checkPos2Full = true`.
Zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.Div15ConfigB

open UALBF.QPN.Div15Omega20

theorem pos2_pairs_a_ok : checkPos2PairsList (otherPairs.take 23) = true := by decide
theorem pos2_pairs_b_ok : checkPos2PairsList (otherPairs.drop 23) = true := by decide
theorem pos2_chunk_18_ok : checkPos2_167_449_Chunk 18 = true := by decide
theorem pos2_chunk_530_ok : checkPos2_167_449_Chunk 530 = true := by decide
theorem pos2_chunk_1042_ok : checkPos2_167_449_Chunk 1042 = true := by decide
theorem pos2_chunk_1554_ok : checkPos2_167_449_Chunk 1554 = true := by decide
theorem pos2_chunk_2066_ok : checkPos2_167_449_Chunk 2066 = true := by decide
theorem pos2_chunk_2578_ok : checkPos2_167_449_Chunk 2578 = true := by decide
theorem pos2_chunk_3090_ok : checkPos2_167_449_Chunk 3090 = true := by decide
theorem pos2_chunk_3602_ok : checkPos2_167_449_Chunk 3602 = true := by decide
theorem pos2_chunk_4114_ok : checkPos2_167_449_Chunk 4114 = true := by decide

theorem pos2_full_ok : checkPos2Full = true := by
  simp [checkPos2Full, pos23_cover_ok, pos2_pairs_a_ok, pos2_pairs_b_ok,
    pos2_chunk_18_ok, pos2_chunk_530_ok, pos2_chunk_1042_ok, pos2_chunk_1554_ok,
    pos2_chunk_2066_ok, pos2_chunk_2578_ok, pos2_chunk_3090_ok, pos2_chunk_3602_ok,
    pos2_chunk_4114_ok]

end UALBF.QPN.Div15ConfigB
