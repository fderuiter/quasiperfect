import Quasiperfect.Kernel.Div15ConfigBCore
import QuasiperfectCerts.Div15ConfigBCertShard1

/-!
# Zero-Mathlib Pure-Kernel Certificate Shard 3 for `15 ∣ N` Config B (`pos3`)

Layer 3 certificate shard with ZERO Mathlib imports.
Proves `pos3_full_ok : checkPos3Full = true`.
Zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.Div15ConfigB

open UALBF.QPN.Div15Omega20

theorem pos3_pairs_a_ok : checkPos3PairsList (otherPairs.take 23) = true := by decide
theorem pos3_pairs_b_ok : checkPos3PairsList (otherPairs.drop 23) = true := by decide
theorem pos3_chunk_18_ok : checkPos3_167_449_Chunk 18 = true := by decide
theorem pos3_chunk_530_ok : checkPos3_167_449_Chunk 530 = true := by decide
theorem pos3_chunk_1042_ok : checkPos3_167_449_Chunk 1042 = true := by decide
theorem pos3_chunk_1554_ok : checkPos3_167_449_Chunk 1554 = true := by decide
theorem pos3_chunk_2066_ok : checkPos3_167_449_Chunk 2066 = true := by decide
theorem pos3_chunk_2578_ok : checkPos3_167_449_Chunk 2578 = true := by decide
theorem pos3_chunk_3090_ok : checkPos3_167_449_Chunk 3090 = true := by decide
theorem pos3_chunk_3602_ok : checkPos3_167_449_Chunk 3602 = true := by decide
theorem pos3_chunk_4114_ok : checkPos3_167_449_Chunk 4114 = true := by decide

theorem pos3_full_ok : checkPos3Full = true := by
  simp [checkPos3Full, pos23_cover_ok, pos3_pairs_a_ok, pos3_pairs_b_ok,
    pos3_chunk_18_ok, pos3_chunk_530_ok, pos3_chunk_1042_ok, pos3_chunk_1554_ok,
    pos3_chunk_2066_ok, pos3_chunk_2578_ok, pos3_chunk_3090_ok, pos3_chunk_3602_ok,
    pos3_chunk_4114_ok]

end UALBF.QPN.Div15ConfigB
