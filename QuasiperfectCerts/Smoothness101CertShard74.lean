import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `74` (`P^+(N) = 97`, `P_2^+(N) >= 67`, 3 leaves).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl` (zero `sorry`, zero `native_decide`). -/

namespace UALBF.QPN.SmoothnessStraddle.Smoothness101Cert

open UALBF.QPN.SmoothnessStraddle

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private abbrev m8 := ExpWitness.mod8
private abbrev m3 := ExpWitness.mod3
private abbrev cp := ExpWitness.coprime
private abbrev pm := ExpWitness.primeMod8
private abbrev st := StraddleTree.starve
private abbrev ov := StraddleTree.overflow
private abbrev sp := StraddleTree.split
private abbrev bn := @BTree.node SubsetStraddleCert
private abbrev be : BTree SubsetStraddleCert := BTree.empty

def shard74State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
    chosen := [17, 13, 11, 7, 97],
    has3 := false,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 5,
    eNum := 1650649,
    eDen := 1105920,
    uNum := 1650649,
    uDen := 1105920,
    lNum := 2160691876253698958889797055968139,
    lDen := 1448026626237592822876173932862649,
    mask := 60,
    bit := 128 }

noncomputable def shard74Certs : BTree SubsetStraddleCert :=
  (bn 20954864 ⟨[(2, []), (2, []), (2, []), (4, []), (6, []), (12, []), (30, []), (6, []), (2, []), (30, []), (2, []), (22, []), (4, []), (2, []), (6, []), (16, []), (4, []), (2, [])], (sp 13 8 [m8, m8] (sp 16 10 [(cp 29), (cp 37)] st ov) ov)⟩
  (bn 14663408 ⟨[(4, []), (4, []), (2, []), (4, []), (6, []), (12, []), (30, []), (6, []), (2, []), (30, []), (2, []), (22, []), (4, []), (2, []), (6, []), (16, []), (4, []), (2, [])], (sp 13 8 [m8, m8] st (sp 16 10 [(cp 29), (cp 37)] st (sp 10 6 [(cp 11)] st ov)))⟩ be be)
  (bn 28278512 ⟨[(2, []), (4, []), (2, []), (4, []), (6, []), (12, []), (30, []), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (2, []), (6, []), (16, []), (4, []), (2, [])], (sp 13 8 [m8, m8] (sp 16 10 [(cp 29), (cp 37)] st (sp 10 6 [(cp 11)] st (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 2 16 [m8, m8, (pm 181), (cp 23), m8, m8] (sp 0 16 [m8, m8, (cp 73), (cp 67), m8, m8] (sp 17 8 [m8, m8] st ov) ov) ov) ov))) ov)⟩ be be))

theorem shard74_ok : checkFixedMaxPrimeShard 97 67 11 shard74State shard74Certs = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness101Cert
