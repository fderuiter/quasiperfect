import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `263` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 1 leaves).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl` (zero `sorry`, zero `native_decide`). -/

namespace UALBF.QPN.SmoothnessStraddle.Smoothness107Cert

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

def shard263State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [23, 17, 13, 5, 103],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 5,
    eNum := 2617745,
    eDen := 1723392,
    uNum := 2617745,
    uDen := 1723392,
    lNum := 2372436186443808042313306251489,
    lDen := 1561914671458727703994093140625,
    mask := 178,
    bit := 256 }

noncomputable def shard263Certs : BTree SubsetStraddleCert :=
  (bn 464517920 ⟨[(30, []), (2, []), (4, []), (4, []), (2, []), (4, []), (12, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (8, []), (6, []), (6, []), (2, [])], (sp 12 6 [(cp 5)] st (sp 10 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 17 16 [(cp 31), m8, m8, (cp 31)] (sp 4 16 [m8, m8, (pm 181), (cp 23), m8, m8] st (sp 1 8 [m8, m8] st (sp 18 4 [] (sp 14 10 [(cp 29), (cp 79)] (sp 16 40 [(pm 61), m8, m8, (pm 61), (cp 103), m8, m8, (pm 1381), (pm 701), m8, m8, (pm 311), (cp 23), m8, m8, (cp 53)] (sp 9 12 [m8, (pm 181), m8] st ov) ov) ov) ov))) ov) ov))⟩ be be)

theorem shard263_ok : checkFixedMaxPrimeShard 103 71 13 shard263State shard263Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
