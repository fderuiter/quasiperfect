import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `267` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 6 leaves).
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

def shard267State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [23, 17, 13, 11, 7, 103],
    has3 := false,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := true,
    v7Fixed4 := false,
    v17Fixed2 := true,
    count := 6,
    eNum := 40313273,
    eDen := 25850880,
    uNum := 5928083733,
    uDen := 3813274080,
    lNum := 14495681187210040010958871654390759977,
    lDen := 9324440727764626675872920524846622041,
    mask := 188,
    bit := 256 }

noncomputable def shard267Certs : BTree SubsetStraddleCert :=
  (bn 444578764 ⟨[(30, []), (2, []), (4, []), (2, []), (4, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (2, []), (22, []), (4, []), (2, []), (6, []), (16, []), (2, []), (2, [])], (sp 11 6 [(cp 11)] st (sp 10 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov))⟩
  (bn 114817996 ⟨[(2, []), (4, []), (2, []), (2, []), (6, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (2, []), (6, []), (16, []), (2, []), (2, [])], (sp 10 6 [(cp 11)] (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 3 12 [(cp 11), (cp 7), (cp 37), (cp 23)] (sp 2 16 [m8, m8, (pm 181), (cp 23), m8, m8] st (sp 0 16 [m8, m8, (cp 73), (cp 11), m8, m8] st (sp 17 18 [(cp 11), (cp 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov))) (sp 2 16 [m8, m8, (pm 181), (cp 23), m8, m8] (sp 0 16 [m8, m8, (cp 73), (cp 11), m8, m8] st (sp 17 18 [(cp 11), (cp 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov)) ov)) ov) ov)⟩
  (bn 100654028 ⟨[(2, []), (4, []), (2, []), (2, []), (4, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (22, []), (4, []), (2, []), (6, []), (16, []), (2, []), (2, [])], (sp 10 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be)
  (bn 435649484 ⟨[(30, []), (2, []), (4, []), (2, []), (2, []), (4, []), (6, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (30, []), (2, []), (22, []), (4, []), (2, []), (6, []), (16, []), (2, []), (2, [])], (sp 11 6 [(cp 11)] st ov)⟩ be be))
  (bn 500038604 ⟨[(30, []), (2, []), (2, []), (4, []), (2, []), (2, []), (12, []), (30, []), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (2, []), (6, []), (16, []), (2, []), (2, [])], (sp 11 6 [(cp 11)] (sp 9 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 5 12 [(cp 11), (cp 7), (cp 37), (cp 23)] (sp 4 16 [m8, m8, (pm 181), (cp 23), m8, m8] (sp 2 16 [m8, m8, (cp 73), (cp 11), m8, m8] (sp 1 8 [m8, m8] st (sp 18 18 [(cp 11), (cp 29), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov)) ov) ov) ov)) ov)⟩
  (bn 463436748 ⟨[(30, []), (2, []), (4, []), (4, []), (2, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (30, []), (2, []), (22, []), (4, []), (2, []), (6, []), (16, []), (2, []), (2, [])], (sp 11 6 [(cp 11)] st ov)⟩ be be)
  be))

theorem shard267_ok : checkFixedMaxPrimeShard 103 71 13 shard267State shard267Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
