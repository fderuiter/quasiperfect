import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `32` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 2 leaves).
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

def shard32State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [19, 17, 13, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := true,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 5,
    eNum := 1297491,
    eDen := 705024,
    uNum := 52332137,
    uDen := 28553472,
    lNum := 162275350582530806828642910363459393779172889123,
    lDen := 88540713585421107071059354436941260799859058729,
    mask := 113,
    bit := 256 }

noncomputable def shard32Certs : BTree SubsetStraddleCert :=
  (bn 302417682 ⟨[(30, []), (4, []), (30, []), (6, []), (2, []), (16, []), (10, [(cp 19)]), (6, []), (4, []), (4, [])], (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 17344274 ⟨[(4, []), (12, []), (2, []), (6, [(pm 5)]), (16, []), (10, [(cp 19)]), (6, []), (4, []), (4, [])], (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  be)

theorem shard32_ok : checkFixedMaxPrimeShard 103 71 13 shard32State shard32Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
