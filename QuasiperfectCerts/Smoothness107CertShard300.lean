import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `300` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 1 leaves).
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

def shard300State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [23, 19, 17, 13, 7, 103],
    has3 := false,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := true,
    count := 6,
    eNum := 69632017,
    eDen := 46531584,
    uNum := 1257472307,
    uDen := 840476736,
    lNum := 10302863249216775703024623618504527353394519313,
    lDen := 6886295983957169477111590993335989169457792489,
    mask := 244,
    bit := 256 }

noncomputable def shard300Certs : BTree SubsetStraddleCert :=
  (bn 401604424 ⟨[(30, []), (2, []), (4, []), (4, []), (2, []), (2, []), (4, []), (12, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, []), (10, [(cp 19)]), (2, [])], (sp 13 6 [(pm 5)] st (sp 11 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 5 12 [(pm 5), (cp 7), (cp 37), (cp 23)] (sp 4 16 [m8, m8, (cp 19), (cp 23), m8, m8] (sp 1 16 [m8, m8, (cp 73), (cp 67), m8, m8] st (sp 20 4 [] st ov)) ov) ov) ov))⟩ be be)

theorem shard300_ok : checkFixedMaxPrimeShard 103 71 13 shard300State shard300Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
