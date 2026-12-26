import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `12` (`P^+(N) = 101`, `P_2^+(N) >= 67`, 6 leaves).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl` (zero `sorry`, zero `native_decide`). -/

namespace UALBF.QPN.SmoothnessStraddle.Smoothness103Cert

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

def shard12State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
    chosen := [17, 13, 3, 101],
    has3 := true,
    has5 := false,
    v3Fixed4 := true,
    v7Fixed2 := false,
    v17Fixed2 := false,
    count := 4,
    eNum := 66963,
    eDen := 38400,
    uNum := 2700841,
    uDen := 1555200,
    lNum := 6383964752555266496454128763431468138102513281755124537935466060352512214177833,
    lDen := 3676018744340004884348576877380265497458317218540071871744486636669216379914289,
    mask := 49,
    bit := 128 }

noncomputable def shard12Certs : BTree SubsetStraddleCert :=
  (bn 42389897 ⟨[(2, []), (4, []), (12, []), (30, []), (4, []), (2, []), (6, [(pm 5)]), (8, []), (6, []), (4, []), (30, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 36407689 ⟨[(2, []), (2, []), (6, []), (30, []), (10, [(cp 43), (cp 61)]), (4, []), (22, []), (8, []), (6, []), (4, []), (30, [])], (sp 1 12 [(pm 5), (pm 7), (pm 37), (pm 23)] st ov)⟩
  (bn 23406985 ⟨[(4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (12, []), (6, []), (30, []), (22, []), (8, []), (6, []), (4, []), (30, [])], (sp 2 12 [(pm 5), (pm 7), (cp 37), (pm 23)] st ov)⟩ be be)
  (bn 37804425 ⟨[(2, []), (16, [m3, (pm 23), m8, m8]), (4, []), (2, []), (6, [(pm 5)]), (22, []), (8, []), (6, []), (4, []), (30, [])], (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be))
  (bn 126017929 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (4, []), (30, []), (4, []), (2, []), (30, []), (8, []), (6, []), (4, []), (30, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 122048905 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (12, []), (30, []), (2, []), (6, [(pm 5)]), (8, []), (6, []), (4, []), (30, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  be))

theorem shard12_ok : checkFixedMaxPrimeShard 101 67 13 shard12State shard12Certs true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness103Cert
