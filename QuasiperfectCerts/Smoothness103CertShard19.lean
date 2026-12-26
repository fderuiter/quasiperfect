import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `19` (`P^+(N) = 101`, `P_2^+(N) >= 67`, 8 leaves).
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

def shard19State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
    chosen := [19, 3, 101],
    has3 := true,
    has5 := false,
    v3Fixed4 := true,
    v7Fixed2 := false,
    v17Fixed2 := false,
    count := 3,
    eNum := 5757,
    eDen := 3600,
    uNum := 232199,
    uDen := 145800,
    lNum := 50151816601073744784802815726102599500606401639878252732683603809891326304835261691,
    lDen := 31490811159550867960781849921209376292855841835043790664468813513044494807621415161,
    mask := 65,
    bit := 128 }

noncomputable def shard19Certs : BTree SubsetStraddleCert :=
  (bn 91698697 ⟨[(10, [m3]), (4, []), (16, [m3, (cp 23), m8, m8]), (2, []), (4, []), (12, []), (30, []), (6, []), (30, []), (6, [(pm 5)]), (4, []), (16, []), (4, []), (30, [])], (sp 3 12 [(pm 5), (pm 7), (cp 37), (cp 23)] st ov)⟩
  (bn 58681865 ⟨[(2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (6, []), (12, []), (30, []), (6, []), (2, []), (30, []), (22, []), (16, []), (4, []), (30, [])], (sp 9 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 43740681 ⟨[(2, []), (4, []), (4, []), (6, []), (30, []), (6, []), (2, []), (30, []), (22, []), (4, []), (16, []), (4, []), (30, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 32478729 ⟨[(4, []), (4, []), (16, [m3, (cp 23), m8, m8]), (2, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (6, [(pm 5)]), (4, []), (16, []), (4, []), (30, [])], (sp 3 12 [(pm 5), (pm 7), (pm 37), (cp 23)] st ov)⟩ be be)
  be)
  (bn 80344585 ⟨[(10, [m3]), (4, []), (16, [m3, (cp 23), m8, m8]), (6, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (30, []), (6, [(pm 5)]), (4, []), (16, []), (4, []), (30, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be))
  (bn 113434121 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (16, [m3, (cp 23), m8, m8]), (30, []), (4, []), (2, []), (6, [(pm 5)]), (22, []), (4, []), (16, []), (4, []), (30, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 96128521 ⟨[(10, [m3]), (4, []), (4, []), (2, []), (4, []), (6, []), (30, []), (4, []), (2, []), (22, []), (4, []), (16, []), (4, []), (30, [])], (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 3 12 [(pm 5), (pm 7), (pm 37), (cp 23)] st ov))⟩ be be)
  (bn 131906057 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (4, []), (16, [m3, (pm 23), m8, m8]), (4, []), (6, []), (12, []), (4, []), (30, []), (6, [(pm 5)]), (22, []), (16, []), (4, []), (30, [])], (sp 1 16 [m8, m8, (cp 73), (cp 67), m8, m8] st ov)⟩ be be)))

theorem shard19_ok : checkFixedMaxPrimeShard 101 67 13 shard19State shard19Certs true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness103Cert
