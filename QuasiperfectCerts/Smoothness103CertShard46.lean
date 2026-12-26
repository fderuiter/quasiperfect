import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `46` (`P^+(N) = 101`, `P_2^+(N) >= 67`, 14 leaves).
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

def shard46State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
    chosen := [13, 3, 101],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v17Fixed2 := false,
    count := 3,
    eNum := 3939,
    eDen := 2400,
    uNum := 3939,
    uDen := 2400,
    lNum := 5674542378269277653788982147724817741396195215495310979233201417079324113,
    lDen := 3457453787005145388083601069765453435700104537342013287258675602104658769,
    mask := 17,
    bit := 128 }

noncomputable def shard46Certs : BTree SubsetStraddleCert :=
  (bn 74271880 ⟨[(10, [m3]), (16, [m3, (cp 23), m8, m8]), (2, []), (6, []), (12, []), (6, []), (2, []), (22, []), (4, []), (6, []), (12, []), (30, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 2 12 [(pm 5), (pm 7), (pm 37), (cp 23)] (sp 10 36 [m8, (pm 1871), m8, (cp 13), m8, (pm 8951), m8, (cp 59), m8, (cp 13), m8] st (sp 8 10 [(cp 29), (pm 7)] st ov)) ov) ov)⟩
  (bn 47671432 ⟨[(2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (4, []), (12, []), (30, []), (6, []), (2, []), (30, []), (22, []), (6, []), (12, []), (30, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 31771784 ⟨[(4, []), (4, []), (16, [m3, (cp 23), m8, m8]), (2, []), (12, []), (4, []), (2, []), (22, []), (4, []), (6, []), (12, []), (30, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 24433800 ⟨[(4, []), (16, [m3, (cp 23), m8, m8]), (2, []), (4, []), (12, []), (4, []), (2, []), (6, [(pm 5)]), (4, []), (6, []), (12, []), (30, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be)
  (bn 38427784 ⟨[(2, []), (16, [m3, (cp 23), m8, m8]), (6, []), (30, []), (2, []), (6, [(pm 5)]), (22, []), (4, []), (6, []), (12, []), (30, [])], (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be))
  (bn 64741512 ⟨[(2, []), (4, []), (4, []), (16, [m3, (pm 23), m8, m8]), (4, []), (6, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (6, []), (12, []), (30, [])], (sp 9 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 57337992 ⟨[(2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (6, []), (30, []), (4, []), (2, []), (30, []), (22, []), (6, []), (12, []), (30, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 3 12 [(pm 5), (pm 7), (cp 37), (pm 23)] st (sp 0 10 [m8, m8, (cp 73)] st ov)))⟩ be be)
  (bn 70902920 ⟨[(10, [m3]), (2, []), (4, []), (6, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (4, []), (6, []), (12, []), (30, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be)))
  (bn 117886088 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (12, []), (30, []), (4, []), (2, []), (22, []), (4, []), (6, []), (12, []), (30, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 103992456 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (2, []), (4, []), (30, []), (4, []), (2, []), (22, []), (4, []), (6, []), (12, []), (30, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 100059272 ⟨[(10, [m3]), (4, []), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (12, []), (30, []), (4, []), (2, []), (22, []), (6, []), (12, []), (30, [])], (sp 9 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  (bn 107914376 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (16, [m3, (cp 23), m8, m8]), (2, []), (6, []), (12, []), (30, []), (4, []), (30, []), (4, []), (6, []), (12, []), (30, [])], (sp 3 12 [(pm 5), (pm 7), (cp 37), (cp 23)] (sp 1 10 [m8, m8, (cp 73)] (sp 11 36 [m8, (pm 1871), m8, (cp 13), m8, (pm 8951), m8, (cp 59), m8, (cp 13), m8] st ov) ov) ov)⟩ be be))
  (bn 127783048 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (4, []), (4, []), (6, []), (12, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (6, [(pm 5)]), (6, []), (12, []), (30, [])], (sp 9 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 120379528 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (2, []), (6, []), (12, []), (4, []), (2, []), (6, [(pm 5)]), (22, []), (6, []), (12, []), (30, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  be)))

theorem shard46_ok : checkFixedMaxPrimeShard 101 67 13 shard46State shard46Certs true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness103Cert
