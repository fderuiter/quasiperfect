import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `48` (`P^+(N) = 101`, `P_2^+(N) >= 67`, 10 leaves).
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

def shard48State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
    chosen := [17, 3, 101],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v17Fixed2 := true,
    count := 3,
    eNum := 5151,
    eDen := 3200,
    uNum := 93021,
    uDen := 57800,
    lNum := 333155514331908963019278579149477073837149920388312062192755507086737,
    lDen := 207011328694482631725465148747799227795699024198355857879969406083449,
    mask := 33,
    bit := 128 }

noncomputable def shard48Certs : BTree SubsetStraddleCert :=
  (bn 113042700 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (2, []), (4, []), (6, []), (12, []), (4, []), (2, []), (30, []), (4, []), (2, []), (12, []), (30, [])], (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 91211020 ⟨[(10, [m3]), (4, []), (16, [m3, (cp 23), m8, m8]), (2, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (4, []), (2, []), (12, []), (30, [])], (sp 9 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 63534348 ⟨[(2, []), (4, []), (4, []), (16, [m3, (cp 23), m8, m8]), (6, []), (6, []), (2, []), (30, []), (6, [(pm 5)]), (4, []), (2, []), (12, []), (30, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 45470988 ⟨[(2, []), (4, []), (2, []), (4, []), (12, []), (10, [(cp 43), (pm 37)]), (4, []), (2, []), (6, [(pm 5)]), (4, []), (2, []), (12, []), (30, [])], (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 2 12 [(pm 5), (pm 7), (pm 37), (cp 23)] st (sp 0 8 [m8, m8] st ov)) ov)⟩ be be)
  be)
  (bn 111392012 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (2, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (30, []), (6, [(pm 5)]), (4, []), (2, []), (12, []), (30, [])], (sp 3 12 [(pm 5), (pm 7), (cp 37), (cp 23)] st (sp 1 8 [m8, m8] st (sp 11 28 [m8, (pm 1871), m8, (pm 13), m8, (pm 8951), m8] (sp 9 10 [(pm 29), (cp 79)] st ov) ov)))⟩
  (bn 98852108 ⟨[(10, [m3]), (4, []), (4, []), (16, [m3, (cp 23), m8, m8]), (2, []), (12, []), (2, []), (6, [(pm 5)]), (22, []), (4, []), (2, []), (12, []), (30, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be)
  be))
  (bn 129099020 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (4, []), (2, []), (4, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (4, []), (2, []), (12, []), (30, [])], (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 4 12 [(pm 5), (pm 7), (cp 37), (cp 23)] st (sp 1 8 [m8, m8] st (sp 12 28 [m8, (pm 1871), m8, (pm 13), m8, (pm 8951), m8] st (sp 10 10 [(pm 29), (cp 79)] st ov)))) ov)⟩
  (bn 124418316 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (6, []), (30, []), (2, []), (30, []), (6, [(pm 5)]), (22, []), (2, []), (12, []), (30, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 4 12 [(pm 5), (pm 7), (cp 37), (pm 23)] st (sp 1 10 [m8, m8, (cp 73)] st ov)))⟩
  (bn 123066636 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (4, []), (12, []), (10, [(cp 43), (pm 37)]), (4, []), (2, []), (6, [(pm 5)]), (22, []), (2, []), (12, []), (30, [])], (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  be)
  (bn 131821836 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (4, []), (16, [m3, (pm 23), m8, m8]), (4, []), (6, []), (30, []), (6, []), (2, []), (30, []), (6, [(pm 5)]), (2, []), (12, []), (30, [])], (sp 9 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)))

theorem shard48_ok : checkFixedMaxPrimeShard 101 67 13 shard48State shard48Certs true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness103Cert
