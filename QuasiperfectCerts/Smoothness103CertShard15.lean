import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `15` (`P^+(N) = 101`, `P_2^+(N) >= 67`, 13 leaves).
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

def shard15State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
    chosen := [19, 17, 3, 101],
    has3 := true,
    has5 := false,
    v3Fixed4 := true,
    v7Fixed2 := false,
    v17Fixed2 := true,
    count := 4,
    eNum := 97869,
    eDen := 57600,
    uNum := 71285093,
    uDen := 42136200,
    lNum := 15396607696529639648934464427913498046686165303442623588933866369636637175584425339137,
    lDen := 9100844425110200840665954627229509748635338290327655502031487105269858999402588981529,
    mask := 97,
    bit := 128 }

noncomputable def shard15Certs : BTree SubsetStraddleCert :=
  (bn 60023565 ⟨[(2, []), (4, []), (4, []), (4, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (30, []), (16, []), (2, []), (4, []), (30, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 39381773 ⟨[(2, []), (16, [m3, (pm 23), m8, m8]), (4, []), (6, []), (4, []), (2, []), (30, []), (22, []), (16, []), (2, []), (4, []), (30, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 29776653 ⟨[(4, []), (4, []), (16, [m3, (pm 23), m8, m8]), (12, []), (30, []), (2, []), (6, [(pm 5)]), (22, []), (16, []), (2, []), (4, []), (30, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 15883021 ⟨[(4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (30, []), (2, []), (6, [(pm 5)]), (22, []), (16, []), (2, []), (4, []), (30, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  (bn 33709837 ⟨[(2, []), (30, []), (2, []), (6, [(pm 5)]), (22, []), (4, []), (16, []), (2, []), (4, []), (30, [])], (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be))
  (bn 55338765 ⟨[(2, []), (4, []), (16, [m3, (cp 23), m8, m8]), (6, []), (12, []), (2, []), (30, []), (4, []), (16, []), (2, []), (4, []), (30, [])], (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 43967245 ⟨[(2, []), (4, []), (4, []), (6, []), (12, []), (30, []), (4, []), (2, []), (30, []), (16, []), (2, []), (4, []), (30, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  be))
  (bn 86624013 ⟨[(10, [m3]), (4, []), (2, []), (6, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (4, []), (16, []), (2, []), (4, []), (30, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 69553933 ⟨[(10, [m3]), (2, []), (12, []), (6, []), (2, []), (22, []), (4, []), (16, []), (2, []), (4, []), (30, [])], (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 1 12 [(pm 5), (pm 7), (pm 37), (cp 23)] st ov) ov)⟩
  (bn 66209549 ⟨[(2, []), (4, []), (4, []), (16, [m3, (cp 23), m8, m8]), (2, []), (4, []), (30, []), (2, []), (4, []), (16, []), (2, []), (4, []), (30, [])], (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 4 12 [(pm 5), (pm 7), (pm 37), (cp 23)] st (sp 0 16 [m8, m8, (cp 73), (cp 67), m8, m8] st ov)))⟩ be be)
  (bn 76245773 ⟨[(10, [m3]), (4, []), (6, []), (30, []), (6, []), (2, []), (30, []), (22, []), (16, []), (2, []), (4, []), (30, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be))
  (bn 123626253 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (4, []), (6, []), (12, []), (30, []), (2, []), (30, []), (16, []), (2, []), (4, []), (30, [])], (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 103196429 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (2, []), (12, []), (30, []), (4, []), (30, []), (4, []), (16, []), (2, []), (4, []), (30, [])], (sp 2 12 [(pm 5), (pm 7), (cp 37), (cp 23)] (sp 1 8 [m8, m8] st ov) ov)⟩ be be)
  be)))

theorem shard15_ok : checkFixedMaxPrimeShard 101 67 13 shard15State shard15Certs true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness103Cert
