import Quasiperfect.Kernel.SmoothnessStraddleCore
/-! Auto-generated pure-kernel smoothness-straddle shard `31` (`B = 97`, 21 leaves).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl` (zero `sorry`, zero `native_decide`). -/

namespace UALBF.QPN.SmoothnessStraddle.Smoothness97Cert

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

def shard31State : ShardState :=
  { restPrimes := [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
    chosen := [17, 13, 11, 7, 5],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 5,
    eNum := 85085,
    eDen := 46080,
    uNum := 85085,
    uDen := 46080,
    lNum := 4438884299475228186186665225635187,
    lDen := 2404656821656115193691169911890625,
    mask := 62,
    bit := 64 }

noncomputable def shard31Certs : BTree SubsetStraddleCert :=
  (bn 13009144 ⟨[(4, []), (4, []), (6, []), (12, []), (6, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (sp 5 8 [m8, m8] st ov)⟩
  (bn 6062328 ⟨[(4, []), (2, []), (4, []), (6, []), (6, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (sp 5 8 [m8, m8] st ov)⟩
  (bn 3158264 ⟨[(2, []), (2, []), (2, []), (30, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (sp 4 8 [m8, m8] st ov)⟩
  (bn 1593592 ⟨[(2, []), (4, []), (4, []), (30, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (sp 4 8 [m8, m8] (sp 7 10 [(pm 29), (cp 37)] (sp 8 16 [(pm 31), m8, m8, (cp 71)] (sp 0 12 [(cp 11), (cp 7), (cp 37), (pm 23)] st ov) ov) ov) ov)⟩
  (bn 463096 ⟨[(6, []), (12, []), (30, []), (30, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (sp 4 8 [m8, m8] st ov)⟩ be be)
  be)
  (bn 4850936 ⟨[(4, []), (4, []), (12, []), (22, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (sp 4 8 [m8, m8] st ov)⟩
  (bn 4284664 ⟨[(4, []), (30, []), (4, []), (2, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (sp 4 8 [m8, m8] st ov)⟩ be be)
  be))
  (bn 10125560 ⟨[(4, []), (2, []), (4, []), (12, []), (6, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (sp 5 8 [m8, m8] st (sp 8 10 [(pm 29), (pm 37)] (sp 9 16 [(pm 31), m8, m8, (cp 71)] st ov) ov))⟩
  (bn 8540408 ⟨[(4, []), (12, []), (4, []), (30, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (sp 4 8 [m8, m8] (sp 7 10 [(pm 29), (cp 37)] (sp 8 16 [(pm 31), m8, m8, (cp 11)] st ov) ov) ov)⟩
  (bn 8491256 ⟨[(4, []), (30, []), (6, []), (30, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (sp 4 8 [m8, m8] st ov)⟩ be be)
  be)
  (bn 10552568 ⟨[(4, []), (2, []), (30, []), (22, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (sp 4 8 [m8, m8] st ov)⟩ be be)))
  (bn 22159608 ⟨[(2, []), (4, []), (2, []), (12, []), (2, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (sp 5 8 [m8, m8] st ov)⟩
  (bn 17051896 ⟨[(2, []), (6, []), (2, []), (30, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (sp 4 8 [m8, m8] st (sp 7 10 [(pm 29), (cp 37)] st ov))⟩
  (bn 14950648 ⟨[(4, []), (4, []), (2, []), (6, []), (2, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (sp 5 8 [m8, m8] st (sp 8 10 [(pm 29), (pm 37)] st (sp 9 16 [(pm 31), m8, m8, (cp 11)] st (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 2 16 [m8, m8, (pm 181), (pm 23), m8, m8] st ov)))))⟩
  (bn 13385976 ⟨[(4, []), (4, []), (4, []), (6, []), (4, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (sp 5 8 [m8, m8] st ov)⟩ be be)
  be)
  (bn 20070648 ⟨[(2, []), (2, []), (2, []), (12, []), (4, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (sp 5 8 [m8, m8] st (sp 8 10 [(pm 29), (pm 37)] st ov))⟩
  (bn 17171704 ⟨[(2, []), (6, []), (12, []), (22, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (sp 4 8 [m8, m8] st ov)⟩ be be)
  be))
  (bn 29434104 ⟨[(2, []), (4, []), (4, []), (30, []), (2, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (sp 5 8 [m8, m8] st (sp 8 10 [(pm 29), (pm 37)] st (sp 9 16 [(pm 31), m8, m8, (cp 11)] (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov)))⟩
  (bn 26743032 ⟨[(2, []), (4, []), (2, []), (4, []), (30, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (sp 5 8 [m8, m8] st ov)⟩
  (bn 25199864 ⟨[(2, []), (4, []), (6, []), (22, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (sp 4 8 [m8, m8] st ov)⟩ be be)
  be)
  (bn 29626616 ⟨[(2, []), (4, []), (4, []), (6, []), (30, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (sp 5 8 [m8, m8] (sp 8 10 [(pm 29), (cp 37)] st (sp 9 16 [(pm 31), m8, m8, (cp 11)] st ov)) ov)⟩ be be))))

theorem shard31_ok : checkSmoothnessShard 13 shard31State shard31Certs = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness97Cert
