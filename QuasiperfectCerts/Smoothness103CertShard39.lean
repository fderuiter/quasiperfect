import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `39` (`P^+(N) = 101`, `P_2^+(N) >= 67`, 7 leaves).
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

def shard39State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
    chosen := [19, 11, 3, 101],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v17Fixed2 := false,
    count := 4,
    eNum := 63327,
    eDen := 36000,
    uNum := 63327,
    uDen := 36000,
    lNum := 16700250646953313311240031736327645958554794292356802327329366353615973126211579300432734120778605414187,
    lDen := 9493729379003752615200035546501162805505458910571604612159095001909792469405651785316085955406302894681,
    mask := 73,
    bit := 128 }

noncomputable def shard39Certs : BTree SubsetStraddleCert :=
  (bn 62530120 ⟨[(2, []), (4, []), (4, []), (2, []), (4, []), (6, []), (30, []), (30, []), (16, []), (16, []), (12, []), (30, [])], (sp 3 12 [(cp 11), (pm 7), (cp 37), (pm 23)] (sp 0 8 [m8, m8] (sp 10 28 [m8, (pm 1871), m8, (pm 13), m8, (cp 11), m8] st ov) ov) ov)⟩
  (bn 4936264 ⟨[(16, [m3, (pm 23), m8, m8]), (6, []), (30, []), (6, []), (2, []), (6, [(cp 11)]), (16, []), (16, []), (12, []), (30, [])], (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 2213448 ⟨[(2, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (4, []), (16, []), (16, []), (12, []), (30, [])], (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be)
  (bn 39215688 ⟨[(2, []), (16, [m3, (pm 23), m8, m8]), (4, []), (12, []), (30, []), (2, []), (30, []), (16, []), (16, []), (12, []), (30, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be))
  (bn 84394568 ⟨[(10, [m3]), (4, []), (12, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (16, []), (16, []), (12, []), (30, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 70500936 ⟨[(10, [m3]), (2, []), (4, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (16, []), (16, []), (12, []), (30, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  (bn 126665288 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (4, []), (6, []), (12, []), (4, []), (2, []), (16, []), (16, []), (12, []), (30, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 1 8 [m8, m8] st ov) ov)⟩ be be)))

theorem shard39_ok : checkFixedMaxPrimeShard 101 67 13 shard39State shard39Certs true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness103Cert
