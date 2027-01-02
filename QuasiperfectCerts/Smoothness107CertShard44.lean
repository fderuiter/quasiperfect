import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `44` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 11 leaves).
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

def shard44State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [19, 17, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := true,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 4,
    eNum := 99807,
    eDen := 58752,
    uNum := 4025549,
    uDen := 2379456,
    lNum := 31033470289406839230169442164361508172561,
    lDen := 18343529562785912405288743440426430960881,
    mask := 97,
    bit := 256 }

noncomputable def shard44Certs : BTree SubsetStraddleCert :=
  (bn 124315154 ⟨[(2, []), (4, []), (4, []), (2, []), (4, []), (12, []), (2, []), (30, []), (6, [(pm 5)]), (16, []), (10, [(cp 19)]), (4, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 3 12 [(pm 5), (pm 7), (cp 37), (pm 23)] st (sp 0 8 [m8, m8] st ov)))⟩
  (bn 78763538 ⟨[(2, []), (16, [m3, (pm 23), m8, m8]), (4, []), (6, []), (4, []), (2, []), (30, []), (22, []), (16, []), (10, [(cp 19)]), (4, []), (4, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 0 16 [m8, m8, (cp 73), (cp 67), m8, m8] st ov) ov)⟩
  (bn 59553298 ⟨[(4, []), (4, []), (16, [m3, (pm 23), m8, m8]), (12, []), (30, []), (2, []), (6, [(pm 5)]), (22, []), (16, []), (10, [(cp 19)]), (4, []), (4, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 52815378 ⟨[(4, []), (4, []), (4, []), (30, []), (4, []), (2, []), (30, []), (6, [(pm 5)]), (16, []), (10, [(cp 19)]), (4, []), (4, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  be)
  (bn 105240082 ⟨[(2, []), (4, []), (2, []), (30, []), (4, []), (2, []), (30, []), (22, []), (16, []), (10, [(cp 19)]), (4, []), (4, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 87934482 ⟨[(2, []), (4, []), (4, []), (6, []), (12, []), (30, []), (4, []), (2, []), (30, []), (16, []), (10, [(cp 19)]), (4, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  be))
  (bn 213292562 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (16, [m3, (pm 23), m8, m8]), (4, []), (6, []), (30, []), (6, []), (2, []), (22, []), (16, []), (10, [(cp 19)]), (4, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 152491538 ⟨[(10, [m3]), (4, []), (6, []), (30, []), (6, []), (2, []), (30, []), (22, []), (16, []), (10, [(cp 19)]), (4, []), (4, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 137815570 ⟨[(10, [m3]), (4, []), (6, []), (30, []), (6, []), (2, []), (30, []), (6, [(pm 5)]), (16, []), (10, [(cp 19)]), (4, []), (4, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  be)
  (bn 474457618 ⟨[(30, []), (16, [m3, (cp 89), m8, m8]), (2, []), (2, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (6, [(pm 5)]), (16, []), (10, [(cp 19)]), (4, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 234432018 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (6, []), (12, []), (4, []), (6, [(pm 5)]), (16, []), (10, [(cp 19)]), (4, []), (4, [])], (sp 4 12 [(pm 5), (pm 7), (pm 37), (pm 23)] (sp 1 16 [m8, m8, (cp 73), (cp 67), m8, m8] st ov) ov)⟩ be be)
  be)))

theorem shard44_ok : checkFixedMaxPrimeShard 103 71 13 shard44State shard44Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
