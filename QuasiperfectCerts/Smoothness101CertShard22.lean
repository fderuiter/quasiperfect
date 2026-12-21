import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `22` (`P^+(N) = 97`, `P_2^+(N) >= 67`, 25 leaves).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl` (zero `sorry`, zero `native_decide`). -/

namespace UALBF.QPN.SmoothnessStraddle.Smoothness101Cert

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

def shard22State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
    chosen := [7, 3, 97],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 3,
    eNum := 2037,
    eDen := 1152,
    uNum := 2037,
    uDen := 1152,
    lNum := 17682087179226222352990881,
    lDen := 10000485645937116960453201,
    mask := 5,
    bit := 128 }

noncomputable def shard22Certs : BTree SubsetStraddleCert :=
  (bn 13132820 ⟨[(4, []), (4, []), (4, []), (4, []), (2, []), (22, []), (4, []), (12, []), (10, [m3])], (sp 6 10 [(cp 29), m3] st ov)⟩
  (bn 6603796 ⟨[(4, []), (16, [m3, (pm 23), m8, m8]), (6, []), (10, [(cp 43), (cp 61)]), (4, []), (22, []), (4, []), (12, []), (10, [m3])], (sp 6 10 [(cp 29), m3] st ov)⟩
  (bn 4362772 ⟨[(4, []), (12, []), (6, []), (30, []), (4, []), (4, []), (12, []), (10, [m3])], (sp 5 10 [(pm 29), m3] st ov)⟩
  (bn 2934804 ⟨[(16, [m3, (pm 23), m8, m8]), (4, []), (6, []), (10, [(cp 43), (cp 61)]), (4, []), (6, [(pm 5)]), (4, []), (12, []), (10, [m3])], (sp 6 10 [(pm 29), m3] st ov)⟩
  (bn 1525780 ⟨[(2, []), (6, []), (12, []), (30, []), (4, []), (6, [(pm 5)]), (4, []), (12, []), (10, [m3])], (sp 6 10 [(pm 29), m3] st ov)⟩ be be)
  (bn 4279316 ⟨[(4, []), (30, []), (4, []), (6, [(pm 5)]), (22, []), (4, []), (12, []), (10, [m3])], (sp 5 10 [(cp 29), m3] st ov)⟩ be be))
  (bn 6424084 ⟨[(4, []), (16, [m3, (cp 23), m8, m8]), (12, []), (22, []), (4, []), (4, []), (12, []), (10, [m3])], (sp 5 10 [(cp 29), m3] st ov)⟩
  (bn 5310996 ⟨[(4, []), (2, []), (30, []), (6, [(pm 5)]), (4, []), (4, []), (12, []), (10, [m3])], (sp 5 10 [(pm 29), m3] st ov)⟩ be be)
  be))
  (bn 9086996 ⟨[(4, []), (4, []), (12, []), (6, []), (2, []), (6, [(pm 5)]), (4, []), (12, []), (10, [m3])], (sp 6 10 [(pm 29), m3] (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov)⟩
  (bn 8146964 ⟨[(4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (6, []), (4, []), (30, []), (4, []), (12, []), (10, [m3])], (sp 7 10 [(pm 29), m3] st ov)⟩
  (bn 7635476 ⟨[(4, []), (16, [m3, (cp 23), m8, m8]), (2, []), (6, []), (6, []), (4, []), (4, []), (12, []), (10, [m3])], (sp 6 10 [(pm 29), m3] st ov)⟩ be be)
  be)
  (bn 10379284 ⟨[(4, []), (2, []), (4, []), (6, []), (12, []), (4, []), (2, []), (4, []), (12, []), (10, [m3])], (sp 7 10 [(pm 29), m3] st ov)⟩
  (bn 9553940 ⟨[(4, []), (2, []), (30, []), (10, [(cp 43), (pm 37)]), (4, []), (6, [(pm 5)]), (4, []), (12, []), (10, [m3])], (sp 6 10 [(pm 29), m3] st ov)⟩ be be)
  be)))
  (bn 19563028 ⟨[(2, []), (16, [m3, (cp 23), m8, m8]), (4, []), (12, []), (6, []), (4, []), (4, []), (12, []), (16, [m3, (cp 89), m8, m8])], (sp 6 10 [(pm 29), m3] st ov)⟩
  (bn 17418260 ⟨[(2, []), (4, []), (30, []), (10, [(cp 43), (pm 37)]), (4, []), (6, [(pm 5)]), (4, []), (12, []), (16, [m3, (cp 89), m8, m8])], (sp 6 10 [(pm 29), m3] st ov)⟩
  (bn 15093780 ⟨[(4, []), (4, []), (16, [m3, (pm 23), m8, m8]), (6, []), (12, []), (4, []), (30, []), (4, []), (12, []), (10, [m3])], (sp 7 10 [(pm 29), m3] st ov)⟩
  (bn 14164500 ⟨[(4, []), (4, []), (2, []), (4, []), (2, []), (4, []), (4, []), (12, []), (10, [m3])], (sp 6 10 [(pm 29), m3] st ov)⟩ be be)
  (bn 17060372 ⟨[(2, []), (6, []), (4, []), (30, []), (4, []), (4, []), (12, []), (16, [m3, (cp 89), m8, m8])], (sp 5 10 [(pm 29), m3] st ov)⟩ be be))
  (bn 19032084 ⟨[(2, []), (16, [m3, (pm 23), m8, m8]), (12, []), (4, []), (2, []), (6, [(pm 5)]), (4, []), (12, []), (16, [m3, (cp 89), m8, m8])], (sp 6 10 [(pm 29), m3] st ov)⟩
  (bn 18333716 ⟨[(2, []), (2, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 61)]), (4, []), (4, []), (12, []), (16, [m3, (cp 89), m8, m8])], (sp 7 10 [(pm 29), m3] st ov)⟩ be be)
  be))
  (bn 22154260 ⟨[(2, []), (4, []), (2, []), (12, []), (6, [(pm 5)]), (22, []), (4, []), (12, []), (16, [m3, (cp 89), m8, m8])], (sp 6 10 [(cp 29), m3] st ov)⟩
  (bn 22118932 ⟨[(2, []), (4, []), (2, []), (30, []), (6, []), (4, []), (4, []), (12, []), (16, [m3, (cp 89), m8, m8])], (sp 6 10 [(pm 29), m3] (sp 2 12 [(pm 5), (cp 7), (pm 37), (cp 23)] st (sp 0 8 [m8, m8] st ov)) ov)⟩
  (bn 21087252 ⟨[(2, []), (4, []), (30, []), (10, [(cp 43), (pm 37)]), (4, []), (22, []), (4, []), (12, []), (16, [m3, (cp 89), m8, m8])], (sp 6 10 [(cp 29), m3] st ov)⟩ be be)
  be)
  (bn 30689300 ⟨[(2, []), (4, []), (4, []), (2, []), (6, []), (4, []), (6, [(pm 5)]), (4, []), (12, []), (16, [m3, (cp 89), m8, m8])], (sp 7 10 [(pm 29), m3] st ov)⟩
  (bn 29442580 ⟨[(2, []), (4, []), (4, []), (30, []), (4, []), (4, []), (4, []), (12, []), (16, [m3, (cp 89), m8, m8])], (sp 6 10 [(pm 29), m3] st ov)⟩ be be)
  be))))

theorem shard22_ok : checkFixedMaxPrimeShard 97 67 11 shard22State shard22Certs = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness101Cert
