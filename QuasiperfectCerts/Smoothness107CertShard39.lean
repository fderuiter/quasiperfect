import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `39` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 5 leaves).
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

def shard39State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [23, 19, 17, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := true,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := true,
    count := 5,
    eNum := 2295561,
    eDen := 1292544,
    uNum := 1672023617,
    uDen := 945536328,
    lNum := 376066666437712901859249612769646236987,
    lDen := 212667301184289623922293386426461292209,
    mask := 225,
    bit := 256 }

noncomputable def shard39Certs : BTree SubsetStraddleCert :=
  (bn 338398746 ⟨[(30, []), (2, []), (4, []), (12, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (4, []), (16, []), (2, []), (4, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 211078682 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (16, [m3, (cp 23), m8, m8]), (6, []), (30, []), (2, []), (30, []), (4, []), (16, []), (2, []), (4, []), (4, [])], (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 1 10 [m8, m8, (cp 73)] st ov) ov)⟩
  (bn 41324058 ⟨[(4, []), (2, []), (4, []), (6, []), (30, []), (6, []), (2, []), (4, []), (16, []), (2, []), (4, []), (4, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be)
  be)
  (bn 426544666 ⟨[(30, []), (10, [m3]), (4, []), (2, []), (4, []), (12, []), (30, []), (2, []), (4, []), (16, []), (2, []), (4, []), (4, [])], (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 3 12 [(pm 5), (pm 7), (pm 37), (cp 23)] st ov))⟩
  (bn 417373722 ⟨[(30, []), (10, [m3]), (16, [m3, (cp 23), m8, m8]), (2, []), (4, []), (2, []), (22, []), (4, []), (16, []), (2, []), (4, []), (4, [])], (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be)
  be))

theorem shard39_ok : checkFixedMaxPrimeShard 103 71 13 shard39State shard39Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
