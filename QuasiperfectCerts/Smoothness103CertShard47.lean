import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `47` (`P^+(N) = 101`, `P_2^+(N) >= 67`, 7 leaves).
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

def shard47State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
    chosen := [19, 17, 3, 101],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v17Fixed2 := true,
    count := 4,
    eNum := 97869,
    eDen := 57600,
    uNum := 1767399,
    uDen := 1040400,
    lNum := 101434505685729455142018566924131834846234629912872936056017436769305052293603769320428017,
    lDen := 59710640273148027715609328309252813460796454522839747748828586897675544895080386307811769,
    mask := 97,
    bit := 128 }

noncomputable def shard47Certs : BTree SubsetStraddleCert :=
  (bn 82961164 ⟨[(10, [m3]), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (30, []), (16, []), (2, []), (12, []), (30, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 3 12 [(pm 5), (pm 7), (cp 37), (pm 23)] st ov))⟩
  (bn 20302604 ⟨[(4, []), (2, []), (4, []), (12, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (22, []), (16, []), (2, []), (12, []), (30, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 1 12 [(pm 5), (pm 7), (pm 37), (pm 23)] st ov) ov)⟩
  (bn 2595596 ⟨[(2, []), (12, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (6, [(pm 5)]), (22, []), (16, []), (2, []), (12, []), (30, [])], (sp 0 12 [(pm 5), (pm 7), (pm 37), (pm 23)] st ov)⟩ be be)
  (bn 29057804 ⟨[(4, []), (4, []), (2, []), (4, []), (6, []), (30, []), (6, []), (2, []), (30, []), (16, []), (2, []), (12, []), (30, [])], (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 2 12 [(pm 5), (pm 7), (cp 37), (pm 23)] st (sp 11 28 [m8, (pm 1871), m8, (pm 13), m8, (pm 8951), m8] st ov)) ov)⟩ be be))
  (bn 99813132 ⟨[(10, [m3]), (4, []), (4, []), (16, [m3, (cp 23), m8, m8]), (2, []), (4, []), (30, []), (6, []), (4, []), (16, []), (2, []), (12, []), (30, [])], (sp 4 12 [(pm 5), (pm 7), (pm 37), (cp 23)] st ov)⟩
  (bn 86223628 ⟨[(10, [m3]), (4, []), (2, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (30, []), (22, []), (16, []), (2, []), (12, []), (30, [])], (sp 2 12 [(pm 5), (pm 7), (cp 37), (pm 23)] st (sp 10 28 [m8, (pm 1871), m8, (pm 13), m8, (pm 8951), m8] st ov))⟩ be be)
  (bn 120133388 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (2, []), (6, []), (6, []), (6, [(pm 5)]), (4, []), (16, []), (2, []), (12, []), (30, [])], (sp 3 12 [(pm 5), (pm 7), (pm 37), (cp 23)] st (sp 1 8 [m8, m8] (sp 10 28 [m8, (pm 1871), m8, (pm 13), m8, (pm 8951), m8] st ov) ov))⟩ be be)))

theorem shard47_ok : checkFixedMaxPrimeShard 101 67 13 shard47State shard47Certs true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness103Cert
