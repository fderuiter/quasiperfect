import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `36` (`P^+(N) = 97`, `P_2^+(N) >= 67`, 3 leaves).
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

def shard36State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
    chosen := [19, 3, 97],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 3,
    eNum := 5529,
    eDen := 3456,
    uNum := 5529,
    uDen := 3456,
    lNum := 1922025431299070432847274040209613595560721,
    lDen := 1201397007945359044124653177594389192242481,
    mask := 65,
    bit := 128 }

noncomputable def shard36Certs : BTree SubsetStraddleCert :=
  (bn 7727876 ⟨[(4, []), (16, [m3, (cp 23), m8, m8]), (2, []), (6, []), (30, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (6, [(pm 5)]), (4, []), (16, []), (12, []), (10, [m3])], (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 2162436 ⟨[(16, [m3, (cp 23), m8, m8]), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (6, [(pm 5)]), (22, []), (4, []), (16, []), (12, []), (10, [m3])], (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be)
  (bn 24867588 ⟨[(2, []), (4, []), (16, [m3, (cp 23), m8, m8]), (2, []), (4, []), (12, []), (30, []), (4, []), (2, []), (30, []), (4, []), (16, []), (12, []), (16, [m3, (cp 89), m8, m8])], (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 3 12 [(pm 5), (pm 7), (cp 37), (cp 23)] (sp 0 16 [m8, m8, (cp 73), (cp 67), m8, m8] (sp 12 36 [m8, (pm 1871), m8, (pm 13), m8, (pm 8951), m8, (cp 59), m8, (cp 23), m8] st (sp 10 10 [(pm 29), (cp 79)] st ov)) ov) ov) ov)⟩ be be))

theorem shard36_ok : checkFixedMaxPrimeShard 97 67 11 shard36State shard36Certs = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness101Cert
