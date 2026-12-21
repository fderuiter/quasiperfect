import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `72` (`P^+(N) = 97`, `P_2^+(N) >= 67`, 3 leaves).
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

def shard72State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
    chosen := [17, 13, 11, 7, 97],
    has3 := false,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := true,
    count := 5,
    eNum := 1650649,
    eDen := 1105920,
    uNum := 13440999,
    uDen := 9031680,
    lNum := 43969809691703263354772735519523,
    lDen := 29551563800767200466860692507401,
    mask := 60,
    bit := 128 }

noncomputable def shard72Certs : BTree SubsetStraddleCert :=
  (bn 27197170 ⟨[(2, []), (4, []), (2, []), (4, []), (6, []), (12, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (2, []), (6, []), (16, []), (2, []), (2, [])], (sp 13 8 [m8, m8] st ov)⟩
  (bn 12549874 ⟨[(4, []), (2, []), (2, []), (4, []), (6, []), (12, []), (30, []), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (2, []), (6, []), (16, []), (2, []), (2, [])], (sp 13 8 [m8, m8] st ov)⟩ be be)
  (bn 29357810 ⟨[(2, []), (4, []), (2, []), (2, []), (4, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (30, []), (22, []), (4, []), (2, []), (6, []), (16, []), (2, []), (2, [])], (sp 14 8 [m8, m8] (sp 10 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 3 12 [(cp 11), (cp 7), (cp 37), (cp 23)] st (sp 2 16 [m8, m8, (pm 181), (cp 23), m8, m8] st (sp 0 16 [m8, m8, (cp 73), (cp 67), m8, m8] st (sp 18 8 [m8, m8] st ov))))) ov)⟩ be be))

theorem shard72_ok : checkFixedMaxPrimeShard 97 67 11 shard72State shard72Certs = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness101Cert
