import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `41` (`P^+(N) = 97`, `P_2^+(N) >= 67`, 15 leaves).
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

def shard41State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
    chosen := [11, 7, 5, 97],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := true,
    count := 4,
    eNum := 37345,
    eDen := 23040,
    uNum := 304095,
    uDen := 188160,
    lNum := 534956510470460539868473113,
    lDen := 331011084469237073118765625,
    mask := 14,
    bit := 128 }

noncomputable def shard41Certs : BTree SubsetStraddleCert :=
  (bn 17741370 ⟨[(2, []), (4, []), (6, []), (12, []), (6, []), (2, []), (30, []), (22, []), (4, []), (16, []), (2, []), (6, []), (2, [])], (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 11 16 [(pm 31), m8, m8, (cp 11)] st (sp 0 8 [m8, m8] (sp 12 8 [m8, m8] st ov) ov)))⟩
  (bn 14661690 ⟨[(4, []), (4, []), (2, []), (4, []), (6, []), (12, []), (30, []), (6, []), (2, []), (30, []), (2, []), (16, []), (2, []), (6, []), (2, [])], (sp 10 6 [(cp 11)] (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 13 16 [(cp 31), m8, m8, (cp 71)] st ov)) ov)⟩
  (bn 12368954 ⟨[(4, []), (2, []), (2, []), (4, []), (6, []), (6, []), (2, []), (30, []), (2, []), (22, []), (16, []), (2, []), (6, []), (2, [])], (sp 8 6 [(cp 11)] (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 12 16 [(cp 31), m8, m8, (cp 71)] st ov)) ov)⟩
  (bn 7917114 ⟨[(4, []), (2, []), (2, []), (4, []), (10, [(cp 43), (pm 37)]), (4, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, []), (2, [])], (sp 6 6 [(cp 11)] st ov)⟩ be be)
  (bn 14527034 ⟨[(4, []), (4, []), (2, []), (4, []), (6, []), (30, []), (6, []), (2, []), (2, []), (4, []), (16, []), (2, []), (6, []), (2, [])], (sp 8 6 [(cp 11)] st (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 12 16 [(cp 31), m8, m8, (cp 71)] st (sp 2 12 [(cp 11), (cp 7), (pm 37), (cp 23)] st (sp 13 8 [m8, m8] (sp 9 12 [(pm 29), (cp 79), (cp 11)] st ov) ov)))))⟩ be be))
  (bn 16407098 ⟨[(4, []), (4, []), (2, []), (2, []), (4, []), (12, []), (4, []), (30, []), (2, []), (4, []), (16, []), (2, []), (6, []), (2, [])], (sp 8 6 [(cp 11)] (sp 12 16 [(cp 31), m8, m8, (cp 71)] st ov) ov)⟩
  (bn 14863930 ⟨[(4, []), (4, []), (2, []), (12, []), (10, [(cp 43), (pm 37)]), (4, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, []), (2, [])], (sp 6 6 [(cp 11)] st ov)⟩ be be)
  (bn 16723002 ⟨[(4, []), (4, []), (2, []), (2, []), (4, []), (6, []), (12, []), (30, []), (2, []), (2, []), (22, []), (16, []), (2, []), (6, []), (2, [])], (sp 9 6 [(cp 11)] st (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 13 16 [(cp 31), m8, m8, (cp 71)] st ov) ov))⟩ be be)))
  (bn 25636410 ⟨[(2, []), (4, []), (6, []), (12, []), (30, []), (2, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, []), (2, [])], (sp 6 6 [(cp 11)] st (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 11 16 [(cp 31), m8, m8, (cp 31)] st ov) ov))⟩
  (bn 23404090 ⟨[(2, []), (4, []), (2, []), (6, []), (30, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, []), (2, [])], (sp 6 6 [(cp 11)] (sp 11 16 [(cp 31), m8, m8, (cp 31)] st ov) ov)⟩
  (bn 18689594 ⟨[(2, []), (2, []), (4, []), (6, []), (30, []), (2, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, []), (2, [])], (sp 6 6 [(cp 11)] st (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 11 16 [(cp 31), m8, m8, (cp 71)] st ov) ov))⟩ be be)
  (bn 24606778 ⟨[(2, []), (4, []), (2, []), (2, []), (6, []), (12, []), (30, []), (4, []), (2, []), (30, []), (2, []), (16, []), (2, []), (6, []), (2, [])], (sp 10 6 [(cp 11)] st (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 13 16 [(cp 31), m8, m8, (cp 71)] st (sp 3 12 [(cp 11), (cp 7), (cp 37), (pm 23)] st (sp 2 16 [m8, m8, (pm 181), (pm 23), m8, m8] st (sp 0 16 [m8, m8, (cp 73), (cp 11), m8, m8] st (sp 14 8 [m8, m8] st ov)))))))⟩ be be))
  (bn 28678714 ⟨[(2, []), (4, []), (2, []), (2, []), (6, []), (30, []), (6, []), (30, []), (2, []), (4, []), (16, []), (2, []), (6, []), (2, [])], (sp 8 6 [(cp 11)] st ov)⟩
  (bn 27647034 ⟨[(2, []), (4, []), (2, []), (6, []), (30, []), (10, [(cp 43), (cp 61)]), (4, []), (30, []), (2, []), (22, []), (16, []), (2, []), (6, []), (2, [])], (sp 8 6 [(cp 11)] st (sp 12 16 [(cp 31), m8, m8, (cp 31)] st ov))⟩ be be)
  (bn 32634938 ⟨[(2, []), (4, []), (4, []), (2, []), (2, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (2, []), (16, []), (2, []), (6, []), (2, [])], (sp 10 6 [(cp 11)] st (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 13 16 [(cp 31), m8, m8, (cp 71)] st (sp 4 12 [(cp 11), (cp 7), (cp 37), (pm 23)] (sp 3 16 [m8, m8, (pm 181), (pm 23), m8, m8] st (sp 0 16 [m8, m8, (cp 73), (cp 11), m8, m8] (sp 14 8 [m8, m8] st ov) ov)) (sp 3 16 [m8, m8, (pm 181), (pm 23), m8, m8] (sp 0 16 [m8, m8, (cp 73), (cp 11), m8, m8] (sp 14 8 [m8, m8] st ov) ov) ov)))))⟩ be be))))

theorem shard41_ok : checkFixedMaxPrimeShard 97 67 11 shard41State shard41Certs = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness101Cert
