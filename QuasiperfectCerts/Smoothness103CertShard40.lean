import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `40` (`P^+(N) = 101`, `P_2^+(N) >= 67`, 11 leaves).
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

def shard40State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
    chosen := [11, 3, 101],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v17Fixed2 := false,
    count := 3,
    eNum := 3333,
    eDen := 2000,
    uNum := 3333,
    uDen := 2000,
    lNum := 54850965715705949078737499015587016022446184031084002468325611614436325305939620107,
    lDen := 32913891460936405519611076263090522830259725498761130614922386070032842770559167001,
    mask := 9,
    bit := 128 }

noncomputable def shard40Certs : BTree SubsetStraddleCert :=
  (bn 70601800 ⟨[(10, [m3]), (2, []), (4, []), (12, []), (6, []), (2, []), (22, []), (4, []), (16, []), (12, []), (30, [])], (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 1 12 [(cp 11), (pm 7), (pm 37), (cp 23)] st (sp 9 36 [m8, (pm 1871), m8, (pm 13), m8, (cp 11), m8, (cp 59), m8, (cp 23), m8] st (sp 7 12 [(cp 29), (pm 7), (cp 11)] st ov))))⟩
  (bn 26701896 ⟨[(4, []), (4, []), (4, []), (12, []), (30, []), (6, []), (2, []), (30, []), (6, [(cp 11)]), (16, []), (12, []), (30, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 22116424 ⟨[(4, []), (16, [m3, (pm 23), m8, m8]), (4, []), (6, []), (2, []), (30, []), (6, [(cp 11)]), (22, []), (16, []), (12, []), (30, [])], (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 6060104 ⟨[(16, [m3, (pm 23), m8, m8]), (4, []), (6, []), (12, []), (2, []), (30, []), (6, [(cp 11)]), (22, []), (16, []), (12, []), (30, [])], (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  be)
  (bn 64440392 ⟨[(2, []), (4, []), (4, []), (16, [m3, (pm 23), m8, m8]), (4, []), (12, []), (30, []), (6, []), (2, []), (22, []), (16, []), (12, []), (30, [])], (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 52914248 ⟨[(2, []), (4, []), (2, []), (12, []), (30, []), (6, []), (2, []), (30, []), (22, []), (16, []), (12, []), (30, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 2 12 [(cp 11), (pm 7), (cp 37), (pm 23)] st (sp 0 8 [m8, m8] st ov)) ov)⟩ be be)
  be))
  (bn 92063816 ⟨[(10, [m3]), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (6, []), (12, []), (4, []), (2, []), (22, []), (16, []), (12, []), (30, [])], (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 3 12 [(cp 11), (pm 7), (pm 37), (pm 23)] st ov) ov)⟩
  (bn 77122632 ⟨[(10, [m3]), (4, []), (4, []), (6, []), (4, []), (2, []), (22, []), (4, []), (16, []), (12, []), (30, [])], (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩
  (bn 74356808 ⟨[(10, [m3]), (16, [m3, (pm 23), m8, m8]), (2, []), (6, []), (12, []), (30, []), (4, []), (6, [(cp 11)]), (22, []), (16, []), (12, []), (30, [])], (sp 2 12 [(cp 11), (pm 7), (pm 37), (pm 23)] st ov)⟩ be be)
  be)
  (bn 111221832 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (4, []), (2, []), (6, []), (6, [(cp 11)]), (22, []), (4, []), (16, []), (12, []), (30, [])], (sp 3 12 [(cp 11), (pm 7), (pm 37), (cp 23)] (sp 1 8 [m8, m8] st (sp 9 28 [m8, (pm 1871), m8, (pm 13), m8, (cp 11), m8] (sp 7 12 [(cp 29), (cp 79), (cp 11)] st ov) ov)) ov)⟩
  (bn 104977480 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (16, [m3, (cp 23), m8, m8]), (10, [(cp 43), (pm 37)]), (4, []), (2, []), (6, [(cp 11)]), (4, []), (16, []), (12, []), (30, [])], (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)⟩ be be)
  be)))

theorem shard40_ok : checkFixedMaxPrimeShard 101 67 13 shard40State shard40Certs true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness103Cert
