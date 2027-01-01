import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `91` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 11 leaves).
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

def shard91State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [17, 11, 3, 103],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 4,
    eNum := 57783,
    eDen := 32640,
    uNum := 57783,
    uDen := 32640,
    lNum := 33941259365013499148673956454964189900097,
    lDen := 19172479806284695697522589977651712949521,
    mask := 41,
    bit := 256 }

noncomputable def shard91Certs : BTree SubsetStraddleCert :=
  (bn 177783440 ⟨[(10, [m3]), (4, []), (16, [m3, (pm 23), m8, m8]), (6, []), (12, []), (2, []), (30, []), (8, []), (16, []), (12, []), (18, [(cp 11), (pm 29), m3, (pm 199), (pm 46567), m3, (cp 17)])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 42640016 ⟨[(4, []), (16, [m3, (pm 23), m8, m8]), (12, []), (6, []), (2, []), (6, [(cp 11)]), (8, []), (16, []), (12, []), (18, [(cp 11), (pm 29), m3, (pm 199), (pm 46567), m3, (cp 17)])], (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 29528720 ⟨[(4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (6, []), (2, []), (22, []), (8, []), (16, []), (12, []), (18, [(cp 11), (cp 29), m3, (pm 199), (pm 46567), m3, (cp 17)])], (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 2 12 [(cp 11), (pm 7), (pm 37), (pm 23)] st ov) ov)⟩
  (bn 14852752 ⟨[(16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (6, []), (2, []), (6, [(cp 11)]), (8, []), (16, []), (12, []), (18, [(cp 11), (cp 71), m3, (pm 199), (pm 46567), m3, (cp 17)])], (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  be)
  (bn 149996176 ⟨[(10, [m3]), (16, [m3, (pm 23), m8, m8]), (2, []), (4, []), (6, []), (2, []), (30, []), (8, []), (16, []), (12, []), (18, [(cp 11), (cp 71), m3, (pm 199), (pm 46567), m3, (cp 17)])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 96813712 ⟨[(2, []), (4, []), (16, [m3, (pm 23), m8, m8]), (2, []), (30, []), (4, []), (30, []), (8, []), (16, []), (12, []), (18, [(cp 11), (cp 71), m3, (pm 199), (pm 46567), m3, (cp 17)])], (sp 3 12 [(cp 11), (pm 7), (cp 37), (pm 23)] (sp 0 16 [m8, m8, (cp 73), (cp 11), m8, m8] st (sp 9 28 [m8, (pm 1871), m8, (pm 13), m8, (cp 11), m8] st ov)) ov)⟩ be be)
  be))
  (bn 335962768 ⟨[(30, []), (2, []), (30, []), (6, []), (30, []), (6, [(cp 11)]), (8, []), (16, []), (12, []), (18, [(cp 11), (pm 29), m3, (pm 199), (pm 46567), m3, (cp 17)])], (sp 1 8 [m8, m8] (sp 8 28 [m8, (pm 1871), m8, (pm 13), m8, (cp 11), m8] st ov) ov)⟩
  (bn 318821008 ⟨[(30, []), (4, []), (4, []), (2, []), (30, []), (22, []), (8, []), (16, []), (12, []), (18, [(cp 11), (cp 29), m3, (pm 199), (pm 46567), m3, (cp 17)])], (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩
  (bn 201757328 ⟨[(16, [m3, (cp 89), m8, m8]), (2, []), (30, []), (6, []), (2, []), (22, []), (8, []), (16, []), (12, []), (18, [(cp 11), (cp 29), m3, (pm 199), (pm 46567), m3, (cp 17)])], (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  be)
  (bn 371376784 ⟨[(30, []), (2, []), (4, []), (4, []), (6, []), (2, []), (30, []), (8, []), (16, []), (12, []), (18, [(cp 11), (pm 29), m3, (pm 199), (pm 46567), m3, (cp 17)])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 1 8 [m8, m8] st ov) ov)⟩
  (bn 339264144 ⟨[(30, []), (2, []), (4, []), (6, []), (12, []), (2, []), (30, []), (8, []), (16, []), (12, []), (18, [(cp 11), (pm 29), m3, (pm 199), (pm 46567), m3, (cp 17)])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)⟩ be be)
  be)))

theorem shard91_ok : checkFixedMaxPrimeShard 103 71 13 shard91State shard91Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
