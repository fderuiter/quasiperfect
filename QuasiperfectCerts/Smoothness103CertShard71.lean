import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `71` (`P^+(N) = 101`, `P_2^+(N) >= 67`, 19 leaves).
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

def shard71State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
    chosen := [19, 17, 11, 7, 5, 101],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v17Fixed2 := true,
    count := 6,
    eNum := 12559855,
    eDen := 6912000,
    uNum := 226816205,
    uDen := 124848000,
    lNum := 351846236808228167913734843227076828580010604464765177239827780286142687773232857610146545034461881866549139,
    lDen := 193683141245557329576817366171825322506090086258329362782229773383245505698287130875687328400251747997640625,
    mask := 110,
    bit := 128 }

noncomputable def shard71Certs : BTree SubsetStraddleCert :=
  (bn 46941044 ⟨[(2, []), (4, []), (2, []), (6, []), (12, []), (2, []), (16, []), (2, []), (16, []), (4, []), (6, []), (30, [])], (sp 9 10 [(pm 29), (cp 19)] st ov)⟩
  (bn 27984756 ⟨[(4, []), (4, []), (2, []), (6, []), (30, []), (6, []), (16, []), (2, []), (16, []), (4, []), (6, []), (30, [])], (sp 9 10 [(pm 29), (cp 19)] st ov)⟩
  (bn 10773364 ⟨[(4, []), (2, []), (12, []), (2, []), (30, []), (16, []), (2, []), (16, []), (4, []), (6, []), (30, [])], (sp 8 10 [(pm 29), (cp 19)] st (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 9 16 [(cp 19), m8, m8, (cp 11)] st ov)))⟩
  (bn 10097524 ⟨[(4, []), (4, []), (6, []), (30, []), (2, []), (16, []), (2, []), (16, []), (4, []), (6, []), (30, [])], (sp 8 10 [(pm 29), (cp 19)] st (sp 4 6 [(cp 5)] (sp 9 16 [(cp 19), m8, m8, (cp 11)] st ov) ov))⟩
  (bn 4670324 ⟨[(2, []), (12, []), (30, []), (6, []), (2, []), (16, []), (2, []), (16, []), (4, []), (6, []), (30, [])], (sp 8 10 [(pm 29), (cp 19)] st ov)⟩ be be)
  be)
  (bn 16853876 ⟨[(4, []), (6, []), (30, []), (22, []), (16, []), (2, []), (16, []), (4, []), (6, []), (30, [])], (sp 7 10 [(cp 29), (cp 19)] st ov)⟩ be be))
  (bn 36309876 ⟨[(2, []), (2, []), (6, []), (30, []), (22, []), (16, []), (2, []), (16, []), (4, []), (6, []), (30, [])], (sp 8 10 [(cp 29), (cp 19)] st ov)⟩
  (bn 33583988 ⟨[(2, []), (2, []), (30, []), (2, []), (16, []), (2, []), (16, []), (4, []), (6, []), (30, [])], (sp 7 10 [(pm 29), (cp 19)] (sp 3 6 [(cp 5)] st (sp 1 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 8 16 [(cp 19), m8, m8, (cp 11)] st ov) ov)) ov)⟩
  (bn 29381492 ⟨[(4, []), (4, []), (2, []), (2, []), (2, []), (16, []), (2, []), (16, []), (4, []), (6, []), (30, [])], (sp 8 10 [(pm 29), (cp 19)] st (sp 4 6 [(cp 5)] st ov))⟩ be be)
  be)
  (bn 43713396 ⟨[(2, []), (4, []), (4, []), (6, []), (30, []), (6, []), (16, []), (2, []), (16, []), (4, []), (6, []), (30, [])], (sp 9 10 [(pm 29), (cp 19)] st ov)⟩ be be)))
  (bn 84216692 ⟨[(2, []), (4, []), (12, []), (6, []), (22, []), (16, []), (2, []), (16, []), (4, []), (6, []), (30, [])], (sp 8 10 [(cp 29), (cp 19)] (sp 9 16 [(cp 19), m8, m8, (cp 11)] st ov) ov)⟩
  (bn 62997364 ⟨[(2, []), (4, []), (4, []), (2, []), (6, []), (2, []), (16, []), (2, []), (16, []), (4, []), (6, []), (30, [])], (sp 9 10 [(pm 29), (cp 19)] st ov)⟩
  (bn 56107892 ⟨[(2, []), (4, []), (2, []), (4, []), (6, []), (30, []), (16, []), (2, []), (16, []), (4, []), (6, []), (30, [])], (sp 9 10 [(pm 29), (cp 19)] (sp 10 16 [(cp 19), m8, m8, (cp 11)] (sp 2 16 [m8, m8, (cp 19), (pm 23), m8, m8] (sp 0 16 [m8, m8, (cp 73), (cp 11), m8, m8] st ov) ov) ov) ov)⟩
  (bn 51839860 ⟨[(2, []), (4, []), (4, []), (12, []), (30, []), (6, []), (16, []), (2, []), (16, []), (4, []), (6, []), (30, [])], (sp 9 10 [(pm 29), (cp 19)] st (sp 10 16 [(cp 19), m8, m8, (cp 11)] st ov))⟩ be be)
  be)
  (bn 81888116 ⟨[(2, []), (4, []), (2, []), (2, []), (10, [(cp 43), (cp 19)]), (4, []), (16, []), (2, []), (16, []), (4, []), (6, []), (30, [])], (sp 9 10 [(pm 29), (cp 19)] st (sp 10 16 [(cp 19), m8, m8, (cp 11)] st ov))⟩ be be))
  (bn 103433076 ⟨[(2, []), (2, []), (2, []), (6, []), (30, []), (2, []), (16, []), (2, []), (16, []), (4, []), (6, []), (30, [])], (sp 9 10 [(pm 29), (cp 19)] st (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 10 16 [(cp 19), m8, m8, (cp 11)] (sp 2 12 [(cp 5), (cp 7), (pm 37), (pm 23)] st (sp 1 8 [m8, m8] st (sp 0 8 [m8, m8] st ov))) ov)))⟩
  (bn 87033716 ⟨[(2, []), (4, []), (2, []), (4, []), (4, []), (16, []), (2, []), (16, []), (4, []), (6, []), (30, [])], (sp 8 10 [(pm 29), (cp 19)] st ov)⟩
  (bn 84970356 ⟨[(2, []), (4, []), (4, []), (4, []), (22, []), (16, []), (2, []), (16, []), (4, []), (6, []), (30, [])], (sp 8 10 [(cp 29), (cp 19)] st ov)⟩ be be)
  be)
  (bn 119587700 ⟨[(2, []), (2, []), (4, []), (2, []), (4, []), (2, []), (16, []), (2, []), (16, []), (4, []), (6, []), (30, [])], (sp 9 10 [(pm 29), (cp 19)] (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 10 16 [(cp 19), m8, m8, (cp 11)] (sp 3 12 [(cp 5), (cp 7), (pm 37), (pm 23)] st (sp 1 8 [m8, m8] st (sp 0 8 [m8, m8] st ov))) ov) ov) ov)⟩ be be))))

theorem shard71_ok : checkFixedMaxPrimeShard 101 67 13 shard71State shard71Certs true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness103Cert
