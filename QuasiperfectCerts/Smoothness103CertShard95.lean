import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `95` (`P^+(N) = 101`, `P_2^+(N) >= 67`, 14 leaves).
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

def shard95State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
    chosen := [19, 17, 11, 5, 101],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v17Fixed2 := true,
    count := 5,
    eNum := 1794265,
    eDen := 1152000,
    uNum := 32402315,
    uDen := 20808000,
    lNum := 125614507964379924281947462772965665326672832725728374594726090784056653971164890257103372022299850719939,
    lDen := 80667697311768983580515354507215877761803451169649880375772500367865683339561487245184226738963660140625,
    mask := 106,
    bit := 128 }

noncomputable def shard95Certs : BTree SubsetStraddleCert :=
  (bn 94011220 ⟨[(2, []), (4, []), (4, []), (4, []), (6, []), (30, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (16, []), (6, []), (30, [])], (sp 8 6 [(cp 5)] st (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 14 16 [(cp 19), m8, m8, (cp 11)] st ov)))⟩
  (bn 62909268 ⟨[(2, []), (4, []), (4, []), (2, []), (4, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (30, []), (22, []), (16, []), (2, []), (16, []), (6, []), (30, [])], (sp 10 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 16 16 [(cp 19), m8, m8, (cp 11)] st ov) ov)⟩
  (bn 43999060 ⟨[(2, []), (4, []), (4, []), (6, []), (12, []), (30, []), (6, []), (2, []), (2, []), (22, []), (4, []), (16, []), (2, []), (16, []), (6, []), (30, [])], (sp 8 6 [(cp 5)] st (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 14 16 [(cp 19), m8, m8, (cp 11)] st ov) ov))⟩
  (bn 29293396 ⟨[(4, []), (4, []), (2, []), (4, []), (6, []), (12, []), (30, []), (4, []), (2, []), (30, []), (2, []), (22, []), (16, []), (2, []), (16, []), (6, []), (30, [])], (sp 10 6 [(cp 5)] st (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 15 16 [(cp 19), m8, m8, (cp 11)] st ov)))⟩ be be)
  (bn 56393556 ⟨[(2, []), (4, []), (2, []), (4, []), (6, []), (12, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (16, []), (6, []), (30, [])], (sp 8 6 [(cp 5)] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 14 16 [(cp 19), m8, m8, (cp 11)] st ov)) ov)⟩ be be))
  (bn 87678804 ⟨[(2, []), (4, []), (2, []), (4, []), (6, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (2, []), (22, []), (4, []), (16, []), (2, []), (16, []), (6, []), (30, [])], (sp 8 6 [(cp 5)] (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 14 16 [(cp 19), m8, m8, (cp 11)] st ov)) ov)⟩
  (bn 75284308 ⟨[(2, []), (2, []), (2, []), (4, []), (6, []), (12, []), (4, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (16, []), (6, []), (30, [])], (sp 8 6 [(cp 5)] st (sp 14 16 [(cp 19), m8, m8, (cp 11)] st ov))⟩ be be)
  (bn 91340628 ⟨[(2, []), (4, []), (2, []), (2, []), (4, []), (10, [(cp 43), (cp 19)]), (4, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (16, []), (6, []), (30, [])], (sp 8 6 [(cp 5)] st (sp 14 16 [(cp 19), m8, m8, (cp 11)] (sp 3 12 [(cp 5), (pm 7), (cp 37), (cp 23)] st (sp 2 16 [m8, m8, (cp 19), (cp 23), m8, m8] st (sp 0 8 [m8, m8] st ov))) ov))⟩ be be)))
  (bn 127627092 ⟨[(2, []), (2, []), (4, []), (4, []), (4, []), (6, []), (30, []), (6, []), (2, []), (30, []), (22, []), (4, []), (16, []), (2, []), (16, []), (6, []), (30, [])], (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 15 16 [(cp 19), m8, m8, (cp 11)] st ov) ov)⟩
  (bn 104251220 ⟨[(2, []), (2, []), (2, []), (4, []), (12, []), (30, []), (4, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (16, []), (6, []), (30, [])], (sp 8 6 [(cp 5)] (sp 14 16 [(cp 19), m8, m8, (cp 11)] st (sp 2 12 [(cp 5), (pm 7), (cp 37), (cp 23)] st (sp 1 8 [m8, m8] (sp 0 8 [m8, m8] st (sp 10 12 [(cp 29), (cp 19), (cp 11)] st ov)) ov))) ov)⟩
  (bn 95926100 ⟨[(2, []), (4, []), (4, []), (2, []), (4, []), (12, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (30, []), (2, []), (4, []), (16, []), (2, []), (16, []), (6, []), (30, [])], (sp 10 6 [(cp 5)] st (sp 15 16 [(cp 19), m8, m8, (cp 11)] st ov))⟩ be be)
  (bn 124690260 ⟨[(2, []), (2, []), (4, []), (2, []), (2, []), (6, []), (12, []), (30, []), (4, []), (2, []), (22, []), (4, []), (16, []), (2, []), (16, []), (6, []), (30, [])], (sp 9 6 [(cp 5)] (sp 15 16 [(cp 19), m8, m8, (cp 11)] st ov) ov)⟩ be be))
  (bn 133664596 ⟨[(2, []), (2, []), (4, []), (4, []), (2, []), (2, []), (4, []), (12, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (22, []), (4, []), (16, []), (2, []), (16, []), (6, []), (30, [])], (sp 16 16 [(cp 19), m8, m8, (cp 11)] st (sp 5 12 [(cp 5), (pm 7), (pm 37), (cp 23)] (sp 4 16 [m8, m8, (cp 19), (cp 23), m8, m8] (sp 1 16 [m8, m8, (cp 73), (cp 11), m8, m8] st (sp 0 8 [m8, m8] st ov)) ov) ov))⟩
  (bn 132093780 ⟨[(2, []), (2, []), (4, []), (4, []), (2, []), (4, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (4, []), (16, []), (2, []), (16, []), (6, []), (30, [])], (sp 11 6 [(cp 5)] (sp 16 16 [(cp 19), m8, m8, (cp 11)] (sp 4 16 [m8, m8, (cp 19), (cp 23), m8, m8] (sp 1 16 [m8, m8, (cp 73), (cp 11), m8, m8] st (sp 0 8 [m8, m8] st ov)) ov) ov) ov)⟩ be be)
  be)))

theorem shard95_ok : checkFixedMaxPrimeShard 101 67 13 shard95State shard95Certs true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness103Cert
