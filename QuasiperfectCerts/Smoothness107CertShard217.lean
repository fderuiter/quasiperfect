import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `217` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 18 leaves).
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

def shard217State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [19, 17, 13, 7, 5, 103],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := false,
    count := 6,
    eNum := 15137395,
    eDen := 8460288,
    uNum := 15137395,
    uDen := 8460288,
    lNum := 16605345566272527073094621666696293038613094828637009,
    lDen := 9280853037259834116654353962463616547043687240640625,
    mask := 118,
    bit := 256 }

noncomputable def shard217Certs : BTree SubsetStraddleCert :=
  (bn 174917472 ⟨[(2, []), (4, []), (2, []), (4, []), (12, []), (30, []), (4, []), (16, []), (10, [(cp 19)]), (6, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 11 16 [(cp 19), m8, m8, (cp 71)] (sp 2 12 [(cp 5), (cp 7), (pm 37), (pm 23)] (sp 0 8 [m8, m8] (sp 12 4 [] st ov) ov) ov) ov)⟩
  (bn 51726176 ⟨[(4, []), (4, []), (6, []), (30, []), (4, []), (30, []), (16, []), (10, [(cp 19)]), (6, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 10 16 [(cp 19), m8, m8, (pm 31)] st ov)⟩
  (bn 25225056 ⟨[(4, []), (2, []), (2, []), (30, []), (2, []), (16, []), (10, [(cp 19)]), (6, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 4 6 [(cp 5)] (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 9 16 [(cp 19), m8, m8, (cp 31)] st (sp 1 16 [m8, m8, (cp 19), (pm 23), m8, m8] (sp 10 4 [] st ov) ov)) ov) ov)⟩
  (bn 17586016 ⟨[(4, []), (12, []), (30, []), (30, []), (22, []), (16, []), (10, [(cp 19)]), (6, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 9 16 [(cp 19), m8, m8, (pm 31)] st ov)⟩
  (bn 16000864 ⟨[(2, []), (2, []), (4, []), (6, []), (30, []), (2, []), (16, []), (10, [(cp 19)]), (6, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 5 6 [(cp 5)] st ov)⟩ be be)
  be)
  (bn 43788128 ⟨[(4, []), (2, []), (6, []), (12, []), (30, []), (2, []), (16, []), (10, [(cp 19)]), (6, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 5 6 [(cp 5)] st (sp 10 16 [(cp 19), m8, m8, (cp 31)] (sp 1 16 [m8, m8, (cp 19), (pm 23), m8, m8] st ov) ov))⟩ be be))
  (bn 123225952 ⟨[(2, []), (4, []), (4, []), (2, []), (6, []), (12, []), (30, []), (16, []), (10, [(cp 19)]), (6, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 11 16 [(cp 19), m8, m8, (cp 71)] st (sp 3 12 [(cp 5), (cp 7), (cp 37), (pm 23)] (sp 0 8 [m8, m8] (sp 12 4 [] st ov) ov) ov))⟩
  (bn 119564128 ⟨[(2, []), (4, []), (4, []), (4, []), (30, []), (2, []), (16, []), (10, [(cp 19)]), (6, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 5 6 [(cp 5)] st ov)⟩
  (bn 78387040 ⟨[(2, []), (2, []), (4, []), (12, []), (30, []), (22, []), (16, []), (10, [(cp 19)]), (6, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 10 16 [(cp 19), m8, m8, (pm 31)] st (sp 1 16 [m8, m8, (cp 19), (pm 23), m8, m8] st ov))⟩ be be)
  be)
  (bn 139167584 ⟨[(2, []), (2, []), (12, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (16, []), (10, [(cp 19)]), (6, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 5 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 10 16 [(cp 19), m8, m8, (cp 71)] st ov))⟩ be be)))
  (bn 422217568 ⟨[(30, []), (2, []), (4, []), (4, []), (12, []), (6, []), (2, []), (16, []), (10, [(cp 19)]), (6, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 11 16 [(cp 19), m8, m8, (pm 31)] st ov) ov)⟩
  (bn 407410528 ⟨[(30, []), (2, []), (2, []), (12, []), (2, []), (22, []), (16, []), (10, [(cp 19)]), (6, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 10 16 [(cp 19), m8, m8, (cp 71)] (sp 2 12 [(cp 5), (cp 7), (pm 37), (pm 23)] st (sp 1 8 [m8, m8] st ov)) ov))⟩
  (bn 404268896 ⟨[(30, []), (2, []), (6, []), (12, []), (2, []), (2, []), (16, []), (10, [(cp 19)]), (6, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 5 6 [(cp 5)] (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 10 16 [(cp 19), m8, m8, (cp 31)] st ov) ov) ov)⟩
  (bn 336775008 ⟨[(30, []), (2, []), (6, []), (6, []), (2, []), (30, []), (16, []), (10, [(cp 19)]), (6, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 10 16 [(cp 19), m8, m8, (pm 31)] st (sp 1 8 [m8, m8] st (sp 11 4 [] st ov))) (sp 10 16 [(cp 19), m8, m8, (pm 31)] (sp 1 8 [m8, m8] (sp 11 4 [] st ov) ov) ov))⟩ be be)
  be)
  (bn 411592544 ⟨[(30, []), (2, []), (2, []), (12, []), (30, []), (2, []), (16, []), (10, [(cp 19)]), (6, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 5 6 [(cp 5)] st ov)⟩ be be))
  (bn 441550688 ⟨[(30, []), (2, []), (4, []), (2, []), (6, []), (4, []), (2, []), (16, []), (10, [(cp 19)]), (6, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 6 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 11 16 [(cp 19), m8, m8, (cp 71)] st ov))⟩
  (bn 436381536 ⟨[(30, []), (2, []), (4, []), (6, []), (2, []), (2, []), (16, []), (10, [(cp 19)]), (6, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 5 6 [(cp 5)] (sp 4 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 10 16 [(cp 19), m8, m8, (cp 31)] (sp 1 8 [m8, m8] st (sp 11 4 [] st ov)) ov) ov) ov)⟩ be be)
  (bn 480331616 ⟨[(30, []), (2, []), (2, []), (2, []), (4, []), (4, []), (30, []), (16, []), (10, [(cp 19)]), (6, []), (10, [(cp 19)]), (6, []), (2, [])], (sp 11 16 [(cp 19), m8, m8, (pm 31)] st ov)⟩ be be))))

theorem shard217_ok : checkFixedMaxPrimeShard 103 71 13 shard217State shard217Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
