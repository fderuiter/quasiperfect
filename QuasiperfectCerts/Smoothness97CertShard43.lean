import Quasiperfect.Kernel.SmoothnessStraddleCore
/-! Auto-generated pure-kernel smoothness-straddle shard `43` (`B = 97`, 15 leaves).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl` (zero `sorry`, zero `native_decide`). -/

namespace UALBF.QPN.SmoothnessStraddle.Smoothness97Cert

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

def shard43State : ShardState :=
  { restPrimes := [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
    chosen := [17, 13, 5],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 3,
    eNum := 1105,
    eDen := 768,
    uNum := 1105,
    uDen := 768,
    lNum := 31353430721731,
    lDen := 21796059390625,
    mask := 50,
    bit := 64 }

noncomputable def shard43Certs : BTree SubsetStraddleCert :=
  (bn 30113736 ⟨[(2, []), (4, []), (4, []), (4, []), (12, []), (30, []), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, []), (6, [])], (sp 13 10 [m8, m8, (cp 19)] st (sp 9 6 [(cp 5)] st (sp 15 16 [(cp 31), m8, m8, (cp 31)] (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov)))⟩
  (bn 15630280 ⟨[(4, []), (4, []), (2, []), (4, []), (6, []), (12, []), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, []), (6, [])], (sp 13 10 [m8, m8, (cp 19)] st (sp 9 6 [(cp 5)] st (sp 15 16 [(cp 31), m8, m8, (cp 31)] st (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 2 16 [m8, m8, (cp 19), (cp 23), m8, m8] st ov)))))⟩
  (bn 8306632 ⟨[(4, []), (2, []), (2, []), (4, []), (6, []), (12, []), (6, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, []), (6, [])], (sp 13 10 [m8, m8, (cp 19)] st (sp 9 6 [(cp 5)] (sp 15 16 [(cp 31), m8, m8, (cp 71)] st (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)) ov))⟩
  (bn 7860168 ⟨[(4, []), (2, []), (2, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, []), (6, [])], (sp 13 10 [m8, m8, (cp 19)] st ov)⟩ be be)
  (bn 12443592 ⟨[(4, []), (2, []), (2, []), (4, []), (6, []), (30, []), (10, [(cp 43), (cp 61)]), (4, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, []), (6, [])], (sp 13 10 [m8, m8, (cp 19)] (sp 9 6 [(cp 5)] st (sp 15 16 [(cp 31), m8, m8, (cp 71)] st ov)) ov)⟩ be be))
  (bn 23584712 ⟨[(2, []), (4, []), (2, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 61)]), (4, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, []), (6, [])], (sp 13 10 [m8, m8, (cp 19)] st (sp 9 6 [(cp 5)] st (sp 15 16 [(cp 31), m8, m8, (cp 31)] st (sp 2 16 [m8, m8, (cp 19), (cp 23), m8, m8] (sp 0 10 [m8, m8, (cp 73)] st ov) ov))))⟩
  (bn 22790088 ⟨[(2, []), (4, []), (2, []), (4, []), (12, []), (30, []), (6, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, []), (6, [])], (sp 13 10 [m8, m8, (cp 19)] st ov)⟩ be be)
  (bn 28540872 ⟨[(2, []), (4, []), (2, []), (2, []), (12, []), (30, []), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, []), (6, [])], (sp 13 10 [m8, m8, (cp 19)] (sp 9 6 [(cp 5)] st (sp 15 16 [(cp 31), m8, m8, (cp 71)] (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov)) ov)⟩ be be)))
  (bn 32438216 ⟨[(2, []), (4, []), (4, []), (2, []), (4, []), (6, []), (12, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (30, []), (22, []), (4, []), (16, []), (2, []), (6, []), (6, [])], (sp 14 10 [m8, m8, (cp 19)] st (sp 16 16 [(cp 19), m8, m8, (pm 31)] (sp 9 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) (sp 9 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 3 16 [m8, m8, (cp 19), (cp 23), m8, m8] (sp 0 16 [m8, m8, (cp 73), (cp 67), m8, m8] st (sp 12 10 [(cp 29), (cp 79)] st ov)) ov) ov)))⟩
  (bn 31444936 ⟨[(2, []), (4, []), (4, []), (2, []), (4, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, []), (6, [])], (sp 14 10 [m8, m8, (cp 19)] st ov)⟩
  (bn 31325128 ⟨[(2, []), (4, []), (4, []), (2, []), (4, []), (6, []), (30, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (30, []), (2, []), (4, []), (16, []), (2, []), (6, []), (6, [])], (sp 14 10 [m8, m8, (cp 19)] st (sp 11 6 [(cp 5)] (sp 16 16 [(cp 31), m8, m8, (cp 71)] (sp 9 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov) ov))⟩ be be)
  (bn 32242632 ⟨[(2, []), (4, []), (4, []), (2, []), (4, []), (12, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (2, []), (4, []), (16, []), (2, []), (6, []), (6, [])], (sp 14 10 [m8, m8, (cp 19)] (sp 11 6 [(cp 5)] st (sp 16 16 [(cp 31), m8, m8, (cp 31)] (sp 9 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 3 16 [m8, m8, (cp 19), (cp 23), m8, m8] (sp 0 16 [m8, m8, (cp 73), (cp 67), m8, m8] st ov) ov) ov) ov)) ov)⟩ be be))
  (bn 33386440 ⟨[(2, []), (4, []), (4, []), (2, []), (2, []), (4, []), (6, []), (30, []), (4, []), (2, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, []), (6, [])], (sp 14 10 [m8, m8, (cp 19)] st (sp 10 6 [(cp 5)] (sp 16 16 [(cp 31), m8, m8, (cp 71)] st (sp 9 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 4 12 [(cp 5), (pm 7), (pm 37), (cp 23)] (sp 3 16 [m8, m8, (cp 19), (cp 23), m8, m8] (sp 0 16 [m8, m8, (cp 73), (cp 67), m8, m8] st ov) ov) ov))) ov))⟩
  (bn 33009608 ⟨[(2, []), (4, []), (4, []), (2, []), (2, []), (6, []), (12, []), (30, []), (6, []), (2, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, []), (6, [])], (sp 14 10 [m8, m8, (cp 19)] st ov)⟩ be be)
  (bn 33521096 ⟨[(2, []), (4, []), (4, []), (2, []), (2, []), (4, []), (6, []), (12, []), (30, []), (4, []), (2, []), (30, []), (2, []), (22, []), (16, []), (2, []), (6, []), (6, [])], (sp 15 10 [m8, m8, (cp 19)] st ov)⟩ be be))))

theorem shard43_ok : checkSmoothnessShard 13 shard43State shard43Certs = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness97Cert
