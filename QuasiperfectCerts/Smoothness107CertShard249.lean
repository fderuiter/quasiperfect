import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `249` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 8 leaves).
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

def shard249State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [19, 17, 11, 5, 103],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := true,
    count := 5,
    eNum := 1829795,
    eDen := 1175040,
    uNum := 33043945,
    uDen := 21224160,
    lNum := 988526506840044654185975239170734753066529953097,
    lDen := 634940304543838232520705954359166522466166265625,
    mask := 106,
    bit := 256 }

noncomputable def shard249Certs : BTree SubsetStraddleCert :=
  (bn 335345320 ⟨[(30, []), (4, []), (4, []), (2, []), (2, []), (4, []), (6, []), (12, []), (30, []), (2, []), (30, []), (2, []), (22, []), (16, []), (2, []), (16, []), (6, []), (2, [])], (sp 11 6 [(cp 5)] st (sp 9 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 16 16 [(cp 19), m8, m8, (cp 11)] st ov) ov))⟩
  (bn 115865256 ⟨[(2, []), (4, []), (2, []), (2, []), (4, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (30, []), (2, []), (22, []), (16, []), (2, []), (16, []), (6, []), (2, [])], (sp 10 6 [(cp 5)] (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 15 16 [(cp 19), m8, m8, (cp 11)] st ov)) ov)⟩
  (bn 83752616 ⟨[(2, []), (2, []), (2, []), (4, []), (6, []), (12, []), (30, []), (4, []), (2, []), (30, []), (2, []), (22, []), (16, []), (2, []), (16, []), (6, []), (2, [])], (sp 10 6 [(cp 5)] (sp 8 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 15 16 [(cp 19), m8, m8, (cp 11)] st ov)) ov)⟩
  (bn 67102376 ⟨[(4, []), (4, []), (2, []), (2, []), (4, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (30, []), (2, []), (16, []), (2, []), (16, []), (6, []), (2, [])], (sp 12 6 [(cp 5)] st (sp 10 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 16 16 [(cp 19), m8, m8, (cp 11)] st (sp 3 12 [(cp 5), (pm 7), (cp 37), (pm 23)] st (sp 2 16 [m8, m8, (cp 19), (pm 23), m8, m8] (sp 17 18 [(cp 11), (cp 71), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov) ov))) (sp 16 16 [(cp 19), m8, m8, (cp 11)] (sp 3 12 [(cp 5), (pm 7), (cp 37), (pm 23)] (sp 2 16 [m8, m8, (cp 19), (pm 23), m8, m8] st ov) ov) ov)))⟩ be be)
  be)
  (bn 263911080 ⟨[(2, []), (2, []), (4, []), (4, []), (2, []), (4, []), (6, []), (12, []), (6, []), (2, []), (30, []), (2, []), (22, []), (16, []), (2, []), (16, []), (6, []), (2, [])], (sp 11 6 [(cp 5)] st (sp 9 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 16 16 [(cp 19), m8, m8, (cp 11)] st ov)))⟩ be be))
  (bn 464484008 ⟨[(30, []), (2, []), (4, []), (4, []), (2, []), (4, []), (12, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (30, []), (2, []), (22, []), (16, []), (2, []), (16, []), (6, []), (2, [])], (sp 11 6 [(cp 5)] st (sp 16 16 [(cp 19), m8, m8, (cp 11)] (sp 4 16 [m8, m8, (cp 19), (pm 23), m8, m8] st ov) ov))⟩
  (bn 457160360 ⟨[(30, []), (2, []), (4, []), (4, []), (4, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (2, []), (22, []), (16, []), (2, []), (16, []), (6, []), (2, [])], (sp 11 6 [(cp 5)] (sp 10 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 16 16 [(cp 19), m8, m8, (cp 11)] st ov)) ov)⟩ be be)
  (bn 533718696 ⟨[(30, []), (2, []), (2, []), (4, []), (4, []), (2, []), (2, []), (12, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (30, []), (2, []), (16, []), (2, []), (16, []), (6, []), (2, [])], (sp 13 6 [(cp 5)] (sp 11 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 17 16 [(cp 19), m8, m8, (cp 11)] (sp 6 12 [(cp 5), (pm 7), (cp 37), (pm 23)] st (sp 5 16 [m8, m8, (cp 19), (pm 23), m8, m8] st (sp 2 16 [m8, m8, (cp 73), (cp 11), m8, m8] (sp 1 8 [m8, m8] st (sp 18 18 [(cp 11), (cp 71), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov)) (sp 1 8 [m8, m8] (sp 18 18 [(cp 11), (cp 71), (pm 127), (pm 199), (pm 46567), (cp 11), (cp 17)] st ov) ov)))) ov) ov) ov)⟩ be be)))

theorem shard249_ok : checkFixedMaxPrimeShard 103 71 13 shard249State shard249Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
