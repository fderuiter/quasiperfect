import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `260` (`P^+(N) = 103`, `P_2^+(N) >= 71`, 2 leaves).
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

def shard260State : ShardState :=
  { restPrimes := [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101],
    chosen := [23, 17, 13, 5, 103],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v7Fixed4 := false,
    v17Fixed2 := true,
    count := 5,
    eNum := 2617745,
    eDen := 1723392,
    uNum := 47273395,
    uDen := 31128768,
    lNum := 98268110469159615533883,
    lDen := 64708864072381427640625,
    mask := 178,
    bit := 256 }

noncomputable def shard260Certs : BTree SubsetStraddleCert :=
  (bn 536312616 ⟨[(30, []), (2, []), (2, []), (4, []), (4, []), (2, []), (2, []), (4, []), (6, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (30, []), (2, []), (22, []), (4, []), (2, []), (6, []), (6, []), (2, [])], (sp 13 6 [(cp 5)] (sp 18 16 [(cp 31), m8, m8, (cp 31)] (sp 6 12 [(cp 5), (pm 7), (cp 37), (cp 23)] (sp 5 16 [m8, m8, (pm 181), (cp 23), m8, m8] st (sp 2 16 [m8, m8, (cp 73), (cp 67), m8, m8] (sp 1 8 [m8, m8] st (sp 19 4 [] st ov)) (sp 1 8 [m8, m8] (sp 19 4 [] (sp 15 10 [(cp 29), (cp 79)] st ov) ov) ov))) (sp 5 16 [m8, m8, (pm 181), (cp 23), m8, m8] (sp 2 16 [m8, m8, (cp 73), (cp 67), m8, m8] (sp 1 8 [m8, m8] st (sp 19 4 [] (sp 15 10 [(cp 29), (cp 79)] st (sp 17 40 [(cp 61), m8, m8, (cp 61), (cp 103), m8, m8, (pm 1381), (pm 701), m8, m8, (pm 311), (cp 23), m8, m8, (cp 53)] st ov)) ov)) ov) ov)) ov) ov)⟩
  (bn 134085416 ⟨[(2, []), (4, []), (4, []), (2, []), (2, []), (4, []), (6, []), (12, []), (30, []), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (2, []), (6, []), (6, []), (2, [])], (sp 12 6 [(cp 5)] st (sp 10 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 17 16 [(cp 31), m8, m8, (cp 31)] st (sp 4 12 [(cp 5), (pm 7), (cp 37), (cp 23)] (sp 3 16 [m8, m8, (pm 181), (cp 23), m8, m8] st (sp 0 16 [m8, m8, (cp 73), (cp 67), m8, m8] (sp 18 4 [] st ov) ov)) (sp 3 16 [m8, m8, (pm 181), (cp 23), m8, m8] (sp 0 16 [m8, m8, (cp 73), (cp 67), m8, m8] (sp 18 4 [] st ov) ov) ov))) (sp 17 16 [(cp 31), m8, m8, (cp 31)] (sp 4 12 [(cp 5), (pm 7), (cp 37), (cp 23)] (sp 3 16 [m8, m8, (pm 181), (cp 23), m8, m8] (sp 0 16 [m8, m8, (cp 73), (cp 67), m8, m8] st (sp 18 4 [] st ov)) ov) ov) ov)))⟩ be be)
  be)

theorem shard260_ok : checkFixedMaxPrimeShard 103 71 13 shard260State shard260Certs true true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness107Cert
