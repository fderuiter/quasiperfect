import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `102` (`P^+(N) = 101`, `P_2^+(N) >= 67`, 8 leaves).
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

def shard102State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
    chosen := [19, 17, 13, 5, 101],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v17Fixed2 := false,
    count := 5,
    eNum := 2120495,
    eDen := 1382400,
    uNum := 2120495,
    uDen := 1382400,
    lNum := 313738850705471791874308024108347551585844773042995486940870451548139383742423582487419574491430703483,
    lDen := 204536273711130943932855339734929414847841046499038288005508904006511412308121784753965554953104515625,
    mask := 114,
    bit := 128 }

noncomputable def shard102Certs : BTree SubsetStraddleCert :=
  (bn 116457360 ⟨[(2, []), (2, []), (4, []), (2, []), (2, []), (4, []), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (10, [(cp 19)]), (6, []), (6, []), (30, [])], (sp 9 6 [(cp 5)] (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 15 16 [(cp 19), m8, m8, (cp 31)] st (sp 4 12 [(cp 5), (pm 7), (cp 37), (cp 23)] (sp 3 16 [m8, m8, (cp 19), (cp 23), m8, m8] (sp 1 16 [m8, m8, (cp 73), (cp 67), m8, m8] st (sp 0 8 [m8, m8] st (sp 11 10 [(cp 29), (cp 19)] st (sp 14 40 [(pm 61), m8, m8, (pm 61), (pm 103), m8, m8, (pm 1381), (pm 701), m8, m8, (pm 311), (cp 23), m8, m8, (cp 79)] st (sp 6 12 [m8, (cp 19), m8] st ov))))) (sp 1 16 [m8, m8, (cp 73), (cp 67), m8, m8] (sp 0 8 [m8, m8] (sp 11 10 [(cp 29), (cp 19)] st ov) ov) ov)) ov)) (sp 15 16 [(cp 19), m8, m8, (cp 31)] (sp 4 12 [(cp 5), (pm 7), (cp 37), (cp 23)] (sp 3 16 [m8, m8, (cp 19), (cp 23), m8, m8] (sp 1 16 [m8, m8, (cp 73), (cp 67), m8, m8] (sp 0 8 [m8, m8] st ov) ov) ov) ov) ov)) ov)⟩
  (bn 98156432 ⟨[(2, []), (4, []), (4, []), (2, []), (4, []), (6, []), (10, [(cp 43), (cp 19)]), (4, []), (30, []), (2, []), (22, []), (4, []), (16, []), (10, [(cp 19)]), (6, []), (6, []), (30, [])], (sp 9 6 [(cp 5)] st ov)⟩
  (bn 95338384 ⟨[(2, []), (4, []), (4, []), (2, []), (6, []), (12, []), (30, []), (4, []), (30, []), (2, []), (22, []), (4, []), (16, []), (10, [(cp 19)]), (6, []), (6, []), (30, [])], (sp 9 6 [(cp 5)] st ov)⟩
  (bn 74446736 ⟨[(2, []), (2, []), (2, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (30, []), (2, []), (4, []), (16, []), (10, [(cp 19)]), (6, []), (6, []), (30, [])], (sp 10 6 [(cp 5)] (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 15 16 [(cp 19), m8, m8, (cp 31)] (sp 2 12 [(cp 5), (pm 7), (cp 37), (cp 23)] (sp 1 16 [m8, m8, (cp 19), (cp 23), m8, m8] st (sp 0 8 [m8, m8] st (sp 11 10 [(pm 29), (cp 19)] st ov))) (sp 1 16 [m8, m8, (cp 19), (cp 23), m8, m8] (sp 0 8 [m8, m8] st ov) ov)) ov) ov) ov)⟩ be be)
  be)
  (bn 107863952 ⟨[(2, []), (2, []), (2, []), (2, []), (6, []), (12, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (2, []), (22, []), (4, []), (16, []), (10, [(cp 19)]), (6, []), (6, []), (30, [])], (sp 9 6 [(cp 5)] st (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 15 16 [(cp 19), m8, m8, (cp 31)] st (sp 3 12 [(cp 5), (pm 7), (pm 37), (cp 23)] (sp 2 16 [m8, m8, (cp 19), (cp 23), m8, m8] (sp 1 10 [m8, m8, (cp 73)] (sp 0 8 [m8, m8] st ov) ov) ov) ov))))⟩ be be))
  (bn 125738896 ⟨[(2, []), (2, []), (4, []), (2, []), (2, []), (4, []), (6, []), (12, []), (30, []), (4, []), (2, []), (22, []), (4, []), (16, []), (10, [(cp 19)]), (6, []), (6, []), (30, [])], (sp 10 6 [(cp 5)] st (sp 16 16 [(cp 19), m8, m8, (cp 31)] (sp 4 12 [(cp 5), (pm 7), (pm 37), (cp 23)] (sp 3 16 [m8, m8, (cp 19), (cp 23), m8, m8] st (sp 1 16 [m8, m8, (cp 73), (cp 67), m8, m8] st (sp 0 8 [m8, m8] st ov))) (sp 3 16 [m8, m8, (cp 19), (cp 23), m8, m8] (sp 1 16 [m8, m8, (cp 73), (cp 67), m8, m8] st (sp 0 8 [m8, m8] st ov)) ov)) ov))⟩
  (bn 121616272 ⟨[(2, []), (2, []), (4, []), (2, []), (4, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (30, []), (2, []), (4, []), (16, []), (10, [(cp 19)]), (6, []), (6, []), (30, [])], (sp 11 6 [(cp 5)] (sp 16 16 [(cp 19), m8, m8, (cp 31)] st (sp 3 12 [(cp 5), (pm 7), (cp 37), (cp 23)] (sp 1 8 [m8, m8] st (sp 0 8 [m8, m8] st ov)) ov)) ov)⟩ be be)
  (bn 130350992 ⟨[(2, []), (2, []), (4, []), (4, []), (2, []), (12, []), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (10, [(cp 19)]), (6, []), (6, []), (30, [])], (sp 9 6 [(cp 5)] (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 15 16 [(cp 19), m8, m8, (cp 31)] (sp 4 16 [m8, m8, (cp 19), (cp 23), m8, m8] st (sp 1 10 [m8, m8, (cp 73)] st (sp 0 8 [m8, m8] st ov))) ov)) ov)⟩ be be)))

theorem shard102_ok : checkFixedMaxPrimeShard 101 67 13 shard102State shard102Certs true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness103Cert
