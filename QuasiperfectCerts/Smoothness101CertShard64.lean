import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `64` (`P^+(N) = 97`, `P_2^+(N) >= 67`, 11 leaves).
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

def shard64State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89],
    chosen := [19, 13, 11, 5, 97],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 5,
    eNum := 1317745,
    eDen := 829440,
    uNum := 1317745,
    uDen := 829440,
    lNum := 14941855974213504518874981909090009022999148111462067,
    lDen := 9405116644996640131905637174323551504819843401890625,
    mask := 90,
    bit := 128 }

noncomputable def shard64Certs : BTree SubsetStraddleCert :=
  (bn 26849128 ⟨[(2, []), (4, []), (2, []), (4, []), (30, []), (6, []), (2, []), (2, []), (22, []), (4, []), (16, []), (6, []), (16, []), (6, []), (2, [])], (sp 7 6 [(cp 11)] st (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 13 16 [(cp 31), m8, m8, (cp 71)] st (sp 2 12 [(cp 11), (pm 7), (pm 37), (cp 23)] st (sp 0 8 [m8, m8] (sp 14 8 [m8, m8] (sp 9 12 [(cp 29), (cp 19), (cp 11)] st ov) ov) ov)))))⟩
  (bn 12500328 ⟨[(4, []), (2, []), (2, []), (4, []), (6, []), (12, []), (6, []), (2, []), (30, []), (2, []), (22, []), (16, []), (6, []), (16, []), (6, []), (2, [])], (sp 9 6 [(cp 11)] st (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 14 16 [(cp 31), m8, m8, (cp 71)] st (sp 2 12 [(cp 11), (pm 7), (cp 37), (pm 23)] (sp 1 16 [m8, m8, (cp 19), (pm 23), m8, m8] st ov) ov)) (sp 14 16 [(cp 31), m8, m8, (cp 71)] (sp 2 12 [(cp 11), (pm 7), (cp 37), (pm 23)] (sp 1 16 [m8, m8, (cp 19), (pm 23), m8, m8] (sp 15 8 [m8, m8] st ov) ov) ov) ov)))⟩
  (bn 11253608 ⟨[(4, []), (2, []), (4, []), (12, []), (30, []), (6, []), (2, []), (30, []), (22, []), (4, []), (16, []), (6, []), (16, []), (6, []), (2, [])], (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 13 16 [(cp 19), m8, m8, (cp 11)] st (sp 1 16 [m8, m8, (cp 19), (cp 23), m8, m8] st (sp 14 8 [m8, m8] st ov))) (sp 13 16 [(cp 19), m8, m8, (cp 11)] (sp 1 16 [m8, m8, (cp 19), (cp 23), m8, m8] st ov) ov))⟩
  (bn 5029736 ⟨[(4, []), (4, []), (6, []), (6, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (6, []), (16, []), (6, []), (2, [])], (sp 6 6 [(cp 11)] st (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 12 16 [(cp 31), m8, m8, (cp 31)] st ov) ov))⟩ be be)
  be)
  (bn 23535464 ⟨[(2, []), (4, []), (2, []), (6, []), (12, []), (30, []), (30, []), (2, []), (22, []), (4, []), (16, []), (6, []), (16, []), (6, []), (2, [])], (sp 7 6 [(cp 11)] st (sp 13 16 [(cp 31), m8, m8, (cp 31)] (sp 2 16 [m8, m8, (cp 19), (cp 23), m8, m8] st (sp 0 16 [m8, m8, (cp 73), (cp 11), m8, m8] (sp 14 8 [m8, m8] st ov) ov)) ov))⟩
  (bn 20369256 ⟨[(2, []), (2, []), (2, []), (6, []), (12, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (22, []), (4, []), (16, []), (6, []), (16, []), (6, []), (2, [])], (sp 7 6 [(cp 11)] (sp 13 16 [(cp 31), m8, m8, (cp 71)] (sp 2 12 [(cp 11), (pm 7), (pm 37), (cp 23)] (sp 1 16 [m8, m8, (cp 19), (cp 23), m8, m8] st (sp 0 16 [m8, m8, (cp 73), (cp 11), m8, m8] st (sp 14 8 [m8, m8] st ov))) (sp 1 16 [m8, m8, (cp 19), (cp 23), m8, m8] (sp 0 16 [m8, m8, (cp 73), (cp 11), m8, m8] st (sp 14 8 [m8, m8] (sp 9 12 [(cp 29), (cp 19), (cp 11)] st ov) ov)) ov)) ov) ov)⟩ be be)
  be))
  (bn 30244200 ⟨[(2, []), (4, []), (4, []), (4, []), (6, []), (30, []), (4, []), (2, []), (30, []), (2, []), (22, []), (16, []), (6, []), (16, []), (6, []), (2, [])], (sp 9 6 [(cp 11)] (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] (sp 14 16 [(cp 31), m8, m8, (cp 31)] st ov) ov) ov)⟩
  (bn 29732712 ⟨[(2, []), (4, []), (4, []), (6, []), (30, []), (6, []), (2, []), (2, []), (22, []), (4, []), (16, []), (6, []), (16, []), (6, []), (2, [])], (sp 7 6 [(cp 11)] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 13 16 [(cp 31), m8, m8, (cp 31)] st (sp 0 8 [m8, m8] st (sp 14 8 [m8, m8] st ov))) (sp 13 16 [(cp 31), m8, m8, (cp 31)] (sp 0 8 [m8, m8] (sp 14 8 [m8, m8] st ov) ov) ov)) ov)⟩
  (bn 26983784 ⟨[(2, []), (4, []), (2, []), (4, []), (12, []), (30, []), (6, []), (2, []), (30, []), (2, []), (22, []), (16, []), (6, []), (16, []), (6, []), (2, [])], (sp 9 6 [(cp 11)] (sp 7 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 14 16 [(cp 31), m8, m8, (cp 71)] st ov)) ov)⟩ be be)
  be)
  (bn 32388968 ⟨[(2, []), (4, []), (4, []), (2, []), (4, []), (6, []), (12, []), (2, []), (30, []), (22, []), (4, []), (16, []), (6, []), (16, []), (6, []), (2, [])], (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 14 16 [(cp 19), m8, m8, (cp 11)] (sp 3 16 [m8, m8, (cp 19), (cp 23), m8, m8] st (sp 0 16 [m8, m8, (cp 73), (cp 67), m8, m8] (sp 15 8 [m8, m8] st (sp 10 12 [(cp 29), (cp 79), (cp 11)] st ov)) ov)) ov) ov)⟩
  (bn 31563624 ⟨[(2, []), (4, []), (4, []), (2, []), (30, []), (6, []), (30, []), (2, []), (22, []), (4, []), (16, []), (6, []), (16, []), (6, []), (2, [])], (sp 7 6 [(cp 11)] st ov)⟩ be be)
  be)))

theorem shard64_ok : checkFixedMaxPrimeShard 97 67 11 shard64State shard64Certs = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness101Cert
