import Quasiperfect.Kernel.SmoothnessIncrementalCore
/-! Auto-generated pure-kernel incremental fixed-max-prime shard `113` (`P^+(N) = 101`, `P_2^+(N) >= 67`, 3 leaves).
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

def shard113State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97],
    chosen := [19, 13, 11, 7, 101],
    has3 := false,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    v17Fixed2 := false,
    count := 5,
    eNum := 1920919,
    eDen := 1296000,
    uNum := 1920919,
    uDen := 1296000,
    lNum := 306840207700946785813339052546489361345790779312708602508912295564003974388633131202985835478224571768409881,
    lDen := 207030373273318162694499267409154217433976068243594296081169652093389033879926612128984465695953658574559169,
    mask := 92,
    bit := 128 }

noncomputable def shard113Certs : BTree SubsetStraddleCert :=
  (bn 65003232 ⟨[(2, []), (4, []), (4, []), (2, []), (4, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (2, []), (22, []), (4, []), (16, []), (6, []), (16, []), (4, []), (30, [])], (sp 17 10 [(cp 29), (cp 19)] (sp 11 6 [(cp 11)] (sp 10 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov) ov)⟩
  (bn 28835552 ⟨[(4, []), (4, []), (2, []), (4, []), (12, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (6, []), (16, []), (4, []), (30, [])], (sp 16 10 [(cp 29), (cp 19)] (sp 10 6 [(cp 11)] st (sp 8 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 2 12 [(cp 11), (cp 7), (cp 37), (cp 23)] st ov))) ov)⟩ be be)
  (bn 85982944 ⟨[(2, []), (4, []), (4, []), (6, []), (12, []), (30, []), (10, [(cp 43), (cp 19)]), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (6, []), (16, []), (4, []), (30, [])], (sp 16 10 [(cp 29), (cp 19)] st (sp 10 6 [(cp 11)] st ov))⟩ be be))

theorem shard113_ok : checkFixedMaxPrimeShard 101 67 13 shard113State shard113Certs true = true :=
  rfl

end UALBF.QPN.SmoothnessStraddle.Smoothness103Cert
