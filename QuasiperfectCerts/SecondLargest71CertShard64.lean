import Quasiperfect.Kernel.SecondLargestCore
/-! Auto-generated pure-kernel second-largest prime factor shard `64` (`B = 71`, 5 leaves).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl` (zero `sorry`, zero `native_decide`). -/

namespace UALBF.QPN.SecondLargest.SecondLargest71Cert

open UALBF.QPN.SmoothnessStraddle
open UALBF.QPN.SecondLargest

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

private abbrev m8 := ExpWitness.mod8
private abbrev m3 := ExpWitness.mod3
private abbrev cp := ExpWitness.coprime
private abbrev pm := ExpWitness.primeMod8
private abbrev cy := UALBF.QPN.ReflectiveCertCore.ExpWitness.cyclotomic
private abbrev st := StraddleTree.starve
private abbrev ov := StraddleTree.overflow
private abbrev sp := StraddleTree.split
private abbrev pc := PCandidateCert.composite
private abbrev pr := PCandidateCert.primeRefute
private abbrev sst := SecondLargestTree.starve
private abbrev sov := SecondLargestTree.overflow
private abbrev pi := SecondLargestTree.pInterval
private abbrev ssp := SecondLargestTree.split
private abbrev bn := @BTree.node SecondLargestSubsetCert
private abbrev be : BTree SecondLargestSubsetCert := BTree.empty

def shard64State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67],
    chosen := [19, 17, 11, 5],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 4,
    eNum := 17765,
    eDen := 11520,
    uNum := 17765,
    uDen := 11520,
    lNum := 92273546797353183439370413438881242702000369,
    lDen := 59849213360716206289066448709507637144515625,
    mask := 106,
    bit := 128 }

private noncomputable def s64l0 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (6, []), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (16, []), (6, [])], (ssp 11 10 [m8, m8, (cp 19)] (ssp 7 6 [(cp 11)] (ssp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] (ssp 13 16 [(cp 31), m8, m8, (cp 31)] (pi [pr 2 [] ov, pc 5, pc 3]) (pi [pc 3, pr 2 [] (sp 10 12 [(cp 29), (cp 19), (cp 11)] st ov), pr 4 [] (sp 10 12 [(cp 29), (cp 19), (cp 11)] st ov)])) (ssp 13 16 [(cp 31), m8, m8, (cp 31)] (pi [pr 2 [] (sp 10 12 [(cp 29), (cp 19), (cp 11)] st ov), pc 29, pc 3]) (pi [pc 61, pr 4 [] (sp 10 12 [(cp 29), (cp 19), (cp 11)] st ov), pc 3]))) (ssp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] (ssp 13 16 [(cp 31), m8, m8, (cp 31)] (pi [pc 43, pc 13, pc 3, pc 11]) (pi [pc 3, pr 2 [] (sp 10 12 [(cp 29), (cp 19), (cp 11)] st ov), pc 5, pc 3])) (ssp 13 16 [(cp 31), m8, m8, (cp 31)] (pi [pc 3, pc 37, pr 6 [] (sp 10 12 [(cp 29), (cp 19), (cp 11)] st ov), pc 3]) (pi [pc 3, pc 17, pc 19, pc 3, pc 5])))) sov)⟩
private noncomputable def s64l1 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (6, []), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (16, []), (6, [])], (ssp 11 10 [m8, m8, (cp 19)] (pi [pr 36 [] ov, pc 7, pc 3, pc 11, pc 5, pc 3, pr 2 [] (sp 8 6 [(cp 11)] st (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 14 16 [(cp 31), m8, m8, (cp 31)] st ov)))]) (pi [pc 11, pc 3, pr 10 [] (sp 8 6 [(cp 11)] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 14 16 [(cp 31), m8, m8, (cp 31)] st ov)) ov), pr 4 [] (sp 8 6 [(cp 11)] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 14 16 [(cp 31), m8, m8, (cp 31)] st ov)) ov), pc 3, pc 17, pc 23, pc 3]))⟩
private noncomputable def s64l2 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (16, []), (6, [])], (pi [pc 7, pc 3, pc 13, pr 2 [] (sp 12 10 [m8, m8, (cp 19)] st ov), pc 3, pr 4 [] (sp 12 10 [m8, m8, (cp 19)] st ov), pr 6 [] (sp 12 10 [m8, m8, (cp 19)] st (sp 8 6 [(cp 11)] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 14 16 [(cp 31), m8, m8, (cp 31)] st ov)) ov)), pc 3])⟩
private noncomputable def s64l3 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (16, []), (6, [])], (pi [pr 6 [] ov, pc 3, pc 5, pr 16 [] (sp 12 10 [m8, m8, (cp 19)] st (sp 8 6 [(cp 11)] st ov))])⟩
private noncomputable def s64l4 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (4, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (16, []), (6, [])], (pi [pc 3, pr 16 [] (sp 12 10 [m8, m8, (cp 19)] st ov), pc 7])⟩

noncomputable def shard64Certs : BTree SecondLargestSubsetCert :=
  (bn 1015720 s64l2 (bn 982952 s64l1 (bn 917416 s64l0 be be) be) (bn 1040296 s64l4 (bn 1032104 s64l3 be be) be))

theorem shard64_ok :
    checkSecondLargestShard 103 204 103 13 shard64State shard64Certs = true :=
  rfl

end UALBF.QPN.SecondLargest.SecondLargest71Cert
