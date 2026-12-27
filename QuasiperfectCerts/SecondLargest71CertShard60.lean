import Quasiperfect.Kernel.SecondLargestCore
/-! Auto-generated pure-kernel second-largest prime factor shard `60` (`B = 71`, 6 leaves).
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

def shard60State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67],
    chosen := [19, 7, 5],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 3,
    eNum := 665,
    eDen := 432,
    uNum := 665,
    uDen := 432,
    lNum := 16656214302779184175191542971,
    lDen := 10821059905872787868782515625,
    mask := 70,
    bit := 128 }

private noncomputable def s60l0 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (6, []), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (4, []), (6, [])], (ssp 11 10 [(cp 29), (cp 37)] (ssp 7 6 [(cp 5)] (pi [pc 7, pc 13, pc 3, pr 6 [] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov) ov), pc 17, pc 3, pc 11, pc 5, pc 3]) (pi [pc 3, pc 5, pc 19, pc 3, pr 6 [] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov) ov), pr 2 [] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov)), pc 3, pr 4 [] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov)), pr 6 [] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 13 16 [(cp 829), m8, m8, (cp 31)] st ov)), pc 3])) (ssp 7 6 [(cp 5)] (pi [pc 3, pc 7, pc 5, pc 3, pr 2 [] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov) ov), pc 29, pc 3, pc 5, pc 7, pc 3]) (pi [pc 3, pr 2 [] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov) ov), pr 4 [] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov) ov), pc 3, pr 2 [] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov) ov), pc 5, pc 3, pc 11, pc 13, pc 3])))⟩
private noncomputable def s60l1 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (6, []), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (4, []), (6, [])], (ssp 11 10 [(cp 29), (cp 37)] (pi [pr 40 [] ov, pc 3, pc 19, pc 7, pc 3, pr 6 [] (sp 8 6 [(cp 5)] st ov), pc 13, pc 3, pr 4 [] (sp 8 6 [(cp 5)] st (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov))), pc 5]) (pi [pc 5, pc 3, pr 10 [] (sp 8 6 [(cp 5)] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov) ov) ov), pr 16 [] (sp 8 6 [(cp 5)] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov)) ov), pc 3, pc 5, pr 2 [] (sp 8 6 [(cp 5)] st (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov) ov)), pc 3, pc 7, pc 11, pc 3]))⟩
private noncomputable def s60l2 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (6, []), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (4, []), (6, [])], (pi [pc 5, pc 3, pr 16 [] (sp 12 10 [(cp 29), (cp 37)] (sp 8 6 [(cp 5)] st (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov))) ov), pr 2 [] (sp 12 10 [(cp 29), (cp 37)] st (sp 8 6 [(cp 5)] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov)) ov)), pc 3])⟩
private noncomputable def s60l3 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (4, []), (6, [])], (pi [pc 7, pr 12 [] (sp 12 10 [(cp 29), (cp 37)] st (sp 8 6 [(cp 5)] st ov))])⟩
private noncomputable def s60l4 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (4, []), (6, [])], (pi [pc 11, pc 3])⟩
private noncomputable def s60l5 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (4, []), (30, []), (2, []), (22, []), (4, []), (16, []), (4, []), (6, [])], (pi [pr 4 [] (sp 12 10 [(cp 29), (cp 37)] (sp 8 6 [(cp 5)] st ov) ov)])⟩

noncomputable def shard60Certs : BTree SecondLargestSubsetCert :=
  (bn 1015576 s60l3 (bn 917272 s60l1 (bn 786200 s60l0 be be) (bn 982808 s60l2 be be)) (bn 1040152 s60l5 (bn 1031960 s60l4 be be) be))

theorem shard60_ok :
    checkSecondLargestShard 103 204 103 13 shard60State shard60Certs = true :=
  rfl

end UALBF.QPN.SecondLargest.SecondLargest71Cert
