import Quasiperfect.Kernel.SecondLargestCore
/-! Auto-generated pure-kernel second-largest prime factor shard `59` (`B = 71`, 4 leaves).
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

def shard59State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67],
    chosen := [17, 7, 5],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 3,
    eNum := 595,
    eDen := 384,
    uNum := 595,
    uDen := 384,
    lNum := 16794843617,
    lDen := 10842015625,
    mask := 38,
    bit := 128 }

private noncomputable def s59l0 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (6, []), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (2, []), (4, []), (6, [])], (pi [pr 2 [] (sp 10 8 [m8, m8] st ov)])⟩
private noncomputable def s59l1 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (2, []), (30, []), (2, []), (22, []), (4, []), (2, []), (4, []), (6, [])], (ssp 10 8 [m8, m8] (ssp 11 10 [(cp 29), (cp 37)] (pi [pr 4 [] ov, pc 3, pc 17, pc 23, pc 3, pc 13, pc 5, pc 3, pc 7]) (pi [pr 6 [] (sp 8 6 [(cp 5)] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov) ov) ov), pc 3, pc 5, pr 40 [] (sp 8 6 [(cp 5)] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov)) ov), pc 3, pc 19, pc 7, pc 3, pr 6 [] (sp 8 6 [(cp 5)] st (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov)))])) (ssp 11 10 [(cp 29), (cp 37)] (pi [pc 3, pr 4 [] (sp 8 6 [(cp 5)] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov) ov) ov), pc 19, pc 3, pr 2 [] (sp 8 6 [(cp 5)] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov)) ov), pc 5, pc 3, pr 6 [] (sp 8 6 [(cp 5)] st (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov) ov)), pr 18 [] (sp 8 6 [(cp 5)] st (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov) ov)), pc 3, pc 5, pr 18 [] (sp 8 6 [(cp 5)] st (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov)))]) (pi [pr 18 [] (sp 8 6 [(cp 5)] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 13 16 [(cp 31), m8, m8, (cp 31)] (sp 10 10 [(cp 29), (cp 7)] st ov) ov) ov) ov), pc 3, pc 13, pr 30 [] (sp 8 6 [(cp 5)] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov)) ov), pc 3, pr 2 [] (sp 8 6 [(cp 5)] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov)) ov), pr 28 [] (sp 8 6 [(cp 5)] st ov), pc 3, pc 7, pc 5, pc 3, pc 17])))⟩
private noncomputable def s59l2 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (4, []), (30, []), (2, []), (22, []), (4, []), (2, []), (4, []), (6, [])], (ssp 10 8 [m8, m8] (pi [pc 3, pc 7, pr 28 [] (sp 12 10 [(cp 29), (cp 37)] (sp 8 6 [(cp 5)] st (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov)) ov), pc 3, pc 5, pr 2 [] (sp 12 10 [(cp 29), (cp 37)] st (sp 8 6 [(cp 5)] st ov)), pc 3]) (pi [pc 3, pr 2 [] (sp 12 10 [(cp 29), (cp 37)] (sp 8 6 [(cp 5)] st ov) ov), pc 5, pc 3, pr 4 [] (sp 12 10 [(cp 29), (cp 37)] st (sp 8 6 [(cp 5)] (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov) ov)), pc 19, pc 3]))⟩
private noncomputable def s59l3 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (4, []), (2, []), (2, []), (22, []), (4, []), (2, []), (4, []), (6, [])], (pi [pr 16 [] ov, pc 5, pc 3, pr 4 [] (sp 11 8 [m8, m8] st ov), pr 16 [] (sp 11 8 [m8, m8] st (sp 12 10 [(cp 29), (pm 37)] (sp 8 6 [(cp 5)] st (sp 7 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 13 16 [(cp 31), m8, m8, (cp 181)] st ov) ov)) ov)), pc 3])⟩

noncomputable def shard59Certs : BTree SecondLargestSubsetCert :=
  (bn 1040024 s59l2 (bn 1031832 s59l1 (bn 261784 s59l0 be be) be) (bn 1044120 s59l3 be be))

theorem shard59_ok :
    checkSecondLargestShard 103 204 103 13 shard59State shard59Certs = true :=
  rfl

end UALBF.QPN.SecondLargest.SecondLargest71Cert
