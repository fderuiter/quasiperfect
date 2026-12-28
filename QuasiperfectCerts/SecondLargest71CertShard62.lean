import Quasiperfect.Kernel.SecondLargestCore
/-! Auto-generated pure-kernel second-largest prime factor shard `62` (`B = 71`, 22 leaves).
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

def shard62State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67],
    chosen := [17, 13, 11, 5],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 4,
    eNum := 12155,
    eDen := 7680,
    uNum := 12155,
    uDen := 7680,
    lNum := 1584749839155740159295489191587,
    lDen := 1001523041089593999871374390625,
    mask := 58,
    bit := 128 }

private noncomputable def s62l0 : SecondLargestSubsetCert := ⟨[(30, []), (6, []), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (2, []), (6, []), (16, []), (6, [])], (pi [pr 16 [] ov, pc 5, pc 3, pr 4 [] (sp 9 8 [m8, m8] st ov), pr 16 [] (sp 9 8 [m8, m8] st (sp 6 6 [(cp 11)] st (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 12 16 [(cp 31), m8, m8, (cp 181)] st ov) ov)))])⟩
private noncomputable def s62l1 : SecondLargestSubsetCert := ⟨[(12, []), (6, []), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (2, []), (6, []), (16, []), (6, [])], (pi [pc 3, pr 16 [] (sp 9 8 [m8, m8] st ov), pc 7])⟩
private noncomputable def s62l2 : SecondLargestSubsetCert := ⟨[(6, []), (6, []), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (2, []), (6, []), (16, []), (6, [])], (pi [pc 11, pc 3])⟩
private noncomputable def s62l3 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (6, []), (4, []), (2, []), (30, []), (22, []), (4, []), (2, []), (6, []), (16, []), (6, [])], (pi [pc 5, pc 3, pc 11, pr 36 [] (sp 10 8 [m8, m8] st ov), pc 3])⟩
private noncomputable def s62l4 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (6, []), (4, []), (2, []), (30, []), (2, []), (4, []), (2, []), (6, []), (16, []), (6, [])], (pi [pr 4 [] (sp 10 8 [m8, m8] (sp 8 6 [(cp 11)] st ov) ov), pc 3, pc 11])⟩
private noncomputable def s62l5 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (2, []), (6, []), (16, []), (6, [])], (pi [pr 2 [] (sp 9 8 [m8, m8] (sp 6 6 [(cp 11)] st (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 12 16 [(cp 31), m8, m8, (cp 31)] st ov) ov)) ov), pc 3])⟩
private noncomputable def s62l6 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (6, []), (4, []), (2, []), (2, []), (22, []), (4, []), (2, []), (6, []), (16, []), (6, [])], (ssp 9 8 [m8, m8] (ssp 6 6 [(cp 11)] (pi [pc 5, pc 3, pc 7, pc 31, pc 3, pc 5, pr 2 [] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pc 3, pr 4 [] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov)), pc 7, pc 3, pr 2 [] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov)), pc 11]) (pi [pc 3, pc 23, pr 2 [] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov) ov), pc 3, pc 5, pr 6 [] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov) ov), pc 3, pc 7, pc 17, pc 3, pc 19, pr 2 [] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov)), pc 3, pr 6 [] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov))])) (ssp 6 6 [(cp 11)] (ssp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] (pi [pc 3, pr 4 [] (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov), pc 29, pc 3, pr 2 [] (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov), pc 5, pc 3, pc 11, pr 2 [] (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov), pc 3]) (pi [pc 5, pc 17, pc 3, pc 7, pr 6 [] (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov), pc 3, pr 2 [] (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov), pc 23, pc 3, pr 2 [] (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov)])) (ssp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] (pi [pc 3, pc 5, pr 6 [] (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov), pc 3, pc 17, pc 11, pc 3, pc 29, pr 2 [] (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov), pc 3, pc 7]) (pi [pc 3, pr 4 [] (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov), pc 13, pc 3, pc 5, pc 7, pc 3, pc 31, pc 19, pc 3]))))⟩
private noncomputable def s62l7 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (6, []), (4, []), (2, []), (30, []), (22, []), (4, []), (2, []), (6, []), (16, []), (6, [])], (pi [pr 16 [] (sp 10 8 [m8, m8] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 13 16 [(cy 3 31), m8, m8, (cp 11)] st ov)) ov), pc 3, pc 7])⟩
private noncomputable def s62l8 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (6, []), (4, []), (2, []), (30, []), (2, []), (4, []), (2, []), (6, []), (16, []), (6, [])], (pi [pc 5, pc 3])⟩
private noncomputable def s62l9 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (6, []), (4, []), (2, []), (2, []), (22, []), (4, []), (2, []), (6, []), (16, []), (6, [])], (ssp 9 8 [m8, m8] (pi [pc 3, pc 7, pc 5, pc 3, pc 17, pr 2 [] (sp 7 6 [(cp 11)] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov)) ov), pc 3, pc 5, pc 7, pc 3, pr 18 [] (sp 7 6 [(cp 11)] st (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov))), pr 4 [] (sp 7 6 [(cp 11)] st (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov)))]) (ssp 6 6 [(cp 11)] (pi [pr 16 [] ov, pc 3, pc 23, pc 5, pc 3, pr 4 [] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov)), pc 7, pc 3]) (pi [pr 2 [] ov, pc 3, pc 17, pr 6 [] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov) ov), pc 3, pc 11, pr 4 [] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov)), pc 3])))⟩
private noncomputable def s62l10 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (6, []), (4, []), (2, []), (30, []), (22, []), (4, []), (2, []), (6, []), (16, []), (6, [])], (pi [pc 11, pc 5, pc 3])⟩
private noncomputable def s62l11 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (6, []), (4, []), (2, []), (30, []), (2, []), (4, []), (2, []), (6, []), (16, []), (6, [])], (pi [pr 4 [] ov, pr 6 [] (sp 10 8 [m8, m8] st ov), pc 3])⟩
private noncomputable def s62l12 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (6, []), (4, []), (30, []), (2, []), (22, []), (4, []), (2, []), (6, []), (16, []), (6, [])], (ssp 9 8 [m8, m8] (ssp 6 6 [(cp 11)] (pi [pc 7, pc 3, pr 4 [] (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov), pc 29, pc 3, pr 2 [] (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov), pc 5, pc 3, pc 11]) (pi [pr 2 [] ov, pc 3, pc 5, pr 6 [] (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov), pc 3, pc 17, pc 11, pc 3, pc 29, pr 2 [] (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov), pc 3])) (ssp 6 6 [(cp 11)] (ssp 12 16 [(cp 31), m8, m8, (cp 31)] (pi [pc 3]) (pi [pc 7])) (ssp 12 16 [(cp 31), m8, m8, (cp 31)] (pi [pc 31]) (pi []))))⟩
private noncomputable def s62l13 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (6, []), (4, []), (2, []), (2, []), (22, []), (4, []), (2, []), (6, []), (16, []), (6, [])], (pi [pr 10 [] (sp 10 8 [m8, m8] (sp 7 6 [(cp 11)] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov) ov) ov) ov), pr 28 [] (sp 10 8 [m8, m8] (sp 7 6 [(cp 11)] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov)) ov) ov), pc 3, pc 7, pc 17, pc 3, pr 6 [] (sp 10 8 [m8, m8] st ov), pc 5, pc 3, pc 13, pc 7, pc 3])⟩
private noncomputable def s62l14 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (6, []), (4, []), (2, []), (30, []), (22, []), (4, []), (2, []), (6, []), (16, []), (6, [])], (pi [pr 10 [] (sp 10 8 [m8, m8] st ov), pc 5])⟩
private noncomputable def s62l15 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (2, []), (30, []), (2, []), (22, []), (4, []), (2, []), (6, []), (16, []), (6, [])], (ssp 9 8 [m8, m8] (pi [pc 3, pr 36 [] (sp 7 6 [(cp 11)] (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 13 16 [(cp 31), m8, m8, (cp 31)] st (sp 9 12 [(cp 29), (cy 3 7), (cp 11)] (sp 11 40 [(cp 61), m8, m8, (cp 61), (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), (cp 61), m8, m8, (cp 61)] st ov) ov)) ov) ov), pc 7, pc 3, pc 11, pc 5, pc 3]) (pi [pc 3, pc 5, pc 11, pc 3, pr 10 [] (sp 7 6 [(cp 11)] st ov), pr 4 [] (sp 7 6 [(cp 11)] st (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov) ov)), pc 3, pc 17, pc 23]))⟩
private noncomputable def s62l16 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (4, []), (30, []), (2, []), (22, []), (4, []), (2, []), (6, []), (16, []), (6, [])], (pi [pc 3, pc 5, pr 28 [] (sp 10 10 [m8, m8, (cp 307)] (sp 7 6 [(cp 11)] st (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov)) ov), pc 3, pr 2 [] (sp 10 8 [m8, m8] st ov), pr 16 [] (sp 10 8 [m8, m8] st ov), pc 3, pr 6 [] (sp 10 8 [m8, m8] st ov), pc 11, pc 3, pc 17, pc 5, pc 3])⟩
private noncomputable def s62l17 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (4, []), (2, []), (2, []), (22, []), (4, []), (2, []), (6, []), (16, []), (6, [])], (pi [pr 2 [] (sp 10 8 [m8, m8] (sp 7 6 [(cp 11)] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov)) ov) ov), pc 13, pc 3, pr 16 [] (sp 10 8 [m8, m8] st (sp 7 6 [(cp 11)] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov)) ov))])⟩
private noncomputable def s62l18 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (30, []), (2, []), (22, []), (4, []), (2, []), (6, []), (16, []), (6, [])], (pi [pc 3, pr 12 [] (sp 10 8 [m8, m8] st ov), pr 16 [] (sp 10 8 [m8, m8] st ov), pc 3, pr 30 [] (sp 10 8 [m8, m8] st (sp 7 6 [(cp 11)] st (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov)))])⟩
private noncomputable def s62l19 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (2, []), (2, []), (22, []), (4, []), (2, []), (6, []), (16, []), (6, [])], (pi [pc 5, pr 2 [] (sp 10 8 [m8, m8] st ov)])⟩
private noncomputable def s62l20 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (4, []), (2, []), (22, []), (4, []), (2, []), (6, []), (16, []), (6, [])], (pi [pr 6 [] ov, pc 3])⟩
private noncomputable def s62l21 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (4, []), (2, []), (30, []), (2, []), (22, []), (2, []), (6, []), (16, []), (6, [])], (ssp 10 8 [m8, m8] (pi [pc 7, pc 3, pr 18 [] (sp 9 6 [(cp 11)] (sp 7 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (sp 14 16 [(cp 31), m8, m8, (cp 31)] st ov) ov) ov), pr 4 [] (sp 9 6 [(cp 11)] (sp 7 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st (sp 14 16 [(cp 31), m8, m8, (cp 31)] st ov)) ov), pc 3, pr 2 [] (sp 9 6 [(cp 11)] (sp 7 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st (sp 14 16 [(cp 31), m8, m8, (cp 31)] st ov)) ov), pc 11, pc 3, pr 16 [] (sp 9 6 [(cp 11)] st (sp 7 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (sp 14 16 [(cp 31), m8, m8, (cp 31)] st ov) ov)), pc 5, pc 3, pr 12 [] (sp 9 6 [(cp 11)] st (sp 7 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st (sp 14 16 [(cp 31), m8, m8, (cp 31)] st ov))), pr 16 [] (sp 9 6 [(cp 11)] st (sp 7 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st (sp 14 16 [(cp 31), m8, m8, (cp 31)] st ov)))]) (ssp 8 6 [(cp 11)] (pi [pc 17, pr 6 [] (sp 7 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (sp 14 16 [(cp 31), m8, m8, (cp 31)] st ov) ov), pc 3, pc 11, pr 4 [] (sp 7 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 3, pr 2 [] (sp 7 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st (sp 14 16 [(cp 31), m8, m8, (cp 31)] st ov)), pc 5]) (pi [pr 2 [] (sp 7 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (sp 14 16 [(cp 31), m8, m8, (cp 31)] st ov) ov), pc 3, pc 5, pr 6 [] (sp 7 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (sp 14 16 [(cp 31), m8, m8, (cp 31)] st ov) ov), pc 3, pr 2 [] (sp 7 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st (sp 14 16 [(cp 31), m8, m8, (cp 31)] st ov)), pc 7, pc 3])))⟩

noncomputable def shard62Certs : BTree SecondLargestSubsetCert :=
  (bn 916200 s62l11 (bn 589544 s62l5 (bn 327400 s62l2 (bn 196328 s62l1 (bn 130792 s62l0 be be) be) (bn 522984 s62l4 (bn 521960 s62l3 be be) be)) (bn 785128 s62l8 (bn 784104 s62l7 (bn 782056 s62l6 be be) be) (bn 915176 s62l10 (bn 913128 s62l9 be be) be))) (bn 1011432 s62l17 (bn 980712 s62l14 (bn 978664 s62l13 (bn 974568 s62l12 be be) be) (bn 1007336 s62l16 (bn 999144 s62l15 be be) be)) (bn 1036008 s62l20 (bn 1027816 s62l19 (bn 1023720 s62l18 be be) be) (bn 1047784 s62l21 be be))))

theorem shard62_ok :
    checkSecondLargestShard 103 204 103 13 shard62State shard62Certs = true :=
  rfl

end UALBF.QPN.SecondLargest.SecondLargest71Cert
