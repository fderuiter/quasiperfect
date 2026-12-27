import Quasiperfect.Kernel.SecondLargestCore
/-! Auto-generated pure-kernel second-largest prime factor shard `48` (`B = 71`, 46 leaves).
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

def shard48State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67],
    chosen := [19, 13, 11, 7, 5],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 5,
    eNum := 95095,
    eDen := 51840,
    uNum := 95095,
    uDen := 51840,
    lNum := 4402244512861262875498982258058390162345704623982881,
    lDen := 2400009040773401313285730136629912547887389096390625,
    mask := 94,
    bit := 128 }

private noncomputable def s48l0 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (4, []), (2, []), (16, []), (6, []), (16, []), (4, []), (6, [])], (pi [pc 3, pr 36 [] (sp 8 10 [(cy 7 29), (cp 19)] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (sp 9 16 [(cp 19), m8, m8, (cp 11)] st ov) ov) ov), pc 7, pc 3, pc 11, pc 5, pc 3, pr 2 [] (sp 8 10 [(cy 7 29), (cp 19)] st (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (sp 9 16 [(cp 19), m8, m8, (cp 11)] st ov) ov)), pc 13, pc 3])⟩
private noncomputable def s48l1 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (6, []), (30, []), (16, []), (6, []), (16, []), (4, []), (6, [])], (ssp 7 10 [(cy 7 29), (cp 37)] (pi [pc 3, pc 13, pr 12 [] (sp 9 16 [(cp 19), m8, m8, (cp 11)] st ov)]) (pi [pc 5, pc 3, pr 4 [] (sp 9 16 [(cp 19), m8, m8, (cp 11)] st ov), pc 7]))⟩
private noncomputable def s48l2 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (6, []), (2, []), (16, []), (6, []), (16, []), (4, []), (6, [])], (pi [pr 2 [] ov, pr 2 [] (sp 8 10 [(cy 7 29), (cp 19)] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st (sp 9 16 [(cp 19), m8, m8, (cp 11)] st ov)) ov), pc 3])⟩
private noncomputable def s48l3 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (6, []), (4, []), (16, []), (6, []), (16, []), (4, []), (6, [])], (pi [pc 3])⟩
private noncomputable def s48l4 : SecondLargestSubsetCert := ⟨[(6, []), (6, []), (4, []), (2, []), (16, []), (6, []), (16, []), (4, []), (6, [])], (ssp 7 10 [(cy 7 29), (cp 19)] (ssp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (ssp 8 16 [(cp 19), m8, m8, (cp 11)] (pi [pc 3]) (pi [])) (ssp 8 16 [(cp 19), m8, m8, (cp 11)] (pi []) (pi [pc 11]))) (ssp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (ssp 8 16 [(cp 19), m8, m8, (cp 11)] (pi [pc 11]) (pi [])) (ssp 8 16 [(cp 19), m8, m8, (cp 11)] (pi [pr 4 [] (sp 6 40 [(cp 61), m8, m8, (cp 61), (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), (cp 61), m8, m8, (cp 61)] st ov)]) (pi [pc 3]))))⟩
private noncomputable def s48l5 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (4, []), (2, []), (16, []), (6, []), (16, []), (4, []), (6, [])], (pi [pc 3, pc 7, pr 22 [] (sp 8 10 [(cy 7 29), (cp 19)] st ov), pc 3, pc 13, pr 4 [] (sp 8 10 [(cy 7 29), (cp 19)] st (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st (sp 9 16 [(cp 19), m8, m8, (cp 11)] st ov)))])⟩
private noncomputable def s48l6 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (6, []), (30, []), (16, []), (6, []), (16, []), (4, []), (6, [])], (pi [pc 3, pc 7, pr 12 [] (sp 8 10 [(cy 7 29), (cp 37)] st ov), pc 3, pr 4 [] (sp 8 10 [(cy 7 29), (cp 37)] st ov), pc 5, pc 3, pr 30 [] (sp 8 10 [(cy 7 29), (cp 37)] st ov), pc 7, pc 3])⟩
private noncomputable def s48l7 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (6, []), (2, []), (16, []), (6, []), (16, []), (4, []), (6, [])], (pi [pr 36 [] ov, pc 3, pc 5])⟩
private noncomputable def s48l8 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (6, []), (4, []), (16, []), (6, []), (16, []), (4, []), (6, [])], (pi [pc 3])⟩
private noncomputable def s48l9 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (2, []), (30, []), (16, []), (6, []), (16, []), (4, []), (6, [])], (ssp 7 10 [(cy 7 29), (cp 37)] (ssp 2 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (pi [pc 11, pc 3, pc 29, pr 2 [] (sp 9 16 [(cp 19), m8, m8, (cp 11)] st ov), pc 3, pc 7, pc 5, pc 3, pr 4 [] (sp 9 16 [(cp 19), m8, m8, (cp 11)] st ov), pc 13, pc 3]) (pi [pc 7, pc 3, pc 31, pc 19, pc 3, pr 6 [] (sp 9 16 [(cp 19), m8, m8, (cp 11)] st ov), pr 2 [] (sp 9 16 [(cp 19), m8, m8, (cp 11)] st ov), pc 3, pr 4 [] (sp 9 16 [(cp 19), m8, m8, (cp 11)] st ov), pc 5, pc 3])) (ssp 2 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (pi [pc 17, pc 5, pc 3, pc 19, pc 7, pc 3, pc 5, pc 23, pc 3, pr 2 [] (sp 9 16 [(cp 19), m8, m8, (cp 11)] st ov), pc 29, pc 3]) (pi [pc 37, pc 3, pr 6 [] (sp 9 16 [(cp 19), m8, m8, (cp 11)] st ov), pc 5, pc 3, pc 7, pr 6 [] (sp 9 16 [(cp 19), m8, m8, (cp 11)] st ov), pc 3, pc 5, pc 19, pc 3, pc 13, pc 7])))⟩
private noncomputable def s48l10 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (4, []), (30, []), (16, []), (6, []), (16, []), (4, []), (6, [])], (pi [pc 3, pc 5, pc 11, pc 3, pr 10 [] (sp 8 10 [(cy 7 29), (cp 37)] st ov), pr 4 [] (sp 8 10 [(cy 7 29), (cp 37)] st ov), pc 3, pc 17, pc 23, pc 3])⟩
private noncomputable def s48l11 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (4, []), (2, []), (16, []), (6, []), (16, []), (4, []), (6, [])], (pi [pc 5, pc 7])⟩
private noncomputable def s48l12 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (6, []), (30, []), (16, []), (6, []), (16, []), (4, []), (6, [])], (pi [pr 12 [] ov, pc 11, pc 3])⟩
private noncomputable def s48l13 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (6, []), (2, []), (16, []), (6, []), (16, []), (4, []), (6, [])], (pi [pr 6 [] ov, pr 6 [] (sp 8 10 [(cy 7 29), (cp 19)] st ov)])⟩
private noncomputable def s48l14 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (6, []), (4, []), (16, []), (6, []), (16, []), (4, []), (6, [])], (pi [pr 2 [] ov, pc 3])⟩
private noncomputable def s48l15 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (2, []), (16, []), (6, []), (16, []), (4, []), (6, [])], (ssp 7 10 [(cy 7 29), (cp 19)] (ssp 3 6 [(cp 11)] (pi [pr 2 [] ov, pc 7, pc 3, pc 5, pr 2 [] (sp 9 16 [(cp 31), m8, m8, (cp 31)] st ov), pc 3]) (pi [pc 7, pc 31, pc 3, pc 5, pr 2 [] (sp 9 16 [(cp 31), m8, m8, (cp 31)] st ov), pc 3])) (ssp 3 6 [(cp 11)] (pi [pr 2 [] ov, pc 5, pc 3, pc 23, pr 2 [] (sp 9 16 [(cp 31), m8, m8, (cp 31)] st ov), pc 3, pc 5]) (pi [pc 3, pr 4 [] (sp 9 16 [(cp 31), m8, m8, (cp 31)] st ov), pr 6 [] (sp 9 16 [(cp 31), m8, m8, (cp 31)] st ov), pc 3, pc 5, pc 13, pc 3])))⟩
private noncomputable def s48l16 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (30, []), (16, []), (6, []), (16, []), (4, []), (6, [])], (pi [pc 5, pr 16 [] (sp 8 10 [(cy 7 29), (cp 37)] st ov)])⟩
private noncomputable def s48l17 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (2, []), (16, []), (6, []), (16, []), (4, []), (6, [])], (pi [pr 6 [] ov])⟩
private noncomputable def s48l18 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (4, []), (2, []), (16, []), (6, []), (16, []), (4, []), (6, [])], (pi [pr 16 [] ov, pc 3, pc 5, pr 2 [] (sp 8 10 [(cy 7 29), (cp 19)] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st (sp 9 16 [(cp 19), m8, m8, (cp 11)] st ov)) ov), pc 3, pc 7, pc 11, pc 3, pr 4 [] (sp 8 10 [(cy 7 29), (cp 19)] st ov), pc 19, pc 3, pr 2 [] (sp 8 10 [(cy 7 29), (cp 19)] st (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (sp 9 16 [(cp 19), m8, m8, (cp 11)] st ov) ov)), pc 5, pc 3, pr 6 [] (sp 8 10 [(cy 7 29), (cp 19)] st (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st (sp 9 16 [(cp 19), m8, m8, (cp 11)] st ov)))])⟩
private noncomputable def s48l19 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (2, []), (30, []), (16, []), (6, []), (16, []), (4, []), (6, [])], (ssp 7 10 [(cy 7 29), (cp 37)] (ssp 2 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (ssp 8 16 [(cp 19), m8, m8, (cp 11)] (pi []) (pi [])) (ssp 8 16 [(cp 19), m8, m8, (cp 11)] (pi [pc 43]) (pi []))) (ssp 2 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (ssp 8 16 [(cp 19), m8, m8, (cp 11)] (pi []) (pi [])) (ssp 8 16 [(cp 19), m8, m8, (cp 11)] (pi [pc 7]) (pi [pr 2 [] ov]))))⟩
private noncomputable def s48l20 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (4, []), (30, []), (16, []), (6, []), (16, []), (4, []), (6, [])], (ssp 7 10 [(cy 7 29), (cp 37)] (pi [pc 11, pr 2 [] (sp 9 16 [(cp 19), m8, m8, (cp 11)] st ov), pc 3, pr 6 [] (sp 9 16 [(cp 19), m8, m8, (cp 11)] st ov)]) (pi [pc 3, pr 16 [] (sp 9 16 [(cp 19), m8, m8, (cp 11)] st ov), pc 19, pc 3]))⟩
private noncomputable def s48l21 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (4, []), (2, []), (16, []), (6, []), (16, []), (4, []), (6, [])], (pi [pr 2 [] (sp 8 10 [(cy 7 29), (cp 19)] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st (sp 9 16 [(cp 19), m8, m8, (cp 11)] st ov)) ov), pr 2 [] (sp 8 10 [(cy 7 29), (cp 19)] st ov), pc 3])⟩
private noncomputable def s48l22 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (6, []), (30, []), (16, []), (6, []), (16, []), (4, []), (6, [])], (pi [pc 3, pc 7, pc 17, pc 3])⟩
private noncomputable def s48l23 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (6, []), (2, []), (16, []), (6, []), (16, []), (4, []), (6, [])], (pi [pc 7, pr 12 [] (sp 8 10 [(cy 7 29), (cp 19)] st (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st (sp 9 16 [(cp 19), m8, m8, (cp 11)] st ov)))])⟩
private noncomputable def s48l24 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (6, []), (4, []), (16, []), (6, []), (16, []), (4, []), (6, [])], (pi [pc 3, pr 10 [] (sp 8 10 [(cy 7 29), (cp 19)] st ov)])⟩
private noncomputable def s48l25 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (2, []), (30, []), (16, []), (6, []), (16, []), (4, []), (6, [])], (pi [pc 19, pr 4 [] (sp 8 10 [(cy 7 29), (cp 37)] (sp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st (sp 9 16 [(cp 19), m8, m8, (cp 11)] st ov)) ov), pc 3, pr 4 [] (sp 8 10 [(cy 7 29), (cp 37)] st ov), pc 5, pc 3, pr 2 [] (sp 8 10 [(cy 7 29), (cp 37)] st (sp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (sp 9 16 [(cp 19), m8, m8, (cp 11)] st ov) ov)), pc 11, pc 3])⟩
private noncomputable def s48l26 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (4, []), (30, []), (16, []), (6, []), (16, []), (4, []), (6, [])], (pi [pc 3, pr 6 [] (sp 8 10 [(cy 7 29), (cp 37)] st ov), pc 5, pc 3])⟩
private noncomputable def s48l27 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (4, []), (2, []), (16, []), (6, []), (16, []), (4, []), (6, [])], (pi [pr 12 [] (sp 8 10 [(cy 7 29), (cp 19)] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (sp 9 16 [(cp 19), m8, m8, (cp 11)] st ov) ov) ov), pc 3])⟩
private noncomputable def s48l28 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (6, []), (2, []), (16, []), (6, []), (16, []), (4, []), (6, [])], (ssp 7 10 [(cy 7 29), (cp 19)] (ssp 3 6 [(cp 11)] (ssp 8 16 [(cp 31), m8, m8, (cp 31)] (pi [pr 4 [] ov]) (pi [pr 2 [] ov, pc 37])) (ssp 8 16 [(cp 31), m8, m8, (cp 31)] (pi [pc 47]) (pi [pc 3, pc 17]))) (ssp 3 6 [(cp 11)] (ssp 8 16 [(cp 31), m8, m8, (cp 31)] (pi [pc 43, pc 3, pc 5, pc 11]) (pi [pc 7, pc 3, pr 6 [] (sp 6 40 [(cy 3 61), m8, m8, (cy 3 61), (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), (cy 3 61), m8, m8, (cy 3 61)] st ov), pr 2 [] (sp 6 40 [(cy 3 61), m8, m8, (cy 3 61), (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), (cy 3 61), m8, m8, (cy 3 61)] st ov), pc 3, pr 4 [] (sp 6 40 [(cy 3 61), m8, m8, (cy 3 61), (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), (cy 3 61), m8, m8, (cy 3 61)] st ov)])) (ssp 8 16 [(cp 31), m8, m8, (cp 31)] (ssp 5 40 [(cy 3 61), m8, m8, (cy 3 61), (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), (cy 3 61), m8, m8, (cy 3 61)] (pi [pc 11, pc 3, pc 7]) (pi [pr 2 [] ov, pc 3, pc 29])) (ssp 5 40 [(cy 3 61), m8, m8, (cy 3 61), (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), (cy 3 61), m8, m8, (cy 3 61)] (ssp 0 24 [m8, (cp 31), m8, (cy 13 79), m8, (cy 17 239), m8, (cp 31), m8] (pi [pc 3, pc 5, pc 11, pc 3, pc 7, pc 19, pc 3, pc 37, pc 13, pc 3, pr 2 [] (sp 8 12 [] st ov), pc 5, pc 3]) (pi [pc 3, pc 43, pc 17, pc 3, pr 2 [] (sp 8 12 [] st ov), pc 23, pc 3, pc 7, pc 5, pc 3, pc 211, pc 389, pc 3, pc 5])) (ssp 0 24 [m8, (cp 31), m8, (cy 13 79), m8, (cy 17 239), m8, (cp 31), m8] (pi [pc 5, pr 4 [] (sp 8 12 [] (sp 4 12 [(pm 3637), (cy 11 23)] st ov) ov), pc 3, pc 17, pr 2 [] (sp 8 12 [] st ov), pc 3, pc 137, pc 11, pc 3, pc 337, pc 5, pc 3, pc 7, pc 19]) (pi [pc 11, pc 7, pc 3, pr 4 [] (sp 8 12 [] st ov), pr 6 [] (sp 8 12 [] st ov), pc 3, pr 2 [] (sp 8 12 [] st ov), pc 5, pc 3, pc 389, pc 151, pc 3, pc 5, pr 2 [] (sp 8 12 [] st (sp 4 12 [(pm 3637), (cy 11 23)] (sp 8 16 [(cp 31)] st (sp 3 10 [(cp 19)] st (sp 9 22 [m8, m8] st ov))) ov))]))))))⟩
private noncomputable def s48l29 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (6, []), (30, []), (16, []), (6, []), (16, []), (4, []), (6, [])], (pi [pc 3, pc 5])⟩
private noncomputable def s48l30 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (6, []), (2, []), (16, []), (6, []), (16, []), (4, []), (6, [])], (pi [pc 3])⟩
private noncomputable def s48l31 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (6, []), (4, []), (16, []), (6, []), (16, []), (4, []), (6, [])], (pi [pr 4 [] ov])⟩
private noncomputable def s48l32 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (22, []), (16, []), (6, []), (16, []), (4, []), (6, [])], (ssp 7 10 [(cp 29), (cp 19)] (ssp 8 16 [(cp 19), m8, m8, (cp 11)] (pi []) (pi [pc 5])) (ssp 8 16 [(cp 19), m8, m8, (cp 11)] (pi [pc 11]) (pi [pr 4 [] (sp 6 40 [(cy 3 61), m8, m8, (cy 3 61), (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), (cy 3 61), m8, m8, (cp 53)] st ov)])))⟩
private noncomputable def s48l33 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (2, []), (16, []), (6, []), (16, []), (4, []), (6, [])], (pi [pr 16 [] ov, pc 17, pc 3, pc 5, pr 30 [] (sp 8 10 [(cy 7 29), (cp 19)] (sp 4 6 [(cp 11)] st (sp 9 16 [(cp 31), m8, m8, (cp 31)] st ov)) ov), pc 3, pr 10 [] (sp 8 10 [(cy 7 29), (cp 19)] st (sp 4 6 [(cp 11)] (sp 9 16 [(cp 31), m8, m8, (cp 31)] st ov) ov)), pc 13, pc 3])⟩
private noncomputable def s48l34 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (30, []), (16, []), (6, []), (16, []), (4, []), (6, [])], (pi [pr 2 [] (sp 8 10 [(cy 7 29), (cp 37)] st ov)])⟩
private noncomputable def s48l35 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (2, []), (30, []), (16, []), (6, []), (16, []), (4, []), (6, [])], (pi [pc 3, pr 2 [] (sp 8 10 [(cy 7 29), (cp 37)] (sp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st (sp 9 16 [(cp 19), m8, m8, (cp 11)] st ov)) ov), pc 5, pc 3, pr 4 [] (sp 8 10 [(cy 7 29), (cp 37)] st (sp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (sp 9 16 [(cp 19), m8, m8, (cp 11)] st ov) ov))])⟩
private noncomputable def s48l36 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (4, []), (30, []), (16, []), (6, []), (16, []), (4, []), (6, [])], (pi [pc 3, pr 12 [] (sp 8 10 [(cy 7 29), (cp 37)] st ov), pc 11])⟩
private noncomputable def s48l37 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (4, []), (2, []), (16, []), (6, []), (16, []), (4, []), (6, [])], (pi [pr 6 [] ov, pr 6 [] (sp 8 10 [(cy 7 29), (cp 19)] st (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st (sp 9 16 [(cp 19), m8, m8, (cp 11)] st ov)))])⟩
private noncomputable def s48l38 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (6, []), (2, []), (16, []), (6, []), (16, []), (4, []), (6, [])], (ssp 7 10 [(cy 7 29), (cp 19)] (ssp 3 6 [(cp 11)] (pi [pr 2 [] (sp 9 16 [(cp 31), m8, m8, (cp 31)] st ov), pr 4 [] (sp 9 16 [(cp 31), m8, m8, (cp 31)] st ov), pc 3, pr 2 [] (sp 9 16 [(cp 31), m8, m8, (cp 31)] st ov), pr 2 [] (sp 9 16 [(cp 31), m8, m8, (cp 31)] st ov), pc 3, pr 6 [] (sp 9 16 [(cp 31), m8, m8, (cp 31)] st ov), pc 5, pc 3, pr 4 [] (sp 9 16 [(cp 31), m8, m8, (cp 31)] st ov), pc 19, pc 3, pc 5, pc 11, pc 3]) (pi [pr 2 [] (sp 9 16 [(cp 31), m8, m8, (cp 31)] st ov), pc 7, pc 3, pc 5, pr 2 [] (sp 9 16 [(cp 31), m8, m8, (cp 31)] st ov), pc 3, pr 4 [] (sp 9 16 [(cp 31), m8, m8, (cp 31)] st ov), pc 11, pc 3, pc 19, pr 4 [] (sp 9 16 [(cp 31), m8, m8, (cp 31)] st ov), pc 3, pr 2 [] (sp 9 16 [(cp 31), m8, m8, (cp 31)] st ov), pc 5, pc 3, pc 7])) (ssp 3 6 [(cp 11)] (ssp 8 16 [(cp 31), m8, m8, (cp 31)] (pi [pc 3]) (pi [])) (ssp 8 16 [(cp 31), m8, m8, (cp 31)] (pi [pc 17]) (pi [pc 3]))))⟩
private noncomputable def s48l39 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (6, []), (30, []), (16, []), (6, []), (16, []), (4, []), (6, [])], (pi [pr 2 [] (sp 8 10 [(cy 7 29), (cp 37)] st ov)])⟩
private noncomputable def s48l40 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (6, []), (2, []), (16, []), (6, []), (16, []), (4, []), (6, [])], (pi [pc 5])⟩
private noncomputable def s48l41 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (22, []), (16, []), (6, []), (16, []), (4, []), (6, [])], (ssp 7 10 [(cp 29), (cp 19)] (pi [pc 7, pc 5, pc 3, pr 4 [] (sp 9 16 [(cp 19), m8, m8, (cp 11)] st ov), pc 13, pc 3, pc 5, pc 7, pc 3, pc 31, pc 19]) (pi [pc 3, pc 5, pc 23, pc 3, pr 2 [] (sp 9 16 [(cp 19), m8, m8, (cp 11)] st ov), pc 29, pc 3, pr 2 [] (sp 9 16 [(cp 19), m8, m8, (cp 11)] st ov), pc 37, pc 3, pr 6 [] (sp 9 16 [(cp 19), m8, m8, (cp 11)] st ov), pc 5, pc 3]))⟩
private noncomputable def s48l42 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (2, []), (16, []), (6, []), (16, []), (4, []), (6, [])], (pi [pc 11, pc 3, pc 17, pc 5, pc 3, pc 7])⟩
private noncomputable def s48l43 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (30, []), (16, []), (6, []), (16, []), (4, []), (6, [])], (pi [pc 7])⟩
private noncomputable def s48l44 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (22, []), (16, []), (6, []), (16, []), (4, []), (6, [])], (pi [pc 3, pc 5, pr 4 [] (sp 8 10 [(cp 29), (cp 19)] st ov), pc 3, pc 7, pr 22 [] (sp 8 10 [(cp 29), (cp 19)] st (sp 9 16 [(cp 19), m8, m8, (cp 11)] st ov))])⟩
private noncomputable def s48l45 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (2, []), (16, []), (6, []), (16, []), (4, []), (6, [])], (pi [pr 30 [] ov, pr 2 [] (sp 8 10 [(cy 7 29), (cp 19)] st ov), pc 3])⟩

noncomputable def shard48Certs : BTree SecondLargestSubsetCert :=
  (bn 631160 s48l23 (bn 418168 s48l11 (bn 352632 s48l5 (bn 237944 s48l2 (bn 233848 s48l1 (bn 221560 s48l0 be be) be) (bn 319864 s48l4 (bn 246136 s48l3 be be) be)) (bn 377208 s48l8 (bn 369016 s48l7 (bn 364920 s48l6 be be) be) (bn 414072 s48l10 (bn 405880 s48l9 be be) be))) (bn 467320 s48l17 (bn 442744 s48l14 (bn 434552 s48l13 (bn 430456 s48l12 be be) be) (bn 463224 s48l16 (bn 461176 s48l15 be be) be)) (bn 610680 s48l20 (bn 602488 s48l19 (bn 582008 s48l18 be be) be) (bn 627064 s48l22 (bn 614776 s48l21 be be) be)))) (bn 799096 s48l35 (bn 692600 s48l29 (bn 676216 s48l26 (bn 668024 s48l25 (bn 639352 s48l24 be be) be) (bn 690552 s48l28 (bn 680312 s48l27 be be) be)) (bn 722296 s48l32 (bn 704888 s48l31 (bn 696696 s48l30 be be) be) (bn 725368 s48l34 (bn 723320 s48l33 be be) be))) (bn 853368 s48l41 (bn 821624 s48l38 (bn 811384 s48l37 (bn 807288 s48l36 be be) be) (bn 827768 s48l40 (bn 823672 s48l39 be be) be)) (bn 918904 s48l44 (bn 856440 s48l43 (bn 854392 s48l42 be be) be) (bn 919928 s48l45 be be)))))

theorem shard48_ok :
    checkSecondLargestShard 103 204 103 13 shard48State shard48Certs = true :=
  rfl

end UALBF.QPN.SecondLargest.SecondLargest71Cert
