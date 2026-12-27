import Quasiperfect.Kernel.SecondLargestCore
/-! Auto-generated pure-kernel second-largest prime factor shard `47` (`B = 71`, 24 leaves).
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

def shard47State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67],
    chosen := [17, 13, 11, 7, 5],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 5,
    eNum := 85085,
    eDen := 46080,
    uNum := 85085,
    uDen := 46080,
    lNum := 4438884299475228186186665225635187,
    lDen := 2404656821656115193691169911890625,
    mask := 62,
    bit := 128 }

private noncomputable def s47l0 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (6, []), (2, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (ssp 4 8 [m8, m8] (ssp 7 10 [(cy 7 29), (pm 37)] (ssp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (ssp 8 16 [(cy 3 31), m8, m8, (cp 11)] (pi [pc 3]) (pi [])) (ssp 8 16 [(cy 3 31), m8, m8, (cp 11)] (pi []) (pi [pc 3]))) (ssp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (ssp 8 16 [(cy 3 31), m8, m8, (cp 11)] (pi []) (pi [pr 4 [] (sp 6 40 [(cp 61), m8, m8, (cp 61), (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), (cp 61), m8, m8, (cp 61)] st ov)])) (ssp 8 16 [(cy 3 31), m8, m8, (cp 11)] (pi []) (pi [pc 7])))) (ssp 7 10 [(cy 7 29), (pm 37)] (ssp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (ssp 8 16 [(cy 3 31), m8, m8, (cp 11)] (pi []) (pi [pr 2 [] ov])) (ssp 8 16 [(cy 3 31), m8, m8, (cp 11)] (pi [pc 7]) (pi [pc 7]))) (ssp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (ssp 8 16 [(cy 3 31), m8, m8, (cp 11)] (pi [pc 7, pc 37]) (pi [pc 3, pc 37])) (ssp 8 16 [(cy 3 31), m8, m8, (cp 11)] (pi [pc 31, pc 13]) (pi [pc 3, pc 5, pc 7])))))⟩
private noncomputable def s47l1 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (6, []), (4, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (ssp 4 8 [m8, m8] (ssp 7 10 [(cy 7 29), (pm 37)] (pi [pc 11, pr 2 [] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov), pc 3, pr 6 [] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov)]) (pi [pc 3, pr 16 [] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov), pc 19, pc 3])) (ssp 7 10 [(cy 7 29), (pm 37)] (pi [pc 3, pc 19, pc 11, pc 3, pc 5]) (pi [pc 5, pc 19, pc 3, pr 6 [] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov), pr 2 [] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov)])))⟩
private noncomputable def s47l2 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (30, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (ssp 4 8 [m8, m8] (ssp 7 10 [(cy 7 29), (cp 37)] (ssp 8 16 [(cy 3 31), m8, m8, (cp 11)] (pi [pr 6 [] (sp 6 40 [(cp 61), m8, m8, (cp 61), (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), (cp 61), m8, m8, (cp 61)] st ov)]) (pi [pc 7, pc 3])) (ssp 8 16 [(cy 3 31), m8, m8, (cp 11)] (ssp 5 40 [(cp 61), m8, m8, (cp 61), (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), (cp 61), m8, m8, (cp 61)] (pi [pc 5]) (pi [pc 109])) (ssp 5 40 [(cp 61), m8, m8, (cp 61), (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), (cp 61), m8, m8, (cp 61)] (pi [pc 3, pr 2 [] (sp 8 12 [] st ov), pc 251, pc 3, pc 5]) (pi [pc 19, pc 3, pc 5, pc 7])))) sov)⟩
private noncomputable def s47l3 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (2, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (ssp 4 8 [m8, m8] (pi [pc 3, pr 4 [] (sp 8 10 [(cy 7 29), (pm 37)] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov) ov) ov), pc 19, pc 3, pc 5, pr 4 [] (sp 8 10 [(cy 7 29), (pm 37)] st (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov))]) (pi [pc 5, pc 3, pr 16 [] (sp 8 10 [(cy 7 29), (pm 37)] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov)) ov), pc 17, pc 3, pc 5, pr 30 [] (sp 8 10 [(cy 7 29), (pm 37)] st (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov)))]))⟩
private noncomputable def s47l4 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (4, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (pi [pc 11, pc 3, pr 16 [] (sp 5 8 [m8, m8] (sp 8 10 [(cy 7 29), (pm 37)] st ov) ov), pc 7, pc 3, pr 4 [] (sp 5 8 [m8, m8] st ov), pc 5, pc 3, pr 16 [] (sp 5 8 [m8, m8] st (sp 8 10 [(cy 7 29), (pm 37)] st ov)), pr 2 [] (sp 5 8 [m8, m8] st (sp 8 10 [(cy 7 29), (pm 37)] st ov))])⟩
private noncomputable def s47l5 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (6, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (pi [pr 2 [] ov, pc 13, pc 3, pr 16 [] (sp 5 8 [m8, m8] st ov), pc 5])⟩
private noncomputable def s47l6 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (6, []), (4, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (ssp 4 8 [m8, m8] (ssp 7 10 [(cy 7 29), (pm 37)] (pi [pc 7, pc 3, pr 2 [] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov), pc 11, pc 3, pr 2 [] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov), pc 5]) (pi [pr 2 [] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov), pc 3, pc 17, pr 2 [] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov), pc 3, pc 7, pc 5])) (ssp 7 10 [(cy 7 29), (pm 37)] (pi [pr 6 [] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov), pc 3, pr 2 [] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov), pc 23, pc 3, pr 2 [] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov), pc 5, pc 3, pr 6 [] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov), pr 2 [] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov)]) (pi [pr 4 [] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov), pc 7, pc 3, pc 13, pc 5, pc 3, pr 2 [] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov), pr 2 [] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov), pc 3, pc 5, pr 2 [] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov), pc 3])))⟩
private noncomputable def s47l7 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (6, []), (2, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (ssp 4 8 [m8, m8] (pi [pc 5, pr 40 [] (sp 8 10 [(cy 7 29), (pm 37)] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov) ov) ov), pc 3, pc 19, pc 7, pc 3, pr 6 [] (sp 8 10 [(cy 7 29), (pm 37)] st ov), pc 13, pc 3, pr 4 [] (sp 8 10 [(cy 7 29), (pm 37)] st ov), pc 5, pc 3, pr 10 [] (sp 8 10 [(cy 7 29), (pm 37)] st (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov))), pr 16 [] (sp 8 10 [(cy 7 29), (pm 37)] st (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov)))]) (ssp 7 10 [(cy 7 29), (pm 37)] (pi [pr 30 [] ov, pc 3, pr 2 [] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov) ov), pr 28 [] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 3, pc 7]) (pi [pc 7, pc 3, pr 18 [] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov) ov), pr 4 [] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov)), pc 3, pr 2 [] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov))])))⟩
private noncomputable def s47l8 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (6, []), (4, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (ssp 4 8 [m8, m8] (pi [pc 5, pr 2 [] (sp 8 10 [(cy 7 29), (pm 37)] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov) ov), pc 3, pc 11, pc 7]) (pi [pc 19, pc 3, pc 5, pr 4 [] (sp 8 10 [(cy 7 29), (pm 37)] st ov), pc 3]))⟩
private noncomputable def s47l9 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (30, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (ssp 4 8 [m8, m8] (pi [pc 7, pc 3, pr 18 [] (sp 8 10 [(cy 7 29), (cp 37)] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov) ov), pr 4 [] (sp 8 10 [(cy 7 29), (cp 37)] st ov), pc 3, pr 2 [] (sp 8 10 [(cy 7 29), (cp 37)] st ov), pc 11, pc 3, pr 16 [] (sp 8 10 [(cy 7 29), (cp 37)] st ov), pc 5, pc 3, pr 12 [] (sp 8 10 [(cy 7 29), (cp 37)] st ov), pr 16 [] (sp 8 10 [(cy 7 29), (cp 37)] st ov), pc 3, pc 5, pc 23]) (ssp 7 10 [(cy 7 29), (cp 37)] (pi [pc 17, pr 6 [] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov), pc 3, pc 11]) (pi [pc 3, pc 13, pr 2 [] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov), pc 3])))⟩
private noncomputable def s47l10 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (2, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (pi [pr 16 [] ov, pc 5, pc 3, pr 2 [] (sp 5 8 [m8, m8] st ov), pr 2 [] (sp 5 8 [m8, m8] st ov), pc 3, pc 5, pc 13, pc 3])⟩
private noncomputable def s47l11 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (4, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (pi [pc 5, pc 11, pc 3, pr 12 [] (sp 5 8 [m8, m8] st ov), pr 16 [] (sp 5 8 [m8, m8] st (sp 8 10 [(cy 7 29), (pm 37)] st ov))])⟩
private noncomputable def s47l12 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (6, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (pi [pc 3, pr 10 [] (sp 5 8 [m8, m8] st ov), pr 4 [] (sp 5 8 [m8, m8] st (sp 8 10 [(cy 7 29), (pm 37)] st ov))])⟩
private noncomputable def s47l13 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (4, []), (2, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (ssp 4 8 [m8, m8] (ssp 7 10 [(cy 7 29), (pm 37)] (ssp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (ssp 8 16 [(cy 3 31), m8, m8, (cp 11)] (pi [pr 2 [] ov]) (pi [pc 3])) (ssp 8 16 [(cy 3 31), m8, m8, (cp 11)] (pi []) (pi []))) (ssp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (ssp 8 16 [(cy 3 31), m8, m8, (cp 11)] (pi []) (pi [])) (ssp 8 16 [(cy 3 31), m8, m8, (cp 11)] (pi [pc 31]) (pi [pr 2 [] ov])))) (ssp 7 10 [(cy 7 29), (pm 37)] (ssp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (ssp 8 16 [(cy 3 31), m8, m8, (cp 11)] (pi [pc 5]) (pi [pc 61])) (ssp 8 16 [(cy 3 31), m8, m8, (cp 11)] (pi [pc 3]) (pi [pc 31]))) (ssp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (ssp 8 16 [(cy 3 31), m8, m8, (cp 11)] (pi [pc 17]) (pi [pc 79])) (ssp 8 16 [(cy 3 31), m8, m8, (cp 11)] (pi [pc 59, pc 3]) (pi [pc 59, pr 2 [] (sp 6 40 [(cp 61), m8, m8, (cp 61), (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), (cp 61), m8, m8, (cp 61)] st ov)])))))⟩
private noncomputable def s47l14 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (6, []), (2, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (ssp 4 8 [m8, m8] (pi [pc 3, pr 12 [] (sp 8 10 [(cy 7 29), (pm 37)] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov) ov) ov), pr 40 [] (sp 8 10 [(cy 7 29), (pm 37)] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov)) ov), pc 3, pc 5, pc 7, pc 3, pr 16 [] (sp 8 10 [(cy 7 29), (pm 37)] st (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov)))]) (pi [pc 5, pr 16 [] (sp 8 10 [(cy 7 29), (pm 37)] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov) ov) ov), pc 3, pr 6 [] (sp 8 10 [(cy 7 29), (pm 37)] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov)) ov), pr 2 [] (sp 8 10 [(cy 7 29), (pm 37)] st ov), pc 3, pr 36 [] (sp 8 10 [(cy 7 29), (pm 37)] st ov), pc 7, pc 3, pc 11]))⟩
private noncomputable def s47l15 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (6, []), (4, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (pi [pr 28 [] (sp 5 8 [m8, m8] (sp 8 10 [(cy 7 29), (pm 37)] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov) ov) ov), pc 3, pc 7, pc 17, pc 3, pr 6 [] (sp 5 8 [m8, m8] st ov), pc 5, pc 3, pc 13, pc 7, pc 3, pc 5])⟩
private noncomputable def s47l16 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (30, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (ssp 4 8 [m8, m8] (pi [pc 7, pc 3, pc 11, pc 5, pc 3, pr 2 [] (sp 8 10 [(cy 7 29), (cp 37)] st ov), pc 13, pc 3]) (pi [pc 11, pc 3, pr 10 [] (sp 8 10 [(cy 7 29), (cp 37)] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov) ov), pr 4 [] (sp 8 10 [(cy 7 29), (cp 37)] st ov), pc 3, pc 17, pc 23, pc 3, pc 13, pc 5, pc 3]))⟩
private noncomputable def s47l17 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (2, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (pi [pc 3, pc 11, pr 36 [] (sp 5 8 [m8, m8] st ov), pc 3, pc 5, pc 7, pc 3])⟩
private noncomputable def s47l18 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (4, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (pi [pr 2 [] ov, pc 13, pc 3, pr 16 [] (sp 5 8 [m8, m8] st (sp 8 10 [(cy 7 29), (pm 37)] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov) ov)), pc 5])⟩
private noncomputable def s47l19 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (6, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (pi [pc 5, pr 2 [] (sp 5 8 [m8, m8] st ov), pc 3])⟩
private noncomputable def s47l20 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (pi [pc 5, pc 13, pc 3, pr 12 [] (sp 5 8 [m8, m8] st ov), pc 11, pc 3, pr 16 [] (sp 5 8 [m8, m8] st ov), pc 7, pc 3])⟩
private noncomputable def s47l21 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (2, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (pi [pc 3, pr 6 [] (sp 5 8 [m8, m8] (sp 8 10 [(cy 7 29), (pm 37)] st (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov))) ov), pr 6 [] (sp 5 8 [m8, m8] st ov), pc 3])⟩
private noncomputable def s47l22 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (4, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (pi [pr 2 [] (sp 5 8 [m8, m8] (sp 8 10 [(cy 7 29), (pm 37)] st ov) ov), pc 3])⟩
private noncomputable def s47l23 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (6, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (pi [pr 2 [] (sp 5 8 [m8, m8] st (sp 8 10 [(cy 7 29), (pm 37)] st ov))])⟩

noncomputable def shard47Certs : BTree SecondLargestSubsetCert :=
  (bn 753912 s47l12 (bn 639224 s47l6 (bn 467192 s47l3 (bn 442616 s47l1 (bn 434424 s47l0 be be) (bn 463096 s47l2 be be)) (bn 491768 s47l5 (bn 475384 s47l4 be be) be)) (bn 725240 s47l9 (bn 704760 s47l8 (bn 696568 s47l7 be be) be) (bn 737528 s47l11 (bn 729336 s47l10 be be) be))) (bn 868600 s47l18 (bn 835832 s47l15 (bn 827640 s47l14 (bn 811256 s47l13 be be) be) (bn 860408 s47l17 (bn 856312 s47l16 be be) be)) (bn 925944 s47l21 (bn 921848 s47l20 (bn 884984 s47l19 be be) be) (bn 950520 s47l23 (bn 934136 s47l22 be be) be))))

theorem shard47_ok :
    checkSecondLargestShard 103 204 103 13 shard47State shard47Certs = true :=
  rfl

end UALBF.QPN.SecondLargest.SecondLargest71Cert
