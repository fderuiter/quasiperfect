import Quasiperfect.Kernel.SecondLargestCore
/-! Auto-generated pure-kernel second-largest prime factor shard `39` (`B = 71`, 34 leaves).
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

def shard39State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67],
    chosen := [17, 13, 11, 7, 5],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := true,
    count := 5,
    eNum := 85085,
    eDen := 46080,
    uNum := 692835,
    uDen := 376320,
    lNum := 90330740831877189079842883920459,
    lDen := 49074629013390105993697345140625,
    mask := 62,
    bit := 128 }

private noncomputable def s39l0 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (6, []), (2, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (ssp 4 8 [m8, m8] (ssp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (pi [pc 3, pc 7, pc 5, pc 3, pc 13, pr 2 [] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov), pc 3, pc 5, pc 7, pc 3, pr 2 [] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov), pr 4 [] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov), pc 3, pr 2 [] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov), pr 2 [] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov)]) (pi [pr 6 [] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov), pc 5, pc 3, pr 4 [] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov), pc 19, pc 3, pc 5, pc 11, pc 3, pr 2 [] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov), pc 17, pc 3, pc 37, pc 7, pc 3])) (ssp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (ssp 8 16 [(cy 3 31), m8, m8, (cp 11)] (pi [pc 3]) (pi [])) (ssp 8 16 [(cy 3 31), m8, m8, (cp 11)] (pi []) (pi []))))⟩
private noncomputable def s39l1 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (6, []), (4, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (ssp 4 8 [m8, m8] (pi [pr 40 [] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov), pc 3]) (pi [pc 3, pr 2 [] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov), pr 28 [] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov)]))⟩
private noncomputable def s39l2 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (6, []), (2, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (ssp 4 8 [m8, m8] (pi [pc 3, pc 11, pc 5, pc 3, pr 2 [] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pr 4 [] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov)), pc 3, pc 5, pc 19]) (pi [pc 3, pc 7, pc 31, pc 3, pc 5, pr 2 [] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov) ov), pc 3, pr 4 [] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov)), pc 7, pc 3, pr 2 [] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov)), pc 11, pc 3]))⟩
private noncomputable def s39l3 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (6, []), (4, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (ssp 4 8 [m8, m8] (pi [pc 3, pr 12 [] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov)]) (pi [pr 16 [] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov), pc 3]))⟩
private noncomputable def s39l4 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (4, []), (2, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (ssp 4 8 [m8, m8] (pi [pc 3, pc 23, pr 6 [] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov) ov), pc 3, pr 2 [] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov) ov), pr 4 [] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 3, pr 2 [] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov)), pc 5, pc 3]) (pi [pc 5, pc 13, pc 3, pr 2 [] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov) ov), pr 2 [] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov) ov), pc 3, pc 17, pr 2 [] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov) ov), pc 3, pc 7, pc 5, pc 3, pr 2 [] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov)), pr 4 [] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov)), pc 3, pc 5]))⟩
private noncomputable def s39l5 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (6, []), (30, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (ssp 4 8 [m8, m8] (ssp 8 16 [(cy 3 31), m8, m8, (cp 11)] (pi []) (pi [pr 2 [] ov])) (ssp 8 16 [(cy 3 31), m8, m8, (cp 11)] (pi []) (pi [])))⟩
private noncomputable def s39l6 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (6, []), (2, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (pi [pr 16 [] (sp 5 8 [m8, m8] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov) ov) ov), pc 3, pr 6 [] (sp 5 8 [m8, m8] st ov), pc 11, pc 3, pc 17, pc 5, pc 3, pc 7, pr 28 [] (sp 5 8 [m8, m8] st ov), pc 3, pc 5])⟩
private noncomputable def s39l7 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (6, []), (4, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (pi [pc 3, pr 16 [] (sp 5 8 [m8, m8] st ov), pc 5, pc 3, pr 2 [] (sp 5 8 [m8, m8] st ov), pr 2 [] (sp 5 8 [m8, m8] st ov)])⟩
private noncomputable def s39l8 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (30, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (pi [pc 11, pc 7, pc 3, pr 16 [] (sp 5 8 [m8, m8] st ov), pr 6 [] (sp 5 8 [m8, m8] st ov), pc 3, pr 2 [] (sp 5 8 [m8, m8] st ov), pc 5, pc 3, pr 4 [] (sp 5 8 [m8, m8] st ov), pc 19, pc 3, pc 5, pr 4 [] (sp 5 8 [m8, m8] st (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov))])⟩
private noncomputable def s39l9 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (2, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (pi [pc 3, pr 4 [] (sp 5 8 [m8, m8] st ov), pr 16 [] (sp 5 8 [m8, m8] st ov), pc 3])⟩
private noncomputable def s39l10 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (4, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (pi [pc 3, pr 6 [] (sp 5 8 [m8, m8] st ov), pr 6 [] (sp 5 8 [m8, m8] st ov)])⟩
private noncomputable def s39l11 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (6, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (pi [pr 10 [] ov, pc 5])⟩
private noncomputable def s39l12 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (4, []), (2, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (ssp 4 8 [m8, m8] (ssp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (pi [pc 3, pc 11, pr 2 [] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov), pc 3, pc 23, pc 5, pc 3, pr 2 [] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov), pc 17, pc 3, pc 5, pc 13, pc 3]) (pi [pc 3, pr 4 [] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov), pr 6 [] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov), pc 3, pr 2 [] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov), pc 5, pc 3, pr 2 [] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov), pc 11, pc 3, pc 5, pr 2 [] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov), pc 3])) (ssp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (ssp 8 16 [(cy 3 31), m8, m8, (cp 11)] (pi []) (pi [])) (ssp 8 16 [(cy 3 31), m8, m8, (cp 11)] (pi [pc 5]) (pi []))))⟩
private noncomputable def s39l13 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (6, []), (30, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (ssp 4 8 [m8, m8] (ssp 8 16 [(cy 3 31), m8, m8, (cp 11)] (ssp 5 40 [(cy 3 61), m8, m8, (cy 3 61), (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), (cy 3 61), m8, m8, (cp 53)] (pi [pc 3]) (pi [pc 5])) (ssp 5 40 [(cy 3 61), m8, m8, (cy 3 61), (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), (cy 3 61), m8, m8, (cp 53)] (pi [pc 5, pc 3, pc 17, pc 19, pc 3, pc 5, pc 79]) (pi [pc 23, pc 223, pc 3, pc 101, pc 7, pc 3, pr 2 [] (sp 1 24 [m8, (cp 7), m8, (cy 13 79), m8, (cy 17 239), m8, (cp 7), m8] st ov)]))) sov)⟩
private noncomputable def s39l14 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (6, []), (2, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (ssp 4 8 [m8, m8] (pi [pc 5, pr 4 [] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov) ov)]) (pi [pc 5, pr 30 [] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov))]))⟩
private noncomputable def s39l15 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (6, []), (4, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (pi [pr 16 [] ov, pc 7, pc 3, pr 4 [] (sp 5 8 [m8, m8] st ov), pc 5, pc 3, pr 16 [] (sp 5 8 [m8, m8] st ov), pr 2 [] (sp 5 8 [m8, m8] st ov)])⟩
private noncomputable def s39l16 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (4, []), (2, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (ssp 4 8 [m8, m8] (pi [pc 3, pc 13]) (pi [pc 3, pc 11, pr 2 [] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st (sp 9 22 [(cy 3 31), m8, m8, (cp 11), (cp 409), m8, m8] st ov))]))⟩
private noncomputable def s39l17 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (6, []), (30, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (ssp 4 8 [m8, m8] (pi [pc 3, pr 30 [] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov)]) (pi [pc 5, pc 3, pr 10 [] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov)]))⟩
private noncomputable def s39l18 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (6, []), (2, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (pi [pc 3, pc 5, pc 7, pc 3, pc 13, pr 2 [] (sp 5 8 [m8, m8] st ov)])⟩
private noncomputable def s39l19 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (6, []), (4, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (pi [pc 3, pr 16 [] (sp 5 8 [m8, m8] st ov), pc 5, pc 3])⟩
private noncomputable def s39l20 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (30, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (pi [pr 4 [] (sp 5 8 [m8, m8] st ov), pr 6 [] (sp 5 8 [m8, m8] st ov), pc 3, pr 16 [] (sp 5 8 [m8, m8] st ov), pc 5, pc 3])⟩
private noncomputable def s39l21 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (2, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (pi [pc 3, pc 11])⟩
private noncomputable def s39l22 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (4, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (pi [pc 11, pc 3])⟩
private noncomputable def s39l23 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (4, []), (30, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (ssp 4 8 [m8, m8] (ssp 8 16 [(cy 3 31), m8, m8, (cp 11)] (pi []) (pi [])) (ssp 8 16 [(cy 3 31), m8, m8, (cp 11)] (pi []) (pi [])))⟩
private noncomputable def s39l24 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (4, []), (2, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (pi [pc 3, pr 2 [] (sp 5 8 [m8, m8] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov)) ov), pr 16 [] (sp 5 8 [m8, m8] st ov), pc 3, pr 6 [] (sp 5 8 [m8, m8] st ov), pc 11, pc 3, pc 17, pc 5, pc 3, pc 7, pr 28 [] (sp 5 8 [m8, m8] st (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov) ov)), pc 3])⟩
private noncomputable def s39l25 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (6, []), (30, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (ssp 4 8 [m8, m8] (pi [pc 5]) (pi [pc 3, pr 16 [] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov)]))⟩
private noncomputable def s39l26 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (6, []), (2, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (pi [pr 12 [] (sp 5 8 [m8, m8] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov) ov) ov), pr 16 [] (sp 5 8 [m8, m8] st ov), pc 3, pr 30 [] (sp 5 8 [m8, m8] st ov), pr 2 [] (sp 5 8 [m8, m8] st (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st (sp 9 16 [(cy 3 31), m8, m8, (cp 11)] st ov)))])⟩
private noncomputable def s39l27 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (6, []), (4, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (pi [pr 16 [] (sp 5 8 [m8, m8] st ov), pc 3, pc 7])⟩
private noncomputable def s39l28 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (30, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (pi [pc 3, pc 7, pc 5, pc 3, pc 11])⟩
private noncomputable def s39l29 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (2, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (pi [pr 16 [] (sp 5 8 [m8, m8] st ov), pc 7])⟩
private noncomputable def s39l30 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (4, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (pi [pr 10 [] ov, pc 5])⟩
private noncomputable def s39l31 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (2, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (ssp 4 8 [m8, m8] (pi [pc 3, pc 17, pr 2 [] (sp 4 6 [(cp 11)] (sp 9 16 [(cp 31), m8, m8, (cp 31)] st ov) ov), pc 3, pc 5, pc 7, pc 3, pr 18 [] (sp 4 6 [(cp 11)] st ov), pr 4 [] (sp 4 6 [(cp 11)] st (sp 9 16 [(cp 31), m8, m8, (cp 31)] st ov)), pc 3]) (pi [pr 4 [] ov, pc 7, pc 3, pc 5, pr 2 [] (sp 4 6 [(cp 11)] st ov), pc 3, pc 17, pr 6 [] (sp 4 6 [(cp 11)] st ov), pc 3, pc 11, pr 4 [] (sp 4 6 [(cp 11)] st (sp 9 16 [(cp 31), m8, m8, (cp 31)] st ov)), pc 3, pr 2 [] (sp 4 6 [(cp 11)] st (sp 9 16 [(cp 31), m8, m8, (cp 31)] st ov))]))⟩
private noncomputable def s39l32 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (pi [pc 5, pc 3])⟩
private noncomputable def s39l33 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (2, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (pi [pr 2 [] ov, pc 3])⟩

noncomputable def shard39Certs : BTree SecondLargestSubsetCert :=
  (bn 692474 s39l17 (bn 463098 s39l8 (bn 418042 s39l4 (bn 368890 s39l2 (bn 246010 s39l1 (bn 237818 s39l0 be be) be) (bn 377082 s39l3 be be)) (bn 434426 s39l6 (bn 430330 s39l5 be be) (bn 442618 s39l7 be be))) (bn 626938 s39l13 (bn 491770 s39l11 (bn 475386 s39l10 (bn 467194 s39l9 be be) be) (bn 614650 s39l12 be be)) (bn 639226 s39l15 (bn 631034 s39l14 be be) (bn 680186 s39l16 be be)))) (bn 827642 s39l26 (bn 737530 s39l22 (bn 725242 s39l20 (bn 704762 s39l19 (bn 696570 s39l18 be be) be) (bn 729338 s39l21 be be)) (bn 811258 s39l24 (bn 807162 s39l23 be be) (bn 823546 s39l25 be be))) (bn 868602 s39l30 (bn 856314 s39l28 (bn 835834 s39l27 be be) (bn 860410 s39l29 be be)) (bn 921850 s39l32 (bn 919802 s39l31 be be) (bn 925946 s39l33 be be)))))

theorem shard39_ok :
    checkSecondLargestShard 103 204 103 13 shard39State shard39Certs = true :=
  rfl

end UALBF.QPN.SecondLargest.SecondLargest71Cert
