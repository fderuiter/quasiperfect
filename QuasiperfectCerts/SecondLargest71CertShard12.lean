import Quasiperfect.Kernel.SecondLargestCore
/-! Auto-generated pure-kernel second-largest prime factor shard `12` (`B = 71`, 55 leaves).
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

def shard12State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67],
    chosen := [13, 3],
    has3 := true,
    has5 := false,
    v3Fixed4 := true,
    v7Fixed2 := false,
    count := 2,
    eNum := 39,
    eDen := 24,
    uNum := 1573,
    uDen := 972,
    lNum := 632714203,
    lDen := 390971529,
    mask := 17,
    bit := 128 }

private noncomputable def s12l0 : SecondLargestSubsetCert := ⟨[(6, []), (4, []), (2, []), (30, []), (4, []), (22, []), (4, []), (6, []), (4, [])], (pi [pr 10 [] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)])⟩
private noncomputable def s12l1 : SecondLargestSubsetCert := ⟨[(30, []), (4, []), (2, []), (30, []), (4, []), (22, []), (4, []), (6, []), (4, [])], (pi [pc 11])⟩
private noncomputable def s12l2 : SecondLargestSubsetCert := ⟨[(30, []), (6, []), (2, []), (30, []), (4, []), (22, []), (4, []), (6, []), (4, [])], (pi [pc 3])⟩
private noncomputable def s12l3 : SecondLargestSubsetCert := ⟨[(30, []), (6, []), (4, []), (30, []), (4, []), (22, []), (4, []), (6, []), (4, [])], (pi [])⟩
private noncomputable def s12l4 : SecondLargestSubsetCert := ⟨[(12, []), (4, []), (2, []), (30, []), (4, []), (22, []), (4, []), (6, []), (4, [])], (pi [pr 6 [] ov])⟩
private noncomputable def s12l5 : SecondLargestSubsetCert := ⟨[(12, []), (6, []), (2, []), (30, []), (4, []), (22, []), (4, []), (6, []), (4, [])], (pi [])⟩
private noncomputable def s12l6 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (6, []), (4, []), (2, []), (30, []), (4, []), (4, []), (6, []), (4, [])], (pi [pc 7, pc 13, pc 3, pr 6 [] (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pc 17])⟩
private noncomputable def s12l7 : SecondLargestSubsetCert := ⟨[(6, []), (4, []), (2, []), (30, []), (4, []), (22, []), (4, []), (6, []), (4, [])], (pi [pr 10 [] ov])⟩
private noncomputable def s12l8 : SecondLargestSubsetCert := ⟨[(6, []), (6, []), (2, []), (30, []), (4, []), (22, []), (4, []), (6, []), (4, [])], (pi [pr 4 [] ov])⟩
private noncomputable def s12l9 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (6, []), (4, []), (2, []), (30, []), (4, []), (4, []), (6, []), (4, [])], (pi [pr 40 [] (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pc 3, pc 19])⟩
private noncomputable def s12l10 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (6, []), (4, []), (2, []), (30, []), (22, []), (4, []), (6, []), (4, [])], (pi [pc 3, pr 6 [] (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pc 7, pc 3])⟩
private noncomputable def s12l11 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (6, []), (4, []), (2, []), (30, []), (4, []), (4, []), (6, []), (4, [])], (pi [pc 5])⟩
private noncomputable def s12l12 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (4, []), (2, []), (30, []), (22, []), (4, []), (6, []), (4, [])], (pi [pc 3])⟩
private noncomputable def s12l13 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (4, []), (2, []), (30, []), (4, []), (4, []), (6, []), (4, [])], (pi [pc 7])⟩
private noncomputable def s12l14 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (6, []), (2, []), (4, []), (22, []), (4, []), (6, []), (4, [])], (ssp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] (pi []) (pi [pr 4 [] ov]))⟩
private noncomputable def s12l15 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (6, []), (2, []), (30, []), (22, []), (4, []), (6, []), (4, [])], (pi [])⟩
private noncomputable def s12l16 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (6, []), (2, []), (30, []), (4, []), (4, []), (6, []), (4, [])], (pi [pc 11])⟩
private noncomputable def s12l17 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (6, []), (4, []), (4, []), (22, []), (4, []), (6, []), (4, [])], (pi [pc 7])⟩
private noncomputable def s12l18 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (6, []), (4, []), (30, []), (22, []), (4, []), (6, []), (4, [])], (pi [pc 3])⟩
private noncomputable def s12l19 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (6, []), (4, []), (30, []), (4, []), (4, []), (6, []), (4, [])], (pi [])⟩
private noncomputable def s12l20 : SecondLargestSubsetCert := ⟨[(4, []), (4, []), (2, []), (30, []), (4, []), (22, []), (4, []), (6, []), (4, [])], (pi [])⟩
private noncomputable def s12l21 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (6, []), (4, []), (2, []), (30, []), (22, []), (4, []), (6, []), (4, [])], (pi [pc 3, pr 2 [] (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pc 5, pc 3, pc 23, pr 4 [] (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pc 3])⟩
private noncomputable def s12l22 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (6, []), (4, []), (2, []), (30, []), (4, []), (4, []), (6, []), (4, [])], (pi [pc 7])⟩
private noncomputable def s12l23 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (6, []), (4, []), (2, []), (30, []), (22, []), (4, []), (6, []), (4, [])], (pi [pr 8 [] (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)])⟩
private noncomputable def s12l24 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (6, []), (4, []), (2, []), (30, []), (4, []), (4, []), (6, []), (4, [])], (pi [])⟩
private noncomputable def s12l25 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (4, []), (2, []), (4, []), (22, []), (4, []), (6, []), (4, [])], (ssp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] (ssp 7 10 [(cp 29), (cy 3 7)] (ssp 5 6 [] (pi [pr 4 [] (sp 9 40 [m3, m8, m8, m3, (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), m3, m8, m8, m3] (sp 4 12 [m8, m3, m8] (sp 1 24 [m8, m3, m8, (cy 13 79), m8, (cy 17 239), m8, m3, m8] st ov) ov) ov), pc 3, pc 7, pr 6 [] (sp 9 40 [m3, m8, m8, m3, (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), m3, m8, m8, m3] st ov), pc 3, pc 11, pc 5]) (pi [pc 3, pc 5, pr 4 [] (sp 9 40 [m3, m8, m8, m3, (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), m3, m8, m8, m3] (sp 4 12 [m8, m3, m8] st ov) ov), pc 3, pr 4 [] (sp 9 40 [m3, m8, m8, m3, (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), m3, m8, m8, m3] st ov), pc 79, pc 3, pc 127])) (ssp 5 6 [] (pi [pc 3, pr 6 [] (sp 9 40 [m3, m8, m8, m3, (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), m3, m8, m8, m3] (sp 4 12 [m8, m3, m8] st ov) ov), pc 83, pc 3, pc 13, pc 5, pc 3]) (pi [pc 5, pr 8 [] (sp 9 40 [m3, m8, m8, m3, (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), m3, m8, m8, m3] (sp 4 12 [m8, m3, m8] st ov) ov), pc 3, pc 101, pc 11, pc 3, pc 97]))) (ssp 7 10 [(cp 29), (cy 3 7)] (ssp 5 6 [] (ssp 8 40 [m3, m8, m8, m3, (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), m3, m8, m8, m3] (pi [pc 13, pc 41, pc 3, pc 5, pr 6 [] (sp 4 12 [m8, m3, m8] st ov), pc 3]) (pi [pc 3, pc 7, pc 5, pc 3, pr 4 [] (sp 4 12 [m8, m3, m8] st ov), pc 29])) (ssp 8 40 [m3, m8, m8, m3, (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), m3, m8, m8, m3] (pi [pr 6 [] ov, pc 149, pc 3, pc 113, pc 5, pc 3]) (pi [pc 23, pr 4 [] (sp 4 12 [m8, m3, m8] st ov), pc 3, pc 13, pc 7]))) (ssp 5 6 [] (ssp 8 40 [m3, m8, m8, m3, (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), m3, m8, m8, m3] (pi [pr 4 [] (sp 4 12 [m8, m3, m8] (sp 1 24 [m8, m3, m8, (cy 13 79), m8, (cy 17 239), m8, m3, m8] st ov) ov), pc 3, pr 4 [] (sp 4 12 [m8, m3, m8] st ov), pr 6 [] (sp 4 12 [m8, m3, m8] st ov), pc 3, pc 53]) (pi [pr 6 [] ov, pr 4 [] (sp 4 12 [m8, m3, m8] st ov), pc 3, pc 5, pc 7, pc 3])) (ssp 8 40 [m3, m8, m8, m3, (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), m3, m8, m8, m3] (pi [pc 3, pr 4 [] (sp 4 12 [m8, m3, m8] st ov), pc 17, pc 3, pc 5, pc 191]) (pi [pc 7, pc 3, pr 4 [] (sp 4 12 [m8, m3, m8] st ov), pc 5, pc 3, pr 2 [] (sp 4 12 [m8, m3, m8] st (sp 1 24 [m8, m3, m8, (cy 13 79), m8, (cy 17 239), m8, m3, m8] st ov))])))))⟩
private noncomputable def s12l26 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (4, []), (2, []), (30, []), (22, []), (4, []), (6, []), (4, [])], (pi [pc 5])⟩
private noncomputable def s12l27 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (4, []), (2, []), (30, []), (4, []), (4, []), (6, []), (4, [])], (pi [pc 3])⟩
private noncomputable def s12l28 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (6, []), (2, []), (4, []), (22, []), (4, []), (6, []), (4, [])], (pi [pc 5, pr 16 [] (sp 5 16 [m8, m8, (cp 487), (cp 23), m8, m8] st ov)])⟩
private noncomputable def s12l29 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (6, []), (2, []), (30, []), (22, []), (4, []), (6, []), (4, [])], (pi [])⟩
private noncomputable def s12l30 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (6, []), (2, []), (30, []), (4, []), (4, []), (6, []), (4, [])], (pi [pr 4 [] (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)])⟩
private noncomputable def s12l31 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (6, []), (4, []), (4, []), (22, []), (4, []), (6, []), (4, [])], (pi [pr 2 [] ov])⟩
private noncomputable def s12l32 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (6, []), (4, []), (30, []), (22, []), (4, []), (6, []), (4, [])], (pi [])⟩
private noncomputable def s12l33 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (6, []), (4, []), (2, []), (30, []), (22, []), (4, []), (6, []), (4, [])], (pi [pr 28 [] ov])⟩
private noncomputable def s12l34 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (6, []), (4, []), (2, []), (30, []), (4, []), (4, []), (6, []), (4, [])], (pi [pc 3])⟩
private noncomputable def s12l35 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (4, []), (2, []), (4, []), (22, []), (4, []), (6, []), (4, [])], (ssp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] (pi [pc 17]) (pi [pc 3]))⟩
private noncomputable def s12l36 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (4, []), (2, []), (30, []), (22, []), (4, []), (6, []), (4, [])], (pi [pr 2 [] ov])⟩
private noncomputable def s12l37 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (4, []), (2, []), (30, []), (4, []), (4, []), (6, []), (4, [])], (pi [pc 11])⟩
private noncomputable def s12l38 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (6, []), (2, []), (4, []), (22, []), (4, []), (6, []), (4, [])], (pi [pc 3])⟩
private noncomputable def s12l39 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (6, []), (2, []), (30, []), (22, []), (4, []), (6, []), (4, [])], (pi [pc 5])⟩
private noncomputable def s12l40 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (6, []), (4, []), (4, []), (22, []), (4, []), (6, []), (4, [])], (pi [pc 5])⟩
private noncomputable def s12l41 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (6, []), (4, []), (30, []), (22, []), (4, []), (6, []), (4, [])], (pi [pr 6 [] ov])⟩
private noncomputable def s12l42 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (4, []), (2, []), (4, []), (22, []), (4, []), (6, []), (4, [])], (pi [pc 17, pc 3])⟩
private noncomputable def s12l43 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (4, []), (2, []), (30, []), (22, []), (4, []), (6, []), (4, [])], (pi [])⟩
private noncomputable def s12l44 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (6, []), (30, []), (4, []), (22, []), (4, []), (6, []), (4, [])], (pi [pc 3])⟩
private noncomputable def s12l45 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (6, []), (2, []), (4, []), (22, []), (4, []), (6, []), (4, [])], (pi [pc 3])⟩
private noncomputable def s12l46 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (6, []), (4, []), (4, []), (22, []), (4, []), (6, []), (4, [])], (pi [])⟩
private noncomputable def s12l47 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (30, []), (4, []), (22, []), (4, []), (6, []), (4, [])], (pi [pc 3])⟩
private noncomputable def s12l48 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (2, []), (4, []), (22, []), (4, []), (6, []), (4, [])], (pi [])⟩
private noncomputable def s12l49 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (4, []), (4, []), (22, []), (4, []), (6, []), (4, [])], (pi [])⟩
private noncomputable def s12l50 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (4, []), (2, []), (30, []), (4, []), (22, []), (6, []), (4, [])], (ssp 5 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (pi [pc 7]) (pi []))⟩
private noncomputable def s12l51 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (2, []), (30, []), (4, []), (22, []), (6, []), (4, [])], (pi [pc 3])⟩
private noncomputable def s12l52 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (4, []), (30, []), (4, []), (22, []), (6, []), (4, [])], (pi [])⟩
private noncomputable def s12l53 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (4, []), (2, []), (4, []), (22, []), (6, []), (4, [])], (pi [pc 5])⟩
private noncomputable def s12l54 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (4, []), (2, []), (30, []), (4, []), (6, []), (4, [])], (pi [pc 13])⟩

noncomputable def shard12Certs : BTree SecondLargestSubsetCert :=
  (bn 752197 s12l27 (bn 490053 s12l13 (bn 260677 s12l6 (bn 122437 s12l3 (bn 97861 s12l1 (bn 65093 s12l0 be be) (bn 114245 s12l2 be be)) (bn 179781 s12l5 (bn 163397 s12l4 be be) be)) (bn 456261 s12l10 (bn 310853 s12l8 (bn 294469 s12l7 be be) (bn 391749 s12l9 be be)) (bn 489029 s12l12 (bn 457285 s12l11 be be) be))) (bn 556613 s12l20 (bn 511557 s12l17 (bn 505413 s12l15 (bn 503365 s12l14 be be) (bn 506437 s12l16 be be)) (bn 514629 s12l19 (bn 513605 s12l18 be be) be)) (bn 719429 s12l24 (bn 653893 s12l22 (bn 652869 s12l21 be be) (bn 718405 s12l23 be be)) (bn 751173 s12l26 (bn 749125 s12l25 be be) be)))) (bn 906821 s12l41 (bn 850501 s12l34 (bn 773701 s12l31 (bn 767557 s12l29 (bn 765509 s12l28 be be) (bn 768581 s12l30 be be)) (bn 849477 s12l33 (bn 775749 s12l32 be be) be)) (bn 896581 s12l38 (bn 882245 s12l36 (bn 880197 s12l35 be be) (bn 883269 s12l37 be be)) (bn 904773 s12l40 (bn 898629 s12l39 be be) be))) (bn 994885 s12l48 (bn 962117 s12l45 (bn 947781 s12l43 (bn 945733 s12l42 be be) (bn 958021 s12l44 be be)) (bn 990789 s12l47 (bn 970309 s12l46 be be) be)) (bn 1039429 s12l52 (bn 1014853 s12l50 (bn 1003077 s12l49 be be) (bn 1031237 s12l51 be be)) (bn 1045061 s12l54 (bn 1043525 s12l53 be be) be)))))

theorem shard12_ok :
    checkSecondLargestShard 103 204 103 13 shard12State shard12Certs = true :=
  rfl

end UALBF.QPN.SecondLargest.SecondLargest71Cert
