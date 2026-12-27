import Quasiperfect.Kernel.SecondLargestCore
/-! Auto-generated pure-kernel second-largest prime factor shard `32` (`B = 71`, 100 leaves).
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

def shard32State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67],
    chosen := [19, 17, 13, 3],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 4,
    eNum := 12597,
    eDen := 6912,
    uNum := 12597,
    uDen := 6912,
    lNum := 389623679187299495352467581783145201,
    lDen := 213830981045088289179501199024202121,
    mask := 113,
    bit := 128 }

private noncomputable def s32l0 : SecondLargestSubsetCert := ⟨[(2, []), (4, []), (22, []), (16, []), (2, []), (6, []), (12, [])], (ssp 4 10 [m8, m8, (cp 19)] (ssp 0 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (pi [pc 3]) (pi [pc 3])) (ssp 0 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (pi [pc 3, pc 31, pc 5]) (pi [pr 4 [] ov, pc 3, pc 5])))⟩
private noncomputable def s32l1 : SecondLargestSubsetCert := ⟨[(2, []), (30, []), (22, []), (16, []), (2, []), (6, []), (12, [])], (pi [pr 2 [] ov, pc 13, pc 3, pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s32l2 : SecondLargestSubsetCert := ⟨[(2, []), (30, []), (4, []), (16, []), (2, []), (6, []), (12, [])], (pi [pc 11, pc 3])⟩
private noncomputable def s32l3 : SecondLargestSubsetCert := ⟨[(4, []), (4, []), (22, []), (16, []), (2, []), (6, []), (12, [])], (ssp 4 10 [m8, m8, (cp 19)] (pi [pc 5]) (pi [pc 3]))⟩
private noncomputable def s32l4 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (22, []), (16, []), (2, []), (6, []), (12, [])], (pi [pc 3, pc 11])⟩
private noncomputable def s32l5 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (4, []), (16, []), (2, []), (6, []), (12, [])], (pi [pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s32l6 : SecondLargestSubsetCert := ⟨[(4, []), (2, []), (4, []), (16, []), (2, []), (6, []), (12, [])], (ssp 4 10 [m8, m8, (cp 19)] (ssp 1 16 [m8, m8, (pm 487), (cp 23), m8, m8] (pi [pc 5, pc 3]) (pi [pc 3, pr 4 [] (sp 7 24 [m8, (cy 17 1871), m8, (cp 13), m8] st ov)])) (ssp 1 16 [m8, m8, (pm 487), (cp 23), m8, m8] (pi [pc 23, pc 5, pc 3, pc 7, pc 59]) (pi [pc 3, pr 4 [] (sp 7 24 [m8, (cy 17 1871), m8, (cp 13), m8] (sp 3 10 [(cy 7 29), (cp 19)] st ov) ov), pc 7, pc 3, pc 5, pc 19])))⟩
private noncomputable def s32l7 : SecondLargestSubsetCert := ⟨[(4, []), (2, []), (22, []), (16, []), (2, []), (6, []), (12, [])], (pi [pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s32l8 : SecondLargestSubsetCert := ⟨[(6, []), (4, []), (22, []), (16, []), (2, []), (6, []), (12, [])], (pi [pc 3, pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 5, pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pr 10 [] (sp 5 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s32l9 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (22, []), (16, []), (2, []), (6, []), (12, [])], (pi [pr 6 [] ov, pc 3])⟩
private noncomputable def s32l10 : SecondLargestSubsetCert := ⟨[(6, []), (2, []), (4, []), (16, []), (2, []), (6, []), (12, [])], (ssp 4 10 [m8, m8, (cp 19)] (pi [pr 30 [] ov, pc 3]) (pi [pr 10 [] (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 7 24 [m8, (cy 17 1871), m8, (cp 13), m8] (sp 3 10 [(cy 7 29), (cp 19)] st ov) ov) ov), pc 3]))⟩
private noncomputable def s32l11 : SecondLargestSubsetCert := ⟨[(6, []), (4, []), (4, []), (16, []), (2, []), (6, []), (12, [])], (pi [pc 3, pc 5, pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pr 10 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pr 28 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 7, pc 17])⟩
private noncomputable def s32l12 : SecondLargestSubsetCert := ⟨[(30, []), (4, []), (22, []), (16, []), (2, []), (6, []), (12, [])], (pi [pc 7, pr 12 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3])⟩
private noncomputable def s32l13 : SecondLargestSubsetCert := ⟨[(30, []), (30, []), (4, []), (16, []), (2, []), (6, []), (12, [])], (ssp 4 10 [m8, m8, (cp 19)] (pi []) (pi []))⟩
private noncomputable def s32l14 : SecondLargestSubsetCert := ⟨[(30, []), (2, []), (4, []), (16, []), (2, []), (6, []), (12, [])], (pi [pc 3, pc 7, pc 5, pc 3, pc 11])⟩
private noncomputable def s32l15 : SecondLargestSubsetCert := ⟨[(30, []), (4, []), (4, []), (16, []), (2, []), (6, []), (12, [])], (pi [pr 12 [] ov, pc 3, pr 2 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 13])⟩
private noncomputable def s32l16 : SecondLargestSubsetCert := ⟨[(30, []), (6, []), (4, []), (16, []), (2, []), (6, []), (12, [])], (pi [pc 3, pc 5])⟩
private noncomputable def s32l17 : SecondLargestSubsetCert := ⟨[(30, []), (6, []), (2, []), (30, []), (16, []), (2, []), (6, []), (12, [])], (ssp 5 10 [m8, m8, (cp 19)] (ssp 2 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (pi [pc 3, pc 5]) (pi [pc 3, pr 4 [] (sp 8 24 [m8, (cy 17 1871), m8, (cp 13), m8] st ov)])) (ssp 2 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (pi [pc 3, pc 29, pr 4 [] (sp 8 24 [m8, (cy 17 1871), m8, (cp 13), m8] st ov)]) (pi [pc 3, pc 7, pr 8 [] (sp 8 24 [m8, (cy 17 1871), m8, (cp 13), m8] st ov), pc 3])))⟩
private noncomputable def s32l18 : SecondLargestSubsetCert := ⟨[(30, []), (6, []), (4, []), (30, []), (16, []), (2, []), (6, []), (12, [])], (ssp 5 10 [m8, m8, (cp 19)] (pi []) (pi [pr 28 [] ov]))⟩
private noncomputable def s32l19 : SecondLargestSubsetCert := ⟨[(30, []), (6, []), (4, []), (2, []), (16, []), (2, []), (6, []), (12, [])], (pi [pr 6 [] (sp 6 10 [m8, m8, (cp 19)] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov) ov), pc 3, pr 16 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 5, pc 3, pr 2 [] (sp 6 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s32l20 : SecondLargestSubsetCert := ⟨[(12, []), (4, []), (22, []), (16, []), (2, []), (6, []), (12, [])], (pi [pc 3, pc 5])⟩
private noncomputable def s32l21 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (4, []), (16, []), (2, []), (6, []), (12, [])], (pi [pr 2 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pr 8 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 5, pc 13, pc 3])⟩
private noncomputable def s32l22 : SecondLargestSubsetCert := ⟨[(12, []), (2, []), (4, []), (16, []), (2, []), (6, []), (12, [])], (pi [pc 5, pc 3, pr 6 [] (sp 5 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s32l23 : SecondLargestSubsetCert := ⟨[(12, []), (4, []), (4, []), (16, []), (2, []), (6, []), (12, [])], (pi [pc 5, pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s32l24 : SecondLargestSubsetCert := ⟨[(12, []), (4, []), (2, []), (30, []), (16, []), (2, []), (6, []), (12, [])], (ssp 5 10 [m8, m8, (cp 19)] (ssp 2 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (pi [pc 5, pc 17]) (pi [pc 11, pc 3])) (ssp 2 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (pi [pc 17, pc 3, pc 7, pc 13, pc 3, pr 2 [] (sp 8 24 [m8, (cy 17 1871), m8, (cp 13), m8] st ov)]) (pi [pc 3, pc 7, pc 29, pc 3, pc 5, pr 4 [] (sp 8 24 [m8, (cy 17 1871), m8, (cp 13), m8] st ov), pc 3])))⟩
private noncomputable def s32l25 : SecondLargestSubsetCert := ⟨[(12, []), (6, []), (2, []), (30, []), (16, []), (2, []), (6, []), (12, [])], (ssp 5 10 [m8, m8, (cp 19)] (pi [pc 3, pc 11]) (pi [pc 3, pr 4 [] (sp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov)]))⟩
private noncomputable def s32l26 : SecondLargestSubsetCert := ⟨[(12, []), (6, []), (4, []), (30, []), (16, []), (2, []), (6, []), (12, [])], (pi [pr 16 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3, pr 10 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pr 28 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3, pc 7, pc 17, pc 3, pr 6 [] (sp 6 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s32l27 : SecondLargestSubsetCert := ⟨[(12, []), (6, []), (4, []), (2, []), (16, []), (2, []), (6, []), (12, [])], (pi [pc 3, pc 7, pr 12 [] (sp 6 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s32l28 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (2, []), (30, []), (16, []), (2, []), (6, []), (12, [])], (pi [pc 7, pc 5, pc 3, pc 11, pr 36 [] (sp 6 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s32l29 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (4, []), (4, []), (16, []), (2, []), (6, []), (12, [])], (ssp 5 10 [m8, m8, (cp 19)] (pi [pr 6 [] (sp 8 24 [m8, (cy 17 1871), m8, (cp 13), m8] st ov)]) (pi [pc 3, pr 2 [] (sp 8 24 [m8, (cy 17 1871), m8, (cp 13), m8] st ov)]))⟩
private noncomputable def s32l30 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (4, []), (30, []), (16, []), (2, []), (6, []), (12, [])], (pi [pc 3, pr 2 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 13])⟩
private noncomputable def s32l31 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (4, []), (2, []), (16, []), (2, []), (6, []), (12, [])], (pi [pc 5, pc 3])⟩
private noncomputable def s32l32 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (6, []), (22, []), (16, []), (2, []), (6, []), (12, [])], (ssp 5 10 [m8, m8, (cp 19)] (pi [pc 11, pc 3]) (pi [pc 11, pc 3, pc 17, pr 6 [] (sp 8 24 [m8, (cy 17 1871), m8, (cp 13), m8] st ov), pc 3, pr 2 [] (sp 8 24 [m8, (cy 17 1871), m8, (cp 13), m8] st ov), pc 61, pc 3]))⟩
private noncomputable def s32l33 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (6, []), (4, []), (16, []), (2, []), (6, []), (12, [])], (pi [pc 3, pc 7, pr 22 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3, pc 13, pr 4 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3, pr 2 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 5, pc 3, pr 16 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 17, pc 3, pc 5, pr 30 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3])⟩
private noncomputable def s32l34 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (6, []), (30, []), (16, []), (2, []), (6, []), (12, [])], (pi [pc 3, pc 5, pr 4 [] (sp 6 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s32l35 : SecondLargestSubsetCert := ⟨[(6, []), (4, []), (22, []), (16, []), (2, []), (6, []), (12, [])], (pi [pc 5, pc 3])⟩
private noncomputable def s32l36 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (4, []), (16, []), (2, []), (6, []), (12, [])], (pi [pr 36 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 5, pc 7, pc 3])⟩
private noncomputable def s32l37 : SecondLargestSubsetCert := ⟨[(6, []), (2, []), (4, []), (16, []), (2, []), (6, []), (12, [])], (pi [pc 7, pc 3, pr 10 [] (sp 5 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s32l38 : SecondLargestSubsetCert := ⟨[(6, []), (4, []), (4, []), (16, []), (2, []), (6, []), (12, [])], (pi [pc 3, pc 7])⟩
private noncomputable def s32l39 : SecondLargestSubsetCert := ⟨[(6, []), (4, []), (2, []), (30, []), (16, []), (2, []), (6, []), (12, [])], (ssp 5 10 [m8, m8, (cp 19)] (pi [pc 5, pc 3, pc 23, pr 4 [] (sp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 3, pc 5, pr 6 [] (sp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 3]) (pi [pc 3, pc 5, pr 6 [] (sp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 3, pc 17, pc 11, pc 3, pc 29, pr 8 [] (sp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 3, pc 7, pc 5]))⟩
private noncomputable def s32l40 : SecondLargestSubsetCert := ⟨[(6, []), (6, []), (2, []), (30, []), (16, []), (2, []), (6, []), (12, [])], (pi [pc 7, pr 28 [] (sp 6 10 [m8, m8, (cp 19)] (sp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov) ov), pc 3, pc 5, pr 8 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3, pc 11, pc 7, pc 3, pr 16 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pr 6 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3, pr 2 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 5])⟩
private noncomputable def s32l41 : SecondLargestSubsetCert := ⟨[(6, []), (6, []), (4, []), (30, []), (16, []), (2, []), (6, []), (12, [])], (pi [pr 2 [] ov, pr 8 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3, pc 5, pc 13, pc 3, pr 12 [] (sp 6 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s32l42 : SecondLargestSubsetCert := ⟨[(6, []), (6, []), (4, []), (2, []), (16, []), (2, []), (6, []), (12, [])], (pi [pc 5, pc 3, pr 6 [] (sp 6 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s32l43 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (2, []), (4, []), (16, []), (2, []), (6, []), (12, [])], (ssp 5 10 [m8, m8, (cp 19)] (ssp 2 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (ssp 7 24 [m8, (cy 17 1871), m8, (cp 13), m8] (pi [pc 3, pc 23]) (pi [pr 6 [] (sp 4 6 [] (sp 7 40 [m3, m8, m8, m3, (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), m3, m8, m8, m3] st ov) ov), pr 4 [] (sp 4 6 [] st ov)])) (ssp 7 24 [m8, (cy 17 1871), m8, (cp 13), m8] (pi [pr 4 [] (sp 4 6 [] (sp 7 40 [m3, m8, m8, m3, (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), m3, m8, m8, m3] st ov) ov), pc 3, pc 5]) (pi [pc 3, pc 11, pc 7, pc 3]))) sov)⟩
private noncomputable def s32l44 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (2, []), (30, []), (16, []), (2, []), (6, []), (12, [])], (pi [pc 3, pc 5, pc 11, pc 3])⟩
private noncomputable def s32l45 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (4, []), (4, []), (16, []), (2, []), (6, []), (12, [])], (ssp 5 10 [m8, m8, (cp 19)] (pi [pr 6 [] ov]) (pi [pr 2 [] (sp 8 24 [m8, (cy 17 1871), m8, (cp 13), m8] st ov)]))⟩
private noncomputable def s32l46 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (4, []), (30, []), (16, []), (2, []), (6, []), (12, [])], (pi [pr 6 [] (sp 6 10 [m8, m8, (cp 19)] (sp 8 24 [m8, (cy 17 1871), m8, (cp 13), m8] st ov) ov), pc 3, pc 5])⟩
private noncomputable def s32l47 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (4, []), (2, []), (16, []), (2, []), (6, []), (12, [])], (pi [pr 4 [] ov, pr 6 [] (sp 6 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s32l48 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (6, []), (22, []), (16, []), (2, []), (6, []), (12, [])], (ssp 5 10 [m8, m8, (cp 19)] (pi [pc 5]) (pi [pc 3]))⟩
private noncomputable def s32l49 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (6, []), (4, []), (16, []), (2, []), (6, []), (12, [])], (pi [pc 5, pr 28 [] (sp 6 10 [m8, m8, (cp 307)] st ov), pc 3, pr 2 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pr 16 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3, pr 6 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 11, pc 3, pc 17, pc 5])⟩
private noncomputable def s32l50 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (6, []), (30, []), (16, []), (2, []), (6, []), (12, [])], (pi [pc 5, pc 3])⟩
private noncomputable def s32l51 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (2, []), (4, []), (16, []), (2, []), (6, []), (12, [])], (ssp 5 10 [m8, m8, (cp 19)] (pi [pc 5, pr 16 [] (sp 3 16 [m8, m8, (cp 487), (cy 11 23), m8, m8] st ov), pc 3]) (pi [pc 7, pr 6 [] (sp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 3]))⟩
private noncomputable def s32l52 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (2, []), (30, []), (16, []), (2, []), (6, []), (12, [])], (pi [pc 3, pr 10 [] (sp 6 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s32l53 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (4, []), (22, []), (16, []), (2, []), (6, []), (12, [])], (ssp 5 10 [m8, m8, (cp 19)] (pi []) (pi [pr 4 [] ov, pc 3]))⟩
private noncomputable def s32l54 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (4, []), (4, []), (16, []), (2, []), (6, []), (12, [])], (pi [pr 16 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3, pr 6 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 11, pc 3, pc 17, pc 5, pc 3, pc 7, pr 28 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3])⟩
private noncomputable def s32l55 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (4, []), (30, []), (16, []), (2, []), (6, []), (12, [])], (pi [pc 3, pc 7])⟩
private noncomputable def s32l56 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (6, []), (22, []), (16, []), (2, []), (6, []), (12, [])], (pi [pc 11, pc 7, pc 3, pr 16 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pr 6 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3, pr 2 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 5, pc 3, pr 4 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 19, pc 3, pc 5, pr 4 [] (sp 6 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s32l57 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (6, []), (4, []), (16, []), (2, []), (6, []), (12, [])], (pi [pr 12 [] ov, pr 16 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3, pr 30 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pr 4 [] (sp 6 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s32l58 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (22, []), (16, []), (2, []), (6, []), (12, [])], (pi [pc 11, pc 3, pr 12 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pr 16 [] (sp 6 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s32l59 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (4, []), (16, []), (2, []), (6, []), (12, [])], (pi [pr 16 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 7])⟩
private noncomputable def s32l60 : SecondLargestSubsetCert := ⟨[(4, []), (4, []), (4, []), (16, []), (2, []), (6, []), (12, [])], (ssp 4 10 [m8, m8, (cp 19)] (pi [pc 31]) (pi [pc 5, pc 3]))⟩
private noncomputable def s32l61 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (4, []), (16, []), (2, []), (6, []), (12, [])], (pi [pc 7, pr 12 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3])⟩
private noncomputable def s32l62 : SecondLargestSubsetCert := ⟨[(4, []), (2, []), (4, []), (16, []), (2, []), (6, []), (12, [])], (pi [pc 3, pr 10 [] (sp 5 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s32l63 : SecondLargestSubsetCert := ⟨[(4, []), (4, []), (2, []), (30, []), (16, []), (2, []), (6, []), (12, [])], (ssp 5 10 [m8, m8, (cp 19)] (pi [pc 3, pr 10 [] (sp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov)]) (pi [pc 3, pc 19]))⟩
private noncomputable def s32l64 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (2, []), (30, []), (16, []), (2, []), (6, []), (12, [])], (pi [pc 13, pr 4 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3, pr 4 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pr 6 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3])⟩
private noncomputable def s32l65 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (4, []), (4, []), (16, []), (2, []), (6, []), (12, [])], (ssp 5 10 [m8, m8, (cp 19)] (pi [pc 59, pc 3, pc 5, pc 11]) (ssp 7 24 [m8, (cy 17 1871), m8, (cp 13), m8] (pi [pr 6 [] ov, pc 5, pc 3, pr 4 [] (sp 4 6 [] st (sp 7 40 [m3, m8, m8, m3, (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), m3, m8, m8, m3] (sp 3 12 [m8, m3, m8] st (sp 1 24 [m8, m3, m8, (cy 13 79), m8, (cy 17 239), m8, m3, m8] st ov)) ov)), pr 6 [] (sp 4 6 [] st (sp 7 40 [m3, m8, m8, m3, (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), m3, m8, m8, m3] st (sp 3 12 [m8, m3, m8] st ov)))]) (pi [pc 11, pc 5, pc 3, pc 23, pc 53])))⟩
private noncomputable def s32l66 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (4, []), (30, []), (16, []), (2, []), (6, []), (12, [])], (pi [pc 3, pr 4 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pr 16 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3])⟩
private noncomputable def s32l67 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (4, []), (2, []), (16, []), (2, []), (6, []), (12, [])], (pi [pc 7, pc 11])⟩
private noncomputable def s32l68 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (2, []), (4, []), (16, []), (2, []), (6, []), (12, [])], (ssp 5 10 [m8, m8, (cp 19)] (pi [pc 3, pc 17, pr 4 [] (sp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov)]) (pi [pc 3, pr 4 [] (sp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 7, pc 3, pc 5]))⟩
private noncomputable def s32l69 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (2, []), (30, []), (16, []), (2, []), (6, []), (12, [])], (pi [pc 11, pc 5, pc 3])⟩
private noncomputable def s32l70 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (4, []), (22, []), (16, []), (2, []), (6, []), (12, [])], (ssp 5 10 [m8, m8, (cp 19)] (pi [pc 3, pc 5]) (pi [pc 23, pc 5, pc 3, pc 11, pc 43, pc 3]))⟩
private noncomputable def s32l71 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (4, []), (4, []), (16, []), (2, []), (6, []), (12, [])], (pi [pc 5, pr 4 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3, pc 7, pr 22 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3, pc 13, pr 4 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3, pr 2 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 5, pc 3, pr 16 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 17, pc 3])⟩
private noncomputable def s32l72 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (4, []), (30, []), (16, []), (2, []), (6, []), (12, [])], (pi [pc 3, pc 5])⟩
private noncomputable def s32l73 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (6, []), (22, []), (16, []), (2, []), (6, []), (12, [])], (ssp 5 10 [m8, m8, (cp 19)] (pi [pc 3]) (pi []))⟩
private noncomputable def s32l74 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (6, []), (4, []), (16, []), (2, []), (6, []), (12, [])], (pi [pr 36 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3, pc 5, pc 7, pc 3])⟩
private noncomputable def s32l75 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (4, []), (16, []), (2, []), (6, []), (12, [])], (ssp 5 10 [m8, m8, (cp 19)] (pi [pc 5]) (pi [pc 5]))⟩
private noncomputable def s32l76 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (2, []), (22, []), (16, []), (2, []), (6, []), (12, [])], (ssp 5 10 [m8, m8, (cp 19)] (pi [pc 3, pc 11, pc 5, pc 3, pr 2 [] (sp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov)]) (pi [pc 3, pc 7, pc 31, pc 3, pc 5, pr 4 [] (sp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 3]))⟩
private noncomputable def s32l77 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (2, []), (4, []), (16, []), (2, []), (6, []), (12, [])], (pi [pr 28 [] (sp 6 10 [m8, m8, (cp 19)] (sp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov) ov), pc 3, pc 7, pc 17, pc 3, pr 6 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 5, pc 3, pc 13])⟩
private noncomputable def s32l78 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (2, []), (30, []), (16, []), (2, []), (6, []), (12, [])], (pi [pr 10 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 5])⟩
private noncomputable def s32l79 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (4, []), (22, []), (16, []), (2, []), (6, []), (12, [])], (ssp 5 10 [m8, m8, (cp 19)] (pi [pc 3]) (pi []))⟩
private noncomputable def s32l80 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (4, []), (4, []), (16, []), (2, []), (6, []), (12, [])], (pi [pc 3, pc 5, pc 7, pc 3, pc 13])⟩
private noncomputable def s32l81 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (6, []), (22, []), (16, []), (2, []), (6, []), (12, [])], (pi [pr 4 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pr 6 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3, pr 16 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 5, pc 3])⟩
private noncomputable def s32l82 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (6, []), (4, []), (16, []), (2, []), (6, []), (12, [])], (pi [pr 6 [] ov, pr 6 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3])⟩
private noncomputable def s32l83 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (22, []), (16, []), (2, []), (6, []), (12, [])], (pi [pc 5, pc 3, pr 6 [] (sp 6 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s32l84 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (4, []), (16, []), (2, []), (6, []), (12, [])], (pi [pr 6 [] ov, pc 3])⟩
private noncomputable def s32l85 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (4, []), (16, []), (2, []), (6, []), (12, [])], (ssp 5 10 [m8, m8, (cp 19)] (pi [pc 3]) (pi [pr 2 [] ov]))⟩
private noncomputable def s32l86 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (2, []), (22, []), (16, []), (2, []), (6, []), (12, [])], (ssp 5 10 [m8, m8, (cp 19)] (pi [pc 19, pc 7, pc 3]) (pi [pc 3, pc 7, pc 5]))⟩
private noncomputable def s32l87 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (2, []), (4, []), (16, []), (2, []), (6, []), (12, [])], (pi [pc 3, pc 5, pc 13, pc 3, pr 12 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 11, pc 3, pr 16 [] (sp 6 10 [m8, m8, (cp 19)] st (sp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov))])⟩
private noncomputable def s32l88 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (2, []), (30, []), (16, []), (2, []), (6, []), (12, [])], (pi [pc 3, pr 4 [] (sp 6 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s32l89 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (4, []), (22, []), (16, []), (2, []), (6, []), (12, [])], (pi [pc 3, pc 11, pc 7, pc 3, pr 16 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pr 6 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3, pr 2 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 5, pc 3, pr 4 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 19, pc 3])⟩
private noncomputable def s32l90 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (4, []), (4, []), (16, []), (2, []), (6, []), (12, [])], (pi [pr 12 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pr 16 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3, pr 30 [] (sp 6 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s32l91 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (6, []), (22, []), (16, []), (2, []), (6, []), (12, [])], (pi [pc 3, pc 7, pc 5, pc 3, pc 11])⟩
private noncomputable def s32l92 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (6, []), (4, []), (16, []), (2, []), (6, []), (12, [])], (pi [pr 10 [] ov, pr 4 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3])⟩
private noncomputable def s32l93 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (22, []), (16, []), (2, []), (6, []), (12, [])], (pi [pc 3, pr 10 [] (sp 6 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s32l94 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (4, []), (16, []), (2, []), (6, []), (12, [])], (pi [pr 4 [] ov, pc 3])⟩
private noncomputable def s32l95 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (4, []), (16, []), (2, []), (6, []), (12, [])], (ssp 5 10 [m8, m8, (cp 19)] (ssp 7 24 [m8, (cy 17 1871), m8, (cp 13), m8] (ssp 3 10 [(cy 7 29), (cp 19)] (pi [pr 8 [] ov, pc 3, pc 19, pc 5, pc 3, pc 83]) (pi [pc 5, pc 89, pc 3, pc 11, pr 4 [] (sp 7 40 [m3, m8, m8, m3, (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), m3, m8, m8, m3] st ov), pc 3])) (ssp 3 10 [(cy 7 29), (cp 19)] (pi [pr 2 [] ov, pc 17, pc 3, pc 5, pr 4 [] (sp 7 40 [m3, m8, m8, m3, (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), m3, m8, m8, m3] st ov), pc 3]) (pi [pc 13, pc 7, pc 3, pr 2 [] (sp 7 40 [m3, m8, m8, m3, (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), m3, m8, m8, m3] st ov), pc 5, pc 3, pc 23]))) sov)⟩
private noncomputable def s32l96 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (22, []), (16, []), (2, []), (6, []), (12, [])], (pi [pr 4 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pr 6 [] (sp 6 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s32l97 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (2, []), (16, []), (2, []), (6, []), (12, [])], (ssp 6 10 [m8, m8, (cp 19)] (pi [pc 7, pc 3, pc 13, pc 5, pc 3, pr 2 [] (sp 5 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pr 8 [] (sp 5 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 3, pc 5, pr 4 [] (sp 5 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 3, pc 11, pc 31, pc 3]) (ssp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (pi [pc 3, pr 4 [] (sp 9 24 [m8, (cy 17 1871), m8, (cp 13), m8] st ov)]) (pi [pc 3, pc 5])))⟩
private noncomputable def s32l98 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (4, []), (16, []), (2, []), (6, []), (12, [])], (ssp 6 10 [m8, m8, (cp 19)] (pi [pr 4 [] ov]) (pi []))⟩
private noncomputable def s32l99 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (16, []), (2, []), (6, []), (12, [])], (pi [pc 3, pr 16 [] (sp 7 10 [m8, m8, (cp 19)] st ov), pc 7, pc 3, pr 4 [] (sp 7 10 [m8, m8, (cp 19)] st ov), pc 5, pc 3])⟩

noncomputable def shard32Certs : BTree SecondLargestSubsetCert :=
  (bn 364996 s32l50 (bn 176580 s32l25 (bn 69060 s32l12 (bn 25540 s32l6 (bn 19908 s32l3 (bn 13764 s32l1 (bn 11716 s32l0 be be) (bn 14788 s32l2 be be)) (bn 22980 s32l5 (bn 21956 s32l4 be be) be)) (bn 38340 s32l9 (bn 36292 s32l8 (bn 26052 s32l7 be be) be) (bn 50116 s32l11 (bn 41924 s32l10 be be) be))) (bn 123332 s32l19 (bn 99268 s32l16 (bn 74692 s32l14 (bn 70596 s32l13 be be) (bn 82884 s32l15 be be)) (bn 119236 s32l18 (bn 111044 s32l17 be be) be)) (bn 140228 s32l22 (bn 136132 s32l21 (bn 134596 s32l20 be be) be) (bn 160196 s32l24 (bn 148420 s32l23 be be) be)))) (bn 279492 s32l38 (bn 230852 s32l32 (bn 215492 s32l29 (bn 188868 s32l27 (bn 184772 s32l26 be be) (bn 209348 s32l28 be be)) (bn 221636 s32l31 (bn 217540 s32l30 be be) be)) (bn 265668 s32l35 (bn 233924 s32l34 (bn 231876 s32l33 be be) be) (bn 271300 s32l37 (bn 267204 s32l36 be be) be))) (bn 340420 s32l44 (bn 315844 s32l41 (bn 307652 s32l40 (bn 291268 s32l39 be be) be) (bn 338372 s32l43 (bn 319940 s32l42 be be) be)) (bn 352708 s32l47 (bn 348612 s32l46 (bn 346564 s32l45 be be) be) (bn 362948 s32l49 (bn 361924 s32l48 be be) be))))) (bn 661956 s32l75 (bn 553412 s32l63 (bn 428484 s32l57 (bn 412100 s32l54 (bn 405956 s32l52 (bn 403908 s32l51 be be) (bn 411076 s32l53 be be)) (bn 427460 s32l56 (bn 414148 s32l55 be be) be)) (bn 527300 s32l60 (bn 461252 s32l59 (bn 460228 s32l58 be be) be) (bn 533444 s32l62 (bn 529348 s32l61 be be) be))) (bn 602564 s32l69 (bn 577988 s32l66 (bn 575940 s32l65 (bn 569796 s32l64 be be) be) (bn 600516 s32l68 (bn 582084 s32l67 be be) be)) (bn 610756 s32l72 (bn 608708 s32l71 (bn 607684 s32l70 be be) be) (bn 625092 s32l74 (bn 624068 s32l73 be be) be)))) (bn 799172 s32l88 (bn 690628 s32l82 (bn 673220 s32l79 (bn 666052 s32l77 (bn 665028 s32l76 be be) (bn 668100 s32l78 be be)) (bn 689604 s32l81 (bn 674244 s32l80 be be) be)) (bn 793028 s32l85 (bn 723396 s32l84 (bn 722372 s32l83 be be) be) (bn 797124 s32l87 (bn 796100 s32l86 be be) be))) (bn 854468 s32l94 (bn 820676 s32l91 (bn 805316 s32l90 (bn 804292 s32l89 be be) be) (bn 853444 s32l93 (bn 821700 s32l92 be be) be)) (bn 991684 s32l97 (bn 918980 s32l96 (bn 918468 s32l95 be be) be) (bn 1016260 s32l99 (bn 999876 s32l98 be be) be))))))

theorem shard32_ok :
    checkSecondLargestShard 103 204 103 13 shard32State shard32Certs = true :=
  rfl

end UALBF.QPN.SecondLargest.SecondLargest71Cert
