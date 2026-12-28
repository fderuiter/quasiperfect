import Quasiperfect.Kernel.SecondLargestCore
/-! Auto-generated pure-kernel second-largest prime factor shard `8` (`B = 71`, 162 leaves).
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

def shard8State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67],
    chosen := [7, 3],
    has3 := true,
    has5 := false,
    v3Fixed4 := true,
    v7Fixed2 := false,
    count := 2,
    eNum := 21,
    eDen := 12,
    uNum := 847,
    uDen := 486,
    lNum := 338921,
    lDen := 194481,
    mask := 5,
    bit := 128 }

private noncomputable def s8l0 : SecondLargestSubsetCert := ⟨[(6, []), (4, []), (2, []), (4, []), (22, []), (4, []), (4, [])], (ssp 5 10 [(cp 29), m3] (ssp 2 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (pi [pc 5, pc 3]) (pi [pc 3, pc 29, pr 8 [] (sp 4 6 [] st ov)])) (ssp 2 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (pi [pc 7, pc 3, pc 5, pc 61, pc 3, pr 6 [] (sp 4 6 [] st ov), pr 4 [] (sp 4 6 [] st (sp 2 12 [m8, m3, m8] st ov))]) (pi [pc 5, pc 3, pc 7, pr 6 [] (sp 4 6 [] st ov), pc 3, pc 5, pc 61, pc 3, pr 2 [] (sp 4 6 [] st ov), pc 7, pc 3])))⟩
private noncomputable def s8l1 : SecondLargestSubsetCert := ⟨[(6, []), (4, []), (2, []), (30, []), (22, []), (4, []), (4, [])], (pi [pc 3])⟩
private noncomputable def s8l2 : SecondLargestSubsetCert := ⟨[(6, []), (4, []), (2, []), (30, []), (4, []), (4, []), (4, [])], (pi [pc 3])⟩
private noncomputable def s8l3 : SecondLargestSubsetCert := ⟨[(30, []), (4, []), (2, []), (4, []), (22, []), (4, []), (4, [])], (pi [pr 16 [] (sp 6 10 [(cp 29), m3] (sp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov) ov), pc 17, pc 3, pc 5, pr 30 [] (sp 6 10 [(cp 29), m3] st ov), pc 3])⟩
private noncomputable def s8l4 : SecondLargestSubsetCert := ⟨[(30, []), (4, []), (2, []), (30, []), (22, []), (4, []), (4, [])], (pi [pr 4 [] (sp 6 10 [(cp 29), m3] st (sp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov))])⟩
private noncomputable def s8l5 : SecondLargestSubsetCert := ⟨[(30, []), (6, []), (30, []), (4, []), (22, []), (4, []), (4, [])], (pi [pc 13, pc 5, pc 3, pc 7, pr 6 [] (sp 6 10 [(cp 29), m3] st ov), pc 3, pc 5, pr 40 [] (sp 6 10 [(cp 29), m3] st ov), pc 3])⟩
private noncomputable def s8l6 : SecondLargestSubsetCert := ⟨[(30, []), (6, []), (2, []), (4, []), (22, []), (4, []), (4, [])], (pi [pc 7, pc 3, pc 13])⟩
private noncomputable def s8l7 : SecondLargestSubsetCert := ⟨[(30, []), (6, []), (2, []), (30, []), (4, []), (4, []), (4, [])], (ssp 5 10 [(cy 7 29), m3] (ssp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] (pi [pr 2 [] ov]) (pi [pr 6 [] ov])) (ssp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] (pi [pc 3]) (pi [])))⟩
private noncomputable def s8l8 : SecondLargestSubsetCert := ⟨[(30, []), (6, []), (4, []), (4, []), (22, []), (4, []), (4, [])], (pi [pc 5])⟩
private noncomputable def s8l9 : SecondLargestSubsetCert := ⟨[(30, []), (6, []), (4, []), (30, []), (4, []), (4, []), (4, [])], (pi [pr 4 [] (sp 6 10 [(cy 7 29), m3] st ov), pc 5, pc 3, pr 10 [] (sp 6 10 [(cy 7 29), m3] st ov), pr 16 [] (sp 6 10 [(cy 7 29), m3] st ov), pc 3, pc 5, pr 8 [] (sp 6 10 [(cy 7 29), m3] st ov), pc 3, pc 7])⟩
private noncomputable def s8l10 : SecondLargestSubsetCert := ⟨[(30, []), (6, []), (4, []), (2, []), (4, []), (4, []), (4, [])], (pi [pr 4 [] (sp 6 10 [(cy 7 29), m3] (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov), pc 3])⟩
private noncomputable def s8l11 : SecondLargestSubsetCert := ⟨[(12, []), (2, []), (30, []), (4, []), (22, []), (4, []), (4, [])], (ssp 5 10 [(cp 29), m3] (ssp 1 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (pi [pr 2 [] ov]) (pi [pc 3])) (ssp 1 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (pi []) (pi [pc 3])))⟩
private noncomputable def s8l12 : SecondLargestSubsetCert := ⟨[(12, []), (4, []), (30, []), (4, []), (22, []), (4, []), (4, [])], (pi [pc 7, pc 3, pr 6 [] (sp 6 10 [(cp 29), m3] st ov), pc 13, pc 3, pr 4 [] (sp 6 10 [(cp 29), m3] st ov), pc 5, pc 3, pr 10 [] (sp 6 10 [(cp 29), m3] st ov), pr 16 [] (sp 6 10 [(cp 29), m3] st ov)])⟩
private noncomputable def s8l13 : SecondLargestSubsetCert := ⟨[(12, []), (4, []), (2, []), (4, []), (22, []), (4, []), (4, [])], (pi [pc 13, pr 4 [] (sp 6 10 [(cp 29), m3] st ov)])⟩
private noncomputable def s8l14 : SecondLargestSubsetCert := ⟨[(12, []), (4, []), (2, []), (30, []), (4, []), (4, []), (4, [])], (ssp 5 10 [(cy 7 29), m3] (ssp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] (pi [pr 4 [] ov]) (pi [])) (ssp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] (pi [pc 3]) (pi [pr 6 [] ov])))⟩
private noncomputable def s8l15 : SecondLargestSubsetCert := ⟨[(12, []), (6, []), (30, []), (4, []), (22, []), (4, []), (4, [])], (pi [pc 3, pr 4 [] (sp 6 10 [(cp 29), m3] st ov), pc 5])⟩
private noncomputable def s8l16 : SecondLargestSubsetCert := ⟨[(12, []), (6, []), (2, []), (4, []), (22, []), (4, []), (4, [])], (pi [pc 3])⟩
private noncomputable def s8l17 : SecondLargestSubsetCert := ⟨[(12, []), (6, []), (2, []), (30, []), (4, []), (4, []), (4, [])], (pi [pc 3, pr 16 [] (sp 6 10 [(cy 7 29), m3] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov), pc 17, pc 3, pc 5, pr 30 [] (sp 6 10 [(cy 7 29), m3] st (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov))])⟩
private noncomputable def s8l18 : SecondLargestSubsetCert := ⟨[(12, []), (6, []), (4, []), (4, []), (22, []), (4, []), (4, [])], (pi [pr 16 [] (sp 6 10 [(cp 29), m3] st ov)])⟩
private noncomputable def s8l19 : SecondLargestSubsetCert := ⟨[(12, []), (6, []), (4, []), (30, []), (4, []), (4, []), (4, [])], (pi [pr 16 [] (sp 6 10 [(cy 7 29), m3] st ov), pr 4 [] (sp 6 10 [(cy 7 29), m3] st ov)])⟩
private noncomputable def s8l20 : SecondLargestSubsetCert := ⟨[(12, []), (6, []), (4, []), (2, []), (4, []), (4, []), (4, [])], (pi [pc 5, pr 16 [] (sp 6 10 [(cy 7 29), m3] st (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov))])⟩
private noncomputable def s8l21 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (30, []), (4, []), (22, []), (4, []), (4, [])], (pi [pc 3])⟩
private noncomputable def s8l22 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (2, []), (4, []), (22, []), (4, []), (4, [])], (pi [pc 3])⟩
private noncomputable def s8l23 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (2, []), (30, []), (4, []), (4, []), (4, [])], (pi [pr 4 [] (sp 6 10 [(cy 7 29), m3] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov), pc 3])⟩
private noncomputable def s8l24 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (4, []), (4, []), (4, []), (4, []), (4, [])], (ssp 5 10 [(cy 7 29), m3] (pi []) (pi [pc 7]))⟩
private noncomputable def s8l25 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (4, []), (30, []), (4, []), (4, []), (4, [])], (pi [pr 12 [] (sp 6 10 [(cy 7 29), m3] st ov)])⟩
private noncomputable def s8l26 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (4, []), (2, []), (4, []), (4, []), (4, [])], (pi [pr 10 [] (sp 6 10 [(cy 7 29), m3] st ov)])⟩
private noncomputable def s8l27 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (6, []), (22, []), (4, []), (4, []), (4, [])], (ssp 5 10 [(cp 29), m3] (pi [pr 2 [] ov]) (pi [pc 17]))⟩
private noncomputable def s8l28 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (6, []), (4, []), (4, []), (4, []), (4, [])], (pi [pc 5, pc 3, pr 4 [] (sp 6 10 [(cy 7 29), m3] st ov), pc 19])⟩
private noncomputable def s8l29 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (6, []), (30, []), (4, []), (4, []), (4, [])], (pi [pc 3])⟩
private noncomputable def s8l30 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (6, []), (4, []), (2, []), (30, []), (4, []), (4, [])], (pi [pc 3, pr 4 [] (sp 7 10 [(cy 7 29), m3] st ov)])⟩
private noncomputable def s8l31 : SecondLargestSubsetCert := ⟨[(6, []), (2, []), (30, []), (4, []), (22, []), (4, []), (4, [])], (ssp 5 10 [(cp 29), m3] (pi [pc 5, pc 19, pc 3, pr 6 [] (sp 2 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pr 4 [] (sp 2 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 3]) (pi [pr 2 [] (sp 2 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pr 4 [] (sp 2 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 3, pr 2 [] (sp 2 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 5, pc 3]))⟩
private noncomputable def s8l32 : SecondLargestSubsetCert := ⟨[(6, []), (4, []), (30, []), (4, []), (22, []), (4, []), (4, [])], (pi [pr 40 [] ov, pc 3, pc 5, pc 7, pc 3, pr 16 [] (sp 6 10 [(cp 29), m3] st ov)])⟩
private noncomputable def s8l33 : SecondLargestSubsetCert := ⟨[(6, []), (4, []), (2, []), (4, []), (22, []), (4, []), (4, [])], (pi [pr 30 [] (sp 6 10 [(cp 29), m3] (sp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov) ov), pr 4 [] (sp 6 10 [(cp 29), m3] st ov)])⟩
private noncomputable def s8l34 : SecondLargestSubsetCert := ⟨[(6, []), (4, []), (2, []), (30, []), (4, []), (4, []), (4, [])], (ssp 5 10 [(cy 7 29), m3] (pi [pc 7, pc 3, pc 19, pc 5, pc 3, pc 29]) (pi [pc 3, pr 6 [] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pc 23, pc 3, pr 4 [] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pc 13, pc 3]))⟩
private noncomputable def s8l35 : SecondLargestSubsetCert := ⟨[(6, []), (6, []), (30, []), (4, []), (22, []), (4, []), (4, [])], (pi [pr 4 [] ov, pr 6 [] (sp 6 10 [(cp 29), m3] st ov)])⟩
private noncomputable def s8l36 : SecondLargestSubsetCert := ⟨[(6, []), (6, []), (2, []), (4, []), (22, []), (4, []), (4, [])], (pi [pc 3])⟩
private noncomputable def s8l37 : SecondLargestSubsetCert := ⟨[(6, []), (6, []), (2, []), (30, []), (4, []), (4, []), (4, [])], (pi [pr 6 [] ov, pc 11, pc 3, pc 17, pc 5])⟩
private noncomputable def s8l38 : SecondLargestSubsetCert := ⟨[(6, []), (6, []), (4, []), (4, []), (22, []), (4, []), (4, [])], (pi [pc 11])⟩
private noncomputable def s8l39 : SecondLargestSubsetCert := ⟨[(6, []), (6, []), (4, []), (30, []), (4, []), (4, []), (4, [])], (pi [pr 16 [] ov, pc 5])⟩
private noncomputable def s8l40 : SecondLargestSubsetCert := ⟨[(6, []), (6, []), (4, []), (2, []), (4, []), (4, []), (4, [])], (pi [pc 11])⟩
private noncomputable def s8l41 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (30, []), (4, []), (22, []), (4, []), (4, [])], (pi [pc 3])⟩
private noncomputable def s8l42 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (2, []), (4, []), (4, []), (4, []), (4, [])], (ssp 5 10 [(cy 7 29), m3] (ssp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] (pi [pc 5, pr 6 [] (sp 5 10 [(cy 7 29), (cp 7)] st ov), pc 3]) (pi [pc 5, pc 13])) (ssp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] (pi [pc 5, pc 3, pr 2 [] (sp 5 10 [(cy 7 29), (cp 7)] st ov), pc 13]) (pi [pc 5, pr 4 [] (sp 5 10 [(cy 7 29), (cp 7)] st ov), pc 3, pr 4 [] (sp 5 10 [(cy 7 29), (cp 7)] st ov), pc 19])))⟩
private noncomputable def s8l43 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (2, []), (4, []), (22, []), (4, []), (4, [])], (pi [pc 3])⟩
private noncomputable def s8l44 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (2, []), (30, []), (4, []), (4, []), (4, [])], (pi [pr 4 [] (sp 6 10 [(cy 7 29), m3] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov), pr 16 [] (sp 6 10 [(cy 7 29), m3] st (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov))])⟩
private noncomputable def s8l45 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (4, []), (4, []), (4, []), (4, []), (4, [])], (ssp 5 10 [(cy 7 29), m3] (pi [pr 6 [] (sp 5 10 [(cy 7 29), (cp 7)] (sp 4 6 [] st (sp 3 12 [m8, m3, m8] st ov)) ov)]) (pi []))⟩
private noncomputable def s8l46 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (4, []), (30, []), (4, []), (4, []), (4, [])], (pi [pr 6 [] (sp 6 10 [(cy 7 29), m3] st ov)])⟩
private noncomputable def s8l47 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (4, []), (2, []), (4, []), (4, []), (4, [])], (pi [])⟩
private noncomputable def s8l48 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (6, []), (22, []), (4, []), (4, []), (4, [])], (ssp 5 10 [(cp 29), m3] (pi [pr 4 [] ov]) (pi []))⟩
private noncomputable def s8l49 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (6, []), (4, []), (4, []), (4, []), (4, [])], (pi [pc 5, pc 3, pc 13])⟩
private noncomputable def s8l50 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (6, []), (30, []), (4, []), (4, []), (4, [])], (pi [pc 5])⟩
private noncomputable def s8l51 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (6, []), (4, []), (2, []), (30, []), (4, []), (4, [])], (pi [pr 4 [] ov, pc 3])⟩
private noncomputable def s8l52 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (4, []), (22, []), (4, []), (4, [])], (pi [pr 10 [] ov])⟩
private noncomputable def s8l53 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (2, []), (4, []), (4, []), (4, []), (4, [])], (pi [pr 6 [] ov, pr 4 [] (sp 6 10 [(cy 7 29), m3] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov), pc 3, pr 36 [] (sp 6 10 [(cy 7 29), m3] st ov), pc 7, pc 3, pc 11, pc 5, pc 3])⟩
private noncomputable def s8l54 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (2, []), (30, []), (4, []), (4, []), (4, [])], (pi [pc 7])⟩
private noncomputable def s8l55 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (4, []), (22, []), (4, []), (4, []), (4, [])], (ssp 5 10 [(cp 29), m3] (pi [pr 2 [] ov]) (pi []))⟩
private noncomputable def s8l56 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (4, []), (4, []), (4, []), (4, []), (4, [])], (pi [pc 7, pc 3, pc 5, pr 28 [] (sp 6 10 [(cy 7 29), m3] st ov)])⟩
private noncomputable def s8l57 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (4, []), (30, []), (4, []), (4, []), (4, [])], (pi [pc 5])⟩
private noncomputable def s8l58 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (6, []), (22, []), (4, []), (4, []), (4, [])], (pi [pc 7, pr 28 [] (sp 6 10 [(cp 29), m3] st ov), pc 3, pc 5])⟩
private noncomputable def s8l59 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (6, []), (4, []), (4, []), (4, []), (4, [])], (pi [pc 11, pc 3])⟩
private noncomputable def s8l60 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (6, []), (4, []), (2, []), (4, []), (4, []), (4, [])], (pi [pr 4 [] (sp 7 10 [(cy 7 29), m3] (sp 5 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov) ov), pc 3, pc 5, pc 7, pc 3, pr 18 [] (sp 7 10 [(cy 7 29), m3] st ov), pr 4 [] (sp 7 10 [(cy 7 29), m3] st ov), pc 3, pr 2 [] (sp 7 10 [(cy 7 29), m3] st ov), pc 11, pc 3, pr 16 [] (sp 7 10 [(cy 7 29), m3] st ov), pc 5, pc 3, pr 12 [] (sp 7 10 [(cy 7 29), m3] st (sp 5 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov)), pr 16 [] (sp 7 10 [(cy 7 29), m3] st (sp 5 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov))])⟩
private noncomputable def s8l61 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (6, []), (4, []), (2, []), (30, []), (4, []), (4, [])], (pi [pc 11, pc 5])⟩
private noncomputable def s8l62 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (22, []), (4, []), (4, []), (4, [])], (pi [pc 3])⟩
private noncomputable def s8l63 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (4, []), (4, []), (4, []), (4, [])], (pi [pc 3])⟩
private noncomputable def s8l64 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (2, []), (30, []), (4, []), (4, []), (4, [])], (ssp 6 10 [(cy 7 29), m3] (ssp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (pi [pr 8 [] (sp 6 6 [] st ov)]) (pi [pr 4 [] ov, pc 3])) (ssp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (pi [pr 6 [] ov, pr 4 [] (sp 6 6 [] st ov)]) (pi [pc 11, pc 3])))⟩
private noncomputable def s8l65 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (4, []), (30, []), (4, []), (4, []), (4, [])], (ssp 6 10 [(cy 7 29), m3] (pi []) (pi [pc 7]))⟩
private noncomputable def s8l66 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (4, []), (2, []), (22, []), (4, []), (4, [])], (pi [pc 5, pr 8 [] (sp 7 10 [(cp 29), m3] (sp 5 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov) ov), pc 3, pc 7, pc 11, pc 3, pr 4 [] (sp 7 10 [(cp 29), m3] st ov), pc 19, pc 3, pr 2 [] (sp 7 10 [(cp 29), m3] st ov), pc 5, pc 3, pr 6 [] (sp 7 10 [(cp 29), m3] st (sp 5 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov))])⟩
private noncomputable def s8l67 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (4, []), (2, []), (4, []), (4, []), (4, [])], (pi [pc 13, pc 3, pr 12 [] (sp 7 10 [(cy 7 29), m3] st ov)])⟩
private noncomputable def s8l68 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (4, []), (2, []), (30, []), (4, []), (4, [])], (pi [pr 4 [] (sp 7 10 [(cy 7 29), m3] st ov)])⟩
private noncomputable def s8l69 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (6, []), (30, []), (22, []), (4, []), (4, [])], (ssp 6 10 [(cp 29), m3] (pi []) (pi [pr 6 [] ov]))⟩
private noncomputable def s8l70 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (6, []), (30, []), (4, []), (4, []), (4, [])], (pi [pc 13, pc 7, pc 3])⟩
private noncomputable def s8l71 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (6, []), (2, []), (22, []), (4, []), (4, [])], (pi [pc 5, pc 3, pr 16 [] (sp 7 10 [(cp 29), m3] st ov), pr 4 [] (sp 7 10 [(cp 29), m3] st (sp 5 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov))])⟩
private noncomputable def s8l72 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (6, []), (2, []), (4, []), (4, []), (4, [])], (pi [pc 3, pr 2 [] (sp 7 10 [(cy 7 29), m3] st (sp 5 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov))])⟩
private noncomputable def s8l73 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (6, []), (4, []), (22, []), (4, []), (4, [])], (pi [pc 7, pc 5])⟩
private noncomputable def s8l74 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (6, []), (4, []), (4, []), (4, []), (4, [])], (pi [pr 4 [] ov])⟩
private noncomputable def s8l75 : SecondLargestSubsetCert := ⟨[(4, []), (2, []), (30, []), (4, []), (22, []), (4, []), (4, [])], (pi [pc 3, pc 7, pr 22 [] (sp 6 10 [(cp 29), m3] st ov), pc 3, pc 13])⟩
private noncomputable def s8l76 : SecondLargestSubsetCert := ⟨[(4, []), (4, []), (30, []), (4, []), (22, []), (4, []), (4, [])], (pi [pc 7, pc 3, pr 4 [] (sp 6 10 [(cp 29), m3] st ov)])⟩
private noncomputable def s8l77 : SecondLargestSubsetCert := ⟨[(4, []), (4, []), (2, []), (4, []), (22, []), (4, []), (4, [])], (pi [pc 3])⟩
private noncomputable def s8l78 : SecondLargestSubsetCert := ⟨[(4, []), (4, []), (2, []), (30, []), (4, []), (4, []), (4, [])], (pi [pr 2 [] (sp 6 10 [(cy 7 29), m3] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov), pc 5, pc 3, pr 16 [] (sp 6 10 [(cy 7 29), m3] st ov), pc 17, pc 3])⟩
private noncomputable def s8l79 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (4, []), (22, []), (4, []), (4, [])], (pi [pc 3])⟩
private noncomputable def s8l80 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (2, []), (4, []), (22, []), (4, []), (4, [])], (pi [pc 3])⟩
private noncomputable def s8l81 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (2, []), (30, []), (4, []), (4, []), (4, [])], (pi [pc 5, pc 7, pc 3])⟩
private noncomputable def s8l82 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (4, []), (4, []), (4, []), (4, []), (4, [])], (ssp 5 10 [(cy 7 29), m3] (pi [pc 13]) (pi [pc 3]))⟩
private noncomputable def s8l83 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (4, []), (4, []), (22, []), (4, []), (4, [])], (pi [pr 4 [] (sp 6 10 [(cp 29), m3] st ov)])⟩
private noncomputable def s8l84 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (4, []), (30, []), (4, []), (4, []), (4, [])], (pi [pr 16 [] ov, pc 5])⟩
private noncomputable def s8l85 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (4, []), (2, []), (4, []), (4, []), (4, [])], (pi [pc 7])⟩
private noncomputable def s8l86 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (30, []), (4, []), (22, []), (4, []), (4, [])], (pi [pc 11])⟩
private noncomputable def s8l87 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (2, []), (4, []), (4, []), (4, []), (4, [])], (pi [pc 3, pr 4 [] (sp 6 10 [(cy 7 29), m3] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov), pc 19, pc 3, pr 2 [] (sp 6 10 [(cy 7 29), m3] st ov), pc 5, pc 3, pr 6 [] (sp 6 10 [(cy 7 29), m3] st ov), pr 18 [] (sp 6 10 [(cy 7 29), m3] st ov), pc 3, pc 5, pr 18 [] (sp 6 10 [(cy 7 29), m3] st (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)), pc 3, pc 13])⟩
private noncomputable def s8l88 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (2, []), (30, []), (4, []), (4, []), (4, [])], (pi [pc 3])⟩
private noncomputable def s8l89 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (4, []), (22, []), (4, []), (4, []), (4, [])], (ssp 5 10 [(cp 29), m3] (pi [pr 8 [] ov]) (pi []))⟩
private noncomputable def s8l90 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (4, []), (4, []), (4, []), (4, []), (4, [])], (pi [pc 3, pr 2 [] (sp 6 10 [(cy 7 29), m3] st ov), pc 5, pc 3])⟩
private noncomputable def s8l91 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (4, []), (30, []), (4, []), (4, []), (4, [])], (pi [pc 11])⟩
private noncomputable def s8l92 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (6, []), (22, []), (4, []), (4, []), (4, [])], (pi [pr 16 [] (sp 6 10 [(cp 29), m3] st ov), pc 17, pc 3, pc 5, pr 30 [] (sp 6 10 [(cp 29), m3] st ov)])⟩
private noncomputable def s8l93 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (6, []), (4, []), (4, []), (4, []), (4, [])], (pi [pc 5, pc 3])⟩
private noncomputable def s8l94 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (6, []), (4, []), (2, []), (4, []), (4, []), (4, [])], (ssp 6 10 [(cy 7 29), m3] (pi [pc 3, pc 19, pc 5, pc 3, pc 29, pc 17]) (pi [pc 3, pr 6 [] (sp 5 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 23, pc 3, pr 4 [] (sp 5 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 13, pc 3]))⟩
private noncomputable def s8l95 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (6, []), (4, []), (2, []), (30, []), (4, []), (4, [])], (pi [pc 3, pc 5])⟩
private noncomputable def s8l96 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (4, []), (4, []), (4, []), (4, [])], (ssp 5 10 [(cy 7 29), m3] (pi []) (pi [pc 11]))⟩
private noncomputable def s8l97 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (2, []), (22, []), (4, []), (4, []), (4, [])], (ssp 5 10 [(cp 29), m3] (pi [pc 3, pc 11, pr 4 [] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pc 3, pr 2 [] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)]) (pi [pr 8 [] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pc 3, pr 6 [] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pc 5, pc 3]))⟩
private noncomputable def s8l98 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (2, []), (4, []), (4, []), (4, []), (4, [])], (pi [pc 3, pc 5, pr 16 [] (sp 6 10 [(cy 7 29), m3] st ov), pc 3])⟩
private noncomputable def s8l99 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (2, []), (30, []), (4, []), (4, []), (4, [])], (pi [pc 3])⟩
private noncomputable def s8l100 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (4, []), (22, []), (4, []), (4, []), (4, [])], (pi [pc 3, pr 10 [] (sp 6 10 [(cp 29), m3] st ov), pc 13, pc 3, pc 11])⟩
private noncomputable def s8l101 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (4, []), (4, []), (4, []), (4, []), (4, [])], (pi [pc 11])⟩
private noncomputable def s8l102 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (6, []), (22, []), (4, []), (4, []), (4, [])], (pi [pc 13, pr 4 [] (sp 6 10 [(cp 29), m3] st ov)])⟩
private noncomputable def s8l103 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (6, []), (4, []), (4, []), (4, []), (4, [])], (pi [pc 3])⟩
private noncomputable def s8l104 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (6, []), (4, []), (30, []), (4, []), (4, []), (4, [])], (ssp 6 10 [(cy 7 29), m3] (pi [pr 4 [] (sp 6 6 [] st ov)]) (pi [pc 3]))⟩
private noncomputable def s8l105 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (6, []), (4, []), (2, []), (22, []), (4, []), (4, [])], (ssp 6 10 [(cp 29), m3] (pi [pr 2 [] (sp 5 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pr 4 [] (sp 5 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 3, pc 5, pr 8 [] (sp 5 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 3, pr 6 [] (sp 5 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pr 4 [] (sp 5 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 3, pr 4 [] (sp 5 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 7, pc 3, pc 13]) (pi [pc 3, pc 11, pr 4 [] (sp 5 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 3, pc 23, pc 5, pc 3, pr 2 [] (sp 5 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 17, pc 3, pc 5, pc 13, pc 3, pc 7, pr 4 [] (sp 5 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov)]))⟩
private noncomputable def s8l106 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (6, []), (4, []), (2, []), (4, []), (4, []), (4, [])], (pi [pc 5, pc 3, pc 7, pr 28 [] (sp 7 10 [(cy 7 29), m3] st ov), pc 3])⟩
private noncomputable def s8l107 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (6, []), (4, []), (2, []), (30, []), (4, []), (4, [])], (pi [pc 7])⟩
private noncomputable def s8l108 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (22, []), (4, []), (4, []), (4, [])], (pi [pc 11])⟩
private noncomputable def s8l109 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (4, []), (4, []), (4, []), (4, [])], (pi [])⟩
private noncomputable def s8l110 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (2, []), (30, []), (4, []), (4, []), (4, [])], (pi [pr 18 [] (sp 7 10 [(cy 7 29), m3] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov) ov), pc 3, pc 5, pr 18 [] (sp 7 10 [(cy 7 29), m3] st ov), pc 3, pc 13, pr 30 [] (sp 7 10 [(cy 7 29), m3] st ov), pc 3, pr 2 [] (sp 7 10 [(cy 7 29), m3] st ov), pr 28 [] (sp 7 10 [(cy 7 29), m3] st ov), pc 3, pc 7, pc 5, pc 3])⟩
private noncomputable def s8l111 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (4, []), (30, []), (22, []), (4, []), (4, [])], (ssp 6 10 [(cp 29), m3] (pi []) (pi []))⟩
private noncomputable def s8l112 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (4, []), (30, []), (4, []), (4, []), (4, [])], (pi [pc 5, pc 3, pr 4 [] (sp 7 10 [(cy 7 29), m3] st ov), pc 19, pc 3])⟩
private noncomputable def s8l113 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (4, []), (2, []), (22, []), (4, []), (4, [])], (pi [pc 3, pr 2 [] (sp 7 10 [(cp 29), m3] (sp 5 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov) ov), pr 16 [] (sp 7 10 [(cp 29), m3] st ov), pc 3])⟩
private noncomputable def s8l114 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (4, []), (2, []), (4, []), (4, []), (4, [])], (pi [pr 16 [] ov, pc 3])⟩
private noncomputable def s8l115 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (6, []), (30, []), (22, []), (4, []), (4, [])], (pi [pc 5, pr 30 [] (sp 7 10 [(cp 29), m3] st ov), pc 3, pr 10 [] (sp 7 10 [(cp 29), m3] st ov), pc 13])⟩
private noncomputable def s8l116 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (6, []), (30, []), (4, []), (4, []), (4, [])], (pi [pc 3, pc 11])⟩
private noncomputable def s8l117 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (6, []), (2, []), (22, []), (4, []), (4, [])], (pi [pr 12 [] (sp 7 10 [(cp 29), m3] (sp 5 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov) ov), pr 16 [] (sp 7 10 [(cp 29), m3] st (sp 5 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov))])⟩
private noncomputable def s8l118 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (6, []), (2, []), (4, []), (4, []), (4, [])], (pi [pc 7])⟩
private noncomputable def s8l119 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (6, []), (4, []), (22, []), (4, []), (4, [])], (pi [pr 16 [] (sp 7 10 [(cp 29), m3] st ov)])⟩
private noncomputable def s8l120 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (6, []), (4, []), (4, []), (4, []), (4, [])], (pi [pc 5])⟩
private noncomputable def s8l121 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (4, []), (4, []), (4, []), (4, [])], (pi [pc 5, pc 23, pc 3, pc 11, pr 8 [] (sp 6 10 [(cy 7 29), m3] st ov), pc 3, pr 6 [] (sp 6 10 [(cy 7 29), m3] st ov), pc 7, pc 3, pr 28 [] (sp 6 10 [(cy 7 29), m3] st ov), pc 5, pc 3, pc 13, pr 12 [] (sp 6 10 [(cy 7 29), m3] st ov)])⟩
private noncomputable def s8l122 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (2, []), (22, []), (4, []), (4, []), (4, [])], (pi [pc 3, pr 10 [] (sp 6 10 [(cp 29), m3] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov), pr 4 [] (sp 6 10 [(cp 29), m3] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov), pc 3, pc 17, pc 23, pc 3, pc 13, pc 5, pc 3, pc 7])⟩
private noncomputable def s8l123 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (2, []), (4, []), (4, []), (4, []), (4, [])], (pi [pc 3, pr 2 [] (sp 6 10 [(cy 7 29), m3] st ov), pr 8 [] (sp 6 10 [(cy 7 29), m3] st (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov))])⟩
private noncomputable def s8l124 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (2, []), (30, []), (4, []), (4, []), (4, [])], (pi [pc 3])⟩
private noncomputable def s8l125 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (4, []), (22, []), (4, []), (4, []), (4, [])], (pi [pc 5, pc 3, pc 7, pr 28 [] (sp 6 10 [(cp 29), m3] st ov)])⟩
private noncomputable def s8l126 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (4, []), (4, []), (4, []), (4, []), (4, [])], (pi [pc 11])⟩
private noncomputable def s8l127 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (6, []), (22, []), (4, []), (4, []), (4, [])], (pi [pr 30 [] (sp 6 10 [(cp 29), m3] st ov)])⟩
private noncomputable def s8l128 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (6, []), (4, []), (4, []), (4, []), (4, [])], (pi [pc 3])⟩
private noncomputable def s8l129 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (6, []), (4, []), (30, []), (4, []), (4, []), (4, [])], (ssp 6 10 [(cy 7 29), m3] (pi [pc 5]) (pi [pc 19]))⟩
private noncomputable def s8l130 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (6, []), (4, []), (2, []), (22, []), (4, []), (4, [])], (ssp 6 10 [(cp 29), m3] (pi [pc 3, pc 7, pr 4 [] (sp 5 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 3]) (pi [pc 11, pc 3, pc 5, pr 4 [] (sp 5 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 3]))⟩
private noncomputable def s8l131 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (6, []), (4, []), (2, []), (4, []), (4, []), (4, [])], (pi [pc 5, pr 16 [] (sp 7 10 [(cy 7 29), m3] st ov), pc 3])⟩
private noncomputable def s8l132 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (6, []), (4, []), (2, []), (30, []), (4, []), (4, [])], (pi [pc 3])⟩
private noncomputable def s8l133 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (22, []), (4, []), (4, []), (4, [])], (pi [pc 7])⟩
private noncomputable def s8l134 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (2, []), (30, []), (4, []), (4, []), (4, [])], (pi [pr 2 [] (sp 7 10 [(cy 7 29), m3] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov) ov), pc 11, pc 3, pc 5, pr 16 [] (sp 7 10 [(cy 7 29), m3] st ov), pc 3, pr 6 [] (sp 7 10 [(cy 7 29), m3] st (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov)), pr 4 [] (sp 7 10 [(cy 7 29), m3] st (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov))])⟩
private noncomputable def s8l135 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (4, []), (30, []), (22, []), (4, []), (4, [])], (ssp 6 10 [(cp 29), m3] (pi [pc 3]) (pi [pc 3]))⟩
private noncomputable def s8l136 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (4, []), (30, []), (4, []), (4, []), (4, [])], (pi [pc 3, pc 13, pc 7])⟩
private noncomputable def s8l137 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (4, []), (2, []), (22, []), (4, []), (4, [])], (pi [pr 4 [] ov, pc 5, pc 3])⟩
private noncomputable def s8l138 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (4, []), (2, []), (4, []), (4, []), (4, [])], (pi [pc 3])⟩
private noncomputable def s8l139 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (6, []), (30, []), (22, []), (4, []), (4, [])], (pi [pc 17, pc 5, pc 3, pc 7])⟩
private noncomputable def s8l140 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (6, []), (30, []), (4, []), (4, []), (4, [])], (pi [pc 5, pc 11])⟩
private noncomputable def s8l141 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (6, []), (2, []), (22, []), (4, []), (4, [])], (pi [pr 16 [] (sp 7 10 [(cp 29), m3] st ov)])⟩
private noncomputable def s8l142 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (6, []), (2, []), (4, []), (4, []), (4, [])], (pi [pc 3])⟩
private noncomputable def s8l143 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (6, []), (4, []), (22, []), (4, []), (4, [])], (pi [pc 11, pc 5])⟩
private noncomputable def s8l144 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (6, []), (4, []), (4, []), (4, []), (4, [])], (pi [pr 6 [] (sp 7 10 [(cy 7 29), m3] st ov)])⟩
private noncomputable def s8l145 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (22, []), (4, []), (4, []), (4, [])], (pi [pc 3])⟩
private noncomputable def s8l146 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (2, []), (30, []), (22, []), (4, []), (4, [])], (pi [pc 3, pc 13, pc 5, pc 3, pc 7, pr 6 [] (sp 7 10 [(cp 29), m3] st ov), pc 3, pc 5, pr 40 [] (sp 7 10 [(cp 29), m3] st ov), pc 3, pc 19])⟩
private noncomputable def s8l147 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (2, []), (30, []), (4, []), (4, []), (4, [])], (pi [pr 2 [] ov, pr 8 [] (sp 7 10 [(cy 7 29), m3] st ov), pc 3])⟩
private noncomputable def s8l148 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (4, []), (30, []), (22, []), (4, []), (4, [])], (pi [pr 28 [] (sp 7 10 [(cp 29), m3] st ov), pc 3, pc 5])⟩
private noncomputable def s8l149 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (4, []), (30, []), (4, []), (4, []), (4, [])], (pi [pc 11, pc 3])⟩
private noncomputable def s8l150 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (4, []), (2, []), (22, []), (4, []), (4, [])], (pi [pc 5])⟩
private noncomputable def s8l151 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (4, []), (2, []), (4, []), (4, []), (4, [])], (pi [pc 5])⟩
private noncomputable def s8l152 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (6, []), (30, []), (22, []), (4, []), (4, [])], (pi [pr 4 [] (sp 7 10 [(cp 29), m3] st ov)])⟩
private noncomputable def s8l153 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (6, []), (30, []), (4, []), (4, []), (4, [])], (pi [pr 10 [] (sp 7 10 [(cy 7 29), m3] st ov)])⟩
private noncomputable def s8l154 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (6, []), (2, []), (22, []), (4, []), (4, [])], (pi [pc 3])⟩
private noncomputable def s8l155 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (6, []), (4, []), (22, []), (4, []), (4, [])], (pi [pr 10 [] (sp 7 10 [(cp 29), m3] st ov)])⟩
private noncomputable def s8l156 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (4, []), (22, []), (4, []), (4, [])], (pi [pc 3, pc 11, pc 5, pc 3, pr 2 [] (sp 7 10 [(cp 29), m3] st ov), pc 13, pc 3])⟩
private noncomputable def s8l157 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (30, []), (22, []), (4, []), (4, [])], (pi [pc 7])⟩
private noncomputable def s8l158 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (2, []), (4, []), (4, []), (4, [])], (ssp 6 10 [(cy 7 29), m3] (pi [pc 3, pc 5, pc 31, pc 3, pr 2 [] (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pr 8 [] (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pc 3, pc 13, pc 19, pc 3]) (pi [pc 3, pr 6 [] (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pr 4 [] (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pc 3, pc 5, pr 6 [] (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pc 3, pc 17, pc 11, pc 3, pc 29, pr 8 [] (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 6 10 [(cy 7 29), (cp 7)] st ov))]))⟩
private noncomputable def s8l159 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (4, []), (4, []), (4, []), (4, [])], (pi [pc 3, pc 7, pr 12 [] (sp 7 10 [(cy 7 29), m3] st ov), pc 3, pr 4 [] (sp 7 10 [(cy 7 29), m3] st ov), pc 5, pc 3, pr 30 [] (sp 7 10 [(cy 7 29), m3] st ov)])⟩
private noncomputable def s8l160 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (4, []), (4, []), (4, [])], (pi [pc 13, pc 3, pr 12 [] (sp 7 10 [(cy 7 29), m3] st ov)])⟩
private noncomputable def s8l161 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (4, []), (2, []), (4, []), (4, [])], (ssp 7 10 [(cy 7 29), m3] (ssp 6 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (pi []) (pi [])) (ssp 6 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (pi []) (pi [])))⟩

noncomputable def shard8Certs : BTree SecondLargestSubsetCert :=
  (bn 569877 s8l81 (bn 320021 s8l40 (bn 188949 s8l20 (bn 123413 s8l10 (bn 105493 s8l5 (bn 63509 s8l2 (bn 62485 s8l1 (bn 60437 s8l0 be be) be) (bn 95253 s8l4 (bn 93205 s8l3 be be) be)) (bn 117781 s8l8 (bn 111125 s8l7 (bn 109589 s8l6 be be) be) (bn 119317 s8l9 be be))) (bn 171029 s8l15 (bn 158741 s8l13 (bn 154645 s8l12 (bn 146453 s8l11 be be) be) (bn 160277 s8l14 be be)) (bn 183317 s8l18 (bn 176661 s8l17 (bn 175125 s8l16 be be) be) (bn 184853 s8l19 be be)))) (bn 258069 s8l30 (bn 217621 s8l25 (bn 209429 s8l23 (bn 207893 s8l22 (bn 203797 s8l21 be be) be) (bn 215573 s8l24 be be)) (bn 231957 s8l28 (bn 230933 s8l27 (bn 221717 s8l26 be be) be) (bn 234005 s8l29 be be))) (bn 302101 s8l35 (bn 289813 s8l33 (bn 285717 s8l32 (bn 277525 s8l31 be be) be) (bn 291349 s8l34 be be)) (bn 314389 s8l38 (bn 307733 s8l37 (bn 306197 s8l36 be be) be) (bn 315925 s8l39 be be))))) (bn 454677 s8l61 (bn 389141 s8l51 (bn 348693 s8l46 (bn 338965 s8l43 (bn 338453 s8l42 (bn 334869 s8l41 be be) be) (bn 346645 s8l45 (bn 340501 s8l44 be be) be)) (bn 363029 s8l49 (bn 362005 s8l48 (bn 352789 s8l47 be be) be) (bn 365077 s8l50 be be))) (bn 412181 s8l56 (bn 406037 s8l54 (bn 403989 s8l53 (bn 400405 s8l52 be be) be) (bn 411157 s8l55 be be)) (bn 428565 s8l59 (bn 427541 s8l58 (bn 414229 s8l57 be be) be) (bn 452629 s8l60 be be)))) (bn 500757 s8l71 (bn 484373 s8l66 (bn 473109 s8l64 (bn 461333 s8l63 (bn 460309 s8l62 be be) be) (bn 481301 s8l65 be be)) (bn 496661 s8l69 (bn 487445 s8l68 (bn 485397 s8l67 be be) be) (bn 497685 s8l70 be be))) (bn 547861 s8l76 (bn 509973 s8l74 (bn 508949 s8l73 (bn 501781 s8l72 be be) be) (bn 539669 s8l75 be be)) (bn 564245 s8l79 (bn 553493 s8l78 (bn 551957 s8l77 be be) be) (bn 568341 s8l80 be be)))))) (bn 796181 s8l122 (bn 689685 s8l102 (bn 624149 s8l92 (bn 600597 s8l87 (bn 578069 s8l84 (bn 576533 s8l83 (bn 576021 s8l82 be be) be) (bn 597013 s8l86 (bn 582165 s8l85 be be) be)) (bn 608789 s8l90 (bn 607765 s8l89 (bn 602645 s8l88 be be) be) (bn 610837 s8l91 be be))) (bn 665109 s8l97 (bn 651285 s8l95 (bn 649237 s8l94 (bn 625173 s8l93 be be) be) (bn 662037 s8l96 be be)) (bn 673301 s8l100 (bn 668181 s8l99 (bn 666133 s8l98 be be) be) (bn 674325 s8l101 be be)))) (bn 743445 s8l112 (bn 716821 s8l107 (bn 713749 s8l105 (bn 710677 s8l104 (bn 690709 s8l103 be be) be) (bn 714773 s8l106 be be)) (bn 735253 s8l110 (bn 723477 s8l109 (bn 722453 s8l108 be be) be) (bn 742421 s8l111 be be))) (bn 762901 s8l117 (bn 758805 s8l115 (bn 747541 s8l114 (bn 746517 s8l113 be be) be) (bn 759829 s8l116 be be)) (bn 772117 s8l120 (bn 771093 s8l119 (bn 763925 s8l118 be be) be) (bn 793109 s8l121 be be))))) (bn 894997 s8l142 (bn 847893 s8l132 (bn 820757 s8l127 (bn 804373 s8l125 (bn 799253 s8l124 (bn 797205 s8l123 be be) be) (bn 805397 s8l126 be be)) (bn 844821 s8l130 (bn 841749 s8l129 (bn 821781 s8l128 be be) be) (bn 845845 s8l131 be be))) (bn 877589 s8l137 (bn 873493 s8l135 (bn 866325 s8l134 (bn 853525 s8l133 be be) be) (bn 874517 s8l136 be be)) (bn 890901 s8l140 (bn 889877 s8l139 (bn 878613 s8l138 be be) be) (bn 893973 s8l141 be be)))) (bn 955413 s8l152 (bn 931861 s8l147 (bn 919061 s8l145 (bn 903189 s8l144 (bn 902165 s8l143 be be) be) (bn 930837 s8l146 be be)) (bn 943125 s8l150 (bn 940053 s8l149 (bn 939029 s8l148 be be) be) (bn 944149 s8l151 be be))) (bn 988181 s8l157 (bn 967701 s8l155 (bn 959509 s8l154 (bn 956437 s8l153 be be) be) (bn 986133 s8l156 be be)) (bn 1016341 s8l160 (bn 999957 s8l159 (bn 991765 s8l158 be be) be) (bn 1040405 s8l161 be be)))))))

theorem shard8_ok :
    checkSecondLargestShard 103 204 103 13 shard8State shard8Certs = true :=
  rfl

end UALBF.QPN.SecondLargest.SecondLargest71Cert
