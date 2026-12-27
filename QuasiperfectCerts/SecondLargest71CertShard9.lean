import Quasiperfect.Kernel.SecondLargestCore
/-! Auto-generated pure-kernel second-largest prime factor shard `9` (`B = 71`, 109 leaves).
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

def shard9State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67],
    chosen := [19, 17, 13, 3],
    has3 := true,
    has5 := false,
    v3Fixed4 := true,
    v7Fixed2 := false,
    count := 4,
    eNum := 12597,
    eDen := 6912,
    uNum := 508079,
    uDen := 279936,
    lNum := 59140456170915585355591376642561,
    lDen := 32591217961452261725270720777961,
    mask := 113,
    bit := 128 }

private noncomputable def s9l0 : SecondLargestSubsetCert := ⟨[(30, []), (4, []), (22, []), (16, []), (2, []), (6, []), (4, [])], (ssp 4 10 [m8, m8, (cp 19)] (pi [pc 3]) (pi []))⟩
private noncomputable def s9l1 : SecondLargestSubsetCert := ⟨[(2, []), (4, []), (22, []), (16, []), (2, []), (6, []), (4, [])], (pi [pc 3, pc 5, pc 7, pc 3, pc 13])⟩
private noncomputable def s9l2 : SecondLargestSubsetCert := ⟨[(2, []), (30, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (ssp 4 10 [m8, m8, (cp 19)] (pi [pc 3, pc 17, pc 5, pc 3, pc 19, pc 7, pc 3, pc 5, pc 23, pc 3, pr 2 [] (sp 1 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pc 29, pc 3, pr 2 [] (sp 1 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)]) (ssp 0 16 [m8, m8, (pm 487), (cp 23), m8, m8] (pi [pc 19]) (pi [])))⟩
private noncomputable def s9l3 : SecondLargestSubsetCert := ⟨[(4, []), (4, []), (22, []), (16, []), (2, []), (6, []), (4, [])], (pi [pc 3, pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 5, pc 3])⟩
private noncomputable def s9l4 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (ssp 4 10 [m8, m8, (cp 19)] (pi []) (pi []))⟩
private noncomputable def s9l5 : SecondLargestSubsetCert := ⟨[(4, []), (2, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (pi [pc 7, pc 3, pc 13, pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s9l6 : SecondLargestSubsetCert := ⟨[(6, []), (4, []), (22, []), (16, []), (2, []), (6, []), (4, [])], (pi [pr 4 [] ov, pc 3])⟩
private noncomputable def s9l7 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (pi [pc 3, pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 7, pc 3, pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 5, pc 3, pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s9l8 : SecondLargestSubsetCert := ⟨[(6, []), (2, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (pi [pr 6 [] ov, pc 3, pc 5])⟩
private noncomputable def s9l9 : SecondLargestSubsetCert := ⟨[(6, []), (4, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (pi [pc 3, pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s9l10 : SecondLargestSubsetCert := ⟨[(6, []), (4, []), (2, []), (30, []), (16, []), (2, []), (6, []), (4, [])], (ssp 5 10 [m8, m8, (cp 19)] (ssp 2 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (pi [pc 7]) (pi [pc 3])) sov)⟩
private noncomputable def s9l11 : SecondLargestSubsetCert := ⟨[(30, []), (4, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (ssp 4 10 [m8, m8, (cp 19)] (pi [pc 5]) (pi [pr 4 [] ov]))⟩
private noncomputable def s9l12 : SecondLargestSubsetCert := ⟨[(30, []), (30, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (pi [pr 16 [] ov, pc 3, pc 7])⟩
private noncomputable def s9l13 : SecondLargestSubsetCert := ⟨[(30, []), (2, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (pi [pc 3, pr 10 [] (sp 5 10 [m8, m8, (cp 19)] st (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov))])⟩
private noncomputable def s9l14 : SecondLargestSubsetCert := ⟨[(30, []), (4, []), (2, []), (30, []), (16, []), (2, []), (6, []), (4, [])], (ssp 5 10 [m8, m8, (cp 19)] (pi [pr 2 [] (sp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov)]) (pi [pc 5, pc 3]))⟩
private noncomputable def s9l15 : SecondLargestSubsetCert := ⟨[(30, []), (6, []), (2, []), (30, []), (16, []), (2, []), (6, []), (4, [])], (pi [pc 5, pc 7, pc 3, pc 13, pr 4 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3])⟩
private noncomputable def s9l16 : SecondLargestSubsetCert := ⟨[(30, []), (6, []), (4, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (ssp 5 10 [m8, m8, (cp 19)] (pi [pc 3]) (pi [pr 2 [] ov, pc 7]))⟩
private noncomputable def s9l17 : SecondLargestSubsetCert := ⟨[(30, []), (6, []), (4, []), (30, []), (16, []), (2, []), (6, []), (4, [])], (pi [pr 16 [] ov, pc 5, pc 3, pr 4 [] (sp 6 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s9l18 : SecondLargestSubsetCert := ⟨[(30, []), (6, []), (4, []), (2, []), (16, []), (2, []), (6, []), (4, [])], (pi [pc 3, pc 7, pc 11])⟩
private noncomputable def s9l19 : SecondLargestSubsetCert := ⟨[(12, []), (22, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (ssp 4 10 [m8, m8, (cp 19)] (pi [pc 3]) (pi [pc 5]))⟩
private noncomputable def s9l20 : SecondLargestSubsetCert := ⟨[(12, []), (4, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (pi [pc 11, pc 7, pc 3, pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pr 6 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pr 2 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 5, pc 3, pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 19, pc 3, pc 5])⟩
private noncomputable def s9l21 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (pi [pc 11, pc 3])⟩
private noncomputable def s9l22 : SecondLargestSubsetCert := ⟨[(12, []), (4, []), (2, []), (30, []), (16, []), (2, []), (6, []), (4, [])], (pi [pc 3, pc 13, pr 4 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3, pr 4 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pr 6 [] (sp 6 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s9l23 : SecondLargestSubsetCert := ⟨[(12, []), (6, []), (2, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (ssp 5 10 [m8, m8, (cp 19)] (pi [pr 6 [] ov, pc 3, pc 7, pc 5, pc 3, pr 2 [] (sp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov)]) (pi [pr 6 [] ov, pc 3, pc 7, pc 17, pc 3, pc 19, pr 8 [] (sp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 3]))⟩
private noncomputable def s9l24 : SecondLargestSubsetCert := ⟨[(12, []), (6, []), (2, []), (30, []), (16, []), (2, []), (6, []), (4, [])], (pi [pc 3, pc 5, pr 16 [] (sp 6 10 [m8, m8, (cp 19)] st (sp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov))])⟩
private noncomputable def s9l25 : SecondLargestSubsetCert := ⟨[(12, []), (6, []), (4, []), (22, []), (16, []), (2, []), (6, []), (4, [])], (ssp 5 10 [m8, m8, (cp 19)] (pi [pc 13, pc 71, pc 3, pc 7]) sov)⟩
private noncomputable def s9l26 : SecondLargestSubsetCert := ⟨[(12, []), (6, []), (4, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (ssp 5 10 [m8, m8, (cp 19)] (pi [pc 5]) (pi [pc 3]))⟩
private noncomputable def s9l27 : SecondLargestSubsetCert := ⟨[(12, []), (6, []), (4, []), (30, []), (16, []), (2, []), (6, []), (4, [])], (pi [pc 3, pr 16 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 7])⟩
private noncomputable def s9l28 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (30, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (ssp 5 10 [m8, m8, (cp 19)] (pi []) (pi []))⟩
private noncomputable def s9l29 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (2, []), (22, []), (16, []), (2, []), (6, []), (4, [])], (ssp 5 10 [m8, m8, (cp 19)] (pi [pc 3, pc 11, pr 4 [] (sp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 3]) (pi [pr 2 [] ov, pc 5, pc 3, pc 11, pc 13, pc 3]))⟩
private noncomputable def s9l30 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (2, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (pi [pc 3, pc 5, pr 16 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3, pr 10 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pr 28 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3, pc 7, pc 17])⟩
private noncomputable def s9l31 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (2, []), (30, []), (16, []), (2, []), (6, []), (4, [])], (pi [pc 3, pr 10 [] (sp 6 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s9l32 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (4, []), (22, []), (16, []), (2, []), (6, []), (4, [])], (ssp 5 10 [m8, m8, (cp 19)] (pi []) (pi [pr 10 [] ov]))⟩
private noncomputable def s9l33 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (4, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (pi [pc 11, pr 36 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3, pc 5, pc 7])⟩
private noncomputable def s9l34 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (6, []), (22, []), (16, []), (2, []), (6, []), (4, [])], (pi [pc 13, pr 4 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3, pr 4 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pr 6 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3])⟩
private noncomputable def s9l35 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (6, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (pi [pc 3, pr 6 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pr 6 [] (sp 6 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s9l36 : SecondLargestSubsetCert := ⟨[(6, []), (22, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (ssp 4 10 [m8, m8, (cp 19)] (pi []) (pi [pc 7]))⟩
private noncomputable def s9l37 : SecondLargestSubsetCert := ⟨[(6, []), (4, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (pi [pc 3, pc 7, pc 17, pc 3, pr 6 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 5, pc 3, pc 13, pc 7, pc 3])⟩
private noncomputable def s9l38 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (pi [pr 10 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 5])⟩
private noncomputable def s9l39 : SecondLargestSubsetCert := ⟨[(6, []), (4, []), (2, []), (30, []), (16, []), (2, []), (6, []), (4, [])], (pi [pc 3, pr 30 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pr 4 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3, pc 7])⟩
private noncomputable def s9l40 : SecondLargestSubsetCert := ⟨[(6, []), (6, []), (2, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (ssp 5 10 [m8, m8, (cp 19)] (pi [pc 5, pc 3, pr 10 [] (sp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov)]) (pi [pc 3, pr 18 [] (sp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pr 4 [] (sp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov)]))⟩
private noncomputable def s9l41 : SecondLargestSubsetCert := ⟨[(6, []), (6, []), (2, []), (30, []), (16, []), (2, []), (6, []), (4, [])], (pi [pc 3, pc 11])⟩
private noncomputable def s9l42 : SecondLargestSubsetCert := ⟨[(6, []), (6, []), (4, []), (22, []), (16, []), (2, []), (6, []), (4, [])], (ssp 5 10 [m8, m8, (cp 19)] (pi [pr 4 [] ov]) (pi []))⟩
private noncomputable def s9l43 : SecondLargestSubsetCert := ⟨[(6, []), (6, []), (4, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (pi [pc 7, pc 3, pr 16 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pr 6 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3, pr 2 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 5, pc 3, pr 4 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 19, pc 3, pc 5, pr 4 [] (sp 6 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s9l44 : SecondLargestSubsetCert := ⟨[(6, []), (6, []), (4, []), (30, []), (16, []), (2, []), (6, []), (4, [])], (pi [pc 11, pc 3])⟩
private noncomputable def s9l45 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (30, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (ssp 5 10 [m8, m8, (cp 19)] (pi [pc 3]) (pi []))⟩
private noncomputable def s9l46 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (2, []), (22, []), (16, []), (2, []), (6, []), (4, [])], (ssp 5 10 [m8, m8, (cp 19)] (pi [pc 3, pr 10 [] (sp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pr 4 [] (sp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov)]) (pi [pc 7, pc 11, pc 3]))⟩
private noncomputable def s9l47 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (2, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (pi [pc 3, pr 2 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pr 8 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3, pc 5, pc 13, pc 3])⟩
private noncomputable def s9l48 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (2, []), (30, []), (16, []), (2, []), (6, []), (4, [])], (pi [pc 3])⟩
private noncomputable def s9l49 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (4, []), (22, []), (16, []), (2, []), (6, []), (4, [])], (pi [pc 5, pc 3, pc 7, pr 28 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3, pc 5, pr 8 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3, pc 11, pc 7, pc 3, pr 16 [] (sp 6 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s9l50 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (4, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (pi [pc 11, pc 3, pr 12 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pr 16 [] (sp 6 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s9l51 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (6, []), (22, []), (16, []), (2, []), (6, []), (4, [])], (pi [pr 30 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pr 4 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3, pc 7])⟩
private noncomputable def s9l52 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (6, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (pi [pc 3, pr 10 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pr 4 [] (sp 6 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s9l53 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (22, []), (16, []), (2, []), (6, []), (4, [])], (ssp 5 10 [m8, m8, (cp 19)] (pi [pc 3]) (pi [pc 5]))⟩
private noncomputable def s9l54 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (pi [pc 17, pc 3, pr 6 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 5, pc 3, pc 13, pc 7, pc 3, pc 5, pr 28 [] (sp 6 10 [m8, m8, (cp 307)] st ov)])⟩
private noncomputable def s9l55 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (2, []), (22, []), (16, []), (2, []), (6, []), (4, [])], (pi [pc 7, pc 3, pr 4 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 5, pc 3, pr 16 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pr 4 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3])⟩
private noncomputable def s9l56 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (2, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (pi [pr 12 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3, pr 2 [] (sp 6 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s9l57 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (4, []), (22, []), (16, []), (2, []), (6, []), (4, [])], (pi [pr 4 [] ov, pc 3, pc 7, pc 5, pc 3])⟩
private noncomputable def s9l58 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (4, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (pi [pr 10 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pr 4 [] (sp 6 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s9l59 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (6, []), (22, []), (16, []), (2, []), (6, []), (4, [])], (pi [pc 11, pc 5])⟩
private noncomputable def s9l60 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (6, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (pi [pr 4 [] ov, pr 6 [] (sp 6 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s9l61 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (ssp 5 10 [m8, m8, (cp 19)] (pi [pc 11, pc 17, pc 3, pc 13]) sov)⟩
private noncomputable def s9l62 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (22, []), (16, []), (2, []), (6, []), (4, [])], (pi [pc 3, pr 4 [] (sp 6 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s9l63 : SecondLargestSubsetCert := ⟨[(4, []), (22, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (pi [pc 7, pr 22 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 13, pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pr 2 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 5, pc 3, pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 17, pc 3, pc 5, pr 30 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pr 10 [] (sp 5 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s9l64 : SecondLargestSubsetCert := ⟨[(4, []), (4, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (pi [pc 3, pc 7, pc 5, pc 3, pc 11])⟩
private noncomputable def s9l65 : SecondLargestSubsetCert := ⟨[(4, []), (4, []), (2, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (ssp 5 10 [m8, m8, (cp 19)] (pi [pc 3, pr 2 [] (sp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pr 4 [] (sp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 3, pc 5, pc 19]) (pi [pr 4 [] (sp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 3, pr 4 [] (sp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 7, pc 3, pr 2 [] (sp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 11]))⟩
private noncomputable def s9l66 : SecondLargestSubsetCert := ⟨[(4, []), (4, []), (2, []), (30, []), (16, []), (2, []), (6, []), (4, [])], (pi [pr 6 [] ov, pc 3, pc 5])⟩
private noncomputable def s9l67 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (ssp 5 10 [m8, m8, (cp 19)] (pi [pc 3]) (pi [pc 3]))⟩
private noncomputable def s9l68 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (2, []), (22, []), (16, []), (2, []), (6, []), (4, [])], (ssp 5 10 [m8, m8, (cp 19)] (pi [pc 3, pc 7, pc 5, pc 3, pr 2 [] (sp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pr 4 [] (sp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 3, pc 5]) (pi [pr 8 [] (sp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 3, pc 5, pr 4 [] (sp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 3, pc 11, pc 31, pc 3, pc 7, pc 13, pc 3, pc 17, pc 5]))⟩
private noncomputable def s9l69 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (2, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (pi [pr 28 [] (sp 6 10 [m8, m8, (cp 307)] (sp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov) ov), pc 3, pr 2 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pr 16 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3, pr 6 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 11, pc 3, pc 17, pc 5, pc 3])⟩
private noncomputable def s9l70 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (2, []), (30, []), (16, []), (2, []), (6, []), (4, [])], (pi [pc 3, pc 7])⟩
private noncomputable def s9l71 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (4, []), (22, []), (16, []), (2, []), (6, []), (4, [])], (ssp 5 10 [m8, m8, (cp 19)] (pi []) (pi [pc 3]))⟩
private noncomputable def s9l72 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (4, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (pi [pr 4 [] ov, pr 6 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3, pr 16 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 5, pc 3])⟩
private noncomputable def s9l73 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (4, []), (30, []), (16, []), (2, []), (6, []), (4, [])], (pi [pr 4 [] (sp 6 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s9l74 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (30, []), (22, []), (16, []), (2, []), (6, []), (4, [])], (ssp 5 10 [m8, m8, (cp 19)] (pi []) (pi [pc 43]))⟩
private noncomputable def s9l75 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (30, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (pi [pc 3, pc 5, pr 8 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3, pc 11, pc 7, pc 3, pr 16 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pr 6 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3, pr 2 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 5, pc 3])⟩
private noncomputable def s9l76 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (2, []), (22, []), (16, []), (2, []), (6, []), (4, [])], (pi [pr 6 [] (sp 6 10 [m8, m8, (cp 19)] (sp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov) ov), pc 5, pc 3, pc 13, pc 7, pc 3, pc 5, pr 28 [] (sp 6 10 [m8, m8, (cp 307)] st ov), pc 3, pr 2 [] (sp 6 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s9l77 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (2, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (pi [pc 5, pc 3, pr 4 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pr 16 [] (sp 6 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s9l78 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (4, []), (22, []), (16, []), (2, []), (6, []), (4, [])], (pi [pc 3, pc 13, pr 4 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3, pr 4 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pr 6 [] (sp 6 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s9l79 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (4, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (pi [pc 3, pr 6 [] (sp 6 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s9l80 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (6, []), (22, []), (16, []), (2, []), (6, []), (4, [])], (pi [pc 3, pc 5, pr 16 [] (sp 6 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s9l81 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (6, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (pi [pr 10 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 5])⟩
private noncomputable def s9l82 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (22, []), (16, []), (2, []), (6, []), (4, [])], (pi [pc 13, pr 4 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3, pr 2 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 5, pc 3, pr 16 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 17, pc 3, pc 5, pr 30 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3, pr 10 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 13, pc 3, pc 11])⟩
private noncomputable def s9l83 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (pi [pc 7, pc 5, pc 3, pc 11, pr 36 [] (sp 6 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s9l84 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (2, []), (22, []), (16, []), (2, []), (6, []), (4, [])], (pi [pc 11, pc 3, pr 12 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pr 16 [] (sp 6 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s9l85 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (2, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (pi [pr 16 [] (sp 6 10 [m8, m8, (cp 19)] (sp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov) ov), pc 7])⟩
private noncomputable def s9l86 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (4, []), (22, []), (16, []), (2, []), (6, []), (4, [])], (pi [pc 3, pc 5, pr 16 [] (sp 6 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s9l87 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (4, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (pi [pr 10 [] ov, pc 5])⟩
private noncomputable def s9l88 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (6, []), (22, []), (16, []), (2, []), (6, []), (4, [])], (pi [pc 3, pc 7])⟩
private noncomputable def s9l89 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (ssp 5 10 [m8, m8, (cp 19)] (pi [pc 3]) (pi [pc 5]))⟩
private noncomputable def s9l90 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (6, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (ssp 6 10 [m8, m8, (cp 19)] (pi []) (pi [pr 4 [] ov]))⟩
private noncomputable def s9l91 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (22, []), (16, []), (2, []), (6, []), (4, [])], (pi [pr 2 [] ov, pr 16 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3, pr 6 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 11, pc 3, pc 17, pc 5, pc 3, pc 7, pr 28 [] (sp 6 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s9l92 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (pi [pr 16 [] ov, pc 3, pc 5, pc 11])⟩
private noncomputable def s9l93 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (2, []), (22, []), (16, []), (2, []), (6, []), (4, [])], (pi [pc 13, pc 3, pr 16 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 5])⟩
private noncomputable def s9l94 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (2, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (pi [pc 11, pc 3, pc 5])⟩
private noncomputable def s9l95 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (4, []), (22, []), (16, []), (2, []), (6, []), (4, [])], (pi [pc 3, pc 11, pc 5])⟩
private noncomputable def s9l96 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (4, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (pi [pr 4 [] ov, pr 6 [] (sp 6 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s9l97 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (6, []), (22, []), (16, []), (2, []), (6, []), (4, [])], (pi [pc 3])⟩
private noncomputable def s9l98 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (ssp 5 10 [m8, m8, (cp 19)] (pi [pc 3]) (pi [pr 12 [] ov]))⟩
private noncomputable def s9l99 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (6, []), (2, []), (16, []), (2, []), (6, []), (4, [])], (ssp 6 10 [m8, m8, (cp 19)] (ssp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (pi [pc 5]) (pi [pc 13])) (ssp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (pi []) (pi [])))⟩
private noncomputable def s9l100 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (6, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (ssp 6 10 [m8, m8, (cp 19)] (pi []) (pi [pc 3]))⟩
private noncomputable def s9l101 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (pi [pr 8 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3, pc 5, pc 13, pc 3, pr 12 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 11])⟩
private noncomputable def s9l102 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (4, []), (2, []), (16, []), (2, []), (6, []), (4, [])], (ssp 6 10 [m8, m8, (cp 19)] (ssp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (pi []) (pi [pc 11])) (ssp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (pi []) (pi [pc 3])))⟩
private noncomputable def s9l103 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (6, []), (2, []), (16, []), (2, []), (6, []), (4, [])], (ssp 6 10 [m8, m8, (cp 19)] (pi [pc 7]) (pi [pr 2 [] ov, pc 11]))⟩
private noncomputable def s9l104 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (6, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (pi [pr 10 [] (sp 7 10 [m8, m8, (cp 19)] st ov), pr 28 [] (sp 7 10 [m8, m8, (cp 19)] st ov), pc 3, pc 7, pc 17, pc 3, pr 6 [] (sp 7 10 [m8, m8, (cp 19)] st ov), pc 5])⟩
private noncomputable def s9l105 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (30, []), (16, []), (2, []), (6, []), (4, [])], (ssp 6 10 [m8, m8, (cp 19)] (pi []) (pi []))⟩
private noncomputable def s9l106 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (2, []), (16, []), (2, []), (6, []), (4, [])], (pi [pc 5, pc 3, pc 11, pr 36 [] (sp 7 10 [m8, m8, (cp 19)] st ov), pc 3])⟩
private noncomputable def s9l107 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (pi [pr 2 [] (sp 7 10 [m8, m8, (cp 19)] st ov), pc 13, pc 3])⟩
private noncomputable def s9l108 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (16, []), (2, []), (6, []), (4, [])], (pi [pc 5, pr 4 [] (sp 7 10 [m8, m8, (cp 19)] st ov)])⟩

noncomputable def shard9Certs : BTree SecondLargestSubsetCert :=
  (bn 399813 s9l54 (bn 184773 s9l27 (bn 74693 s9l13 (bn 36293 s9l6 (bn 19909 s9l3 (bn 11717 s9l1 (bn 7621 s9l0 be be) (bn 13253 s9l2 be be)) (bn 25541 s9l5 (bn 21445 s9l4 be be) be)) (bn 61893 s9l10 (bn 41925 s9l8 (bn 37829 s9l7 be be) (bn 50117 s9l9 be be)) (bn 70597 s9l12 (bn 68549 s9l11 be be) be))) (bn 134085 s9l20 (bn 119237 s9l17 (bn 111045 s9l15 (bn 94661 s9l14 be be) (bn 117189 s9l16 be be)) (bn 133061 s9l19 (bn 123333 s9l18 be be) be)) (bn 176581 s9l24 (bn 160197 s9l22 (bn 136133 s9l21 be be) (bn 174533 s9l23 be be)) (bn 182725 s9l26 (bn 181701 s9l25 be be) be)))) (bn 307653 s9l41 (bn 230853 s9l34 (bn 209349 s9l31 (bn 206277 s9l29 (bn 203205 s9l28 be be) (bn 207301 s9l30 be be)) (bn 215493 s9l33 (bn 214469 s9l32 be be) be)) (bn 267205 s9l38 (bn 264133 s9l36 (bn 231877 s9l35 be be) (bn 265157 s9l37 be be)) (bn 305605 s9l40 (bn 291269 s9l39 be be) be))) (bn 340421 s9l48 (bn 334277 s9l45 (bn 313797 s9l43 (bn 312773 s9l42 be be) (bn 315845 s9l44 be be)) (bn 338373 s9l47 (bn 337349 s9l46 be be) be)) (bn 361925 s9l51 (bn 346565 s9l50 (bn 345541 s9l49 be be) be) (bn 398789 s9l53 (bn 362949 s9l52 be be) be))))) (bn 660933 s9l82 (bn 566725 s9l68 (bn 459717 s9l61 (bn 412101 s9l58 (bn 403909 s9l56 (bn 402885 s9l55 be be) (bn 411077 s9l57 be be)) (bn 428485 s9l60 (bn 427461 s9l59 be be) be)) (bn 551365 s9l65 (bn 526277 s9l63 (bn 460229 s9l62 be be) (bn 527301 s9l64 be be)) (bn 563653 s9l67 (bn 553413 s9l66 be be) be))) (bn 596421 s9l75 (bn 575941 s9l72 (bn 569797 s9l70 (bn 567749 s9l69 be be) (bn 574917 s9l71 be be)) (bn 595397 s9l74 (bn 577989 s9l73 be be) be)) (bn 608709 s9l79 (bn 600517 s9l77 (bn 599493 s9l76 be be) (bn 607685 s9l78 be be)) (bn 625093 s9l81 (bn 624069 s9l80 be be) be)))) (bn 805317 s9l96 (bn 721861 s9l89 (bn 673221 s9l86 (bn 665029 s9l84 (bn 661957 s9l83 be be) (bn 666053 s9l85 be be)) (bn 689605 s9l88 (bn 674245 s9l87 be be) be)) (bn 796101 s9l93 (bn 792005 s9l91 (bn 770501 s9l90 be be) (bn 793029 s9l92 be be)) (bn 804293 s9l95 (bn 797125 s9l94 be be) be))) (bn 958917 s9l103 (bn 901573 s9l100 (bn 852933 s9l98 (bn 820677 s9l97 be be) (bn 893381 s9l99 be be)) (bn 942533 s9l102 (bn 918469 s9l101 be be) be)) (bn 991685 s9l106 (bn 987589 s9l105 (bn 967109 s9l104 be be) be) (bn 1016261 s9l108 (bn 999877 s9l107 be be) be))))))

theorem shard9_ok :
    checkSecondLargestShard 103 204 103 13 shard9State shard9Certs = true :=
  rfl

end UALBF.QPN.SecondLargest.SecondLargest71Cert
