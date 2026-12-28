import Quasiperfect.Kernel.SecondLargestCore
/-! Auto-generated pure-kernel second-largest prime factor shard `31` (`B = 71`, 97 leaves).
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

def shard31State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67],
    chosen := [11, 3],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 2,
    eNum := 33,
    eDen := 20,
    uNum := 33,
    uDen := 20,
    lNum := 40292265868552552098697,
    lDen := 24419570388426652814001,
    mask := 9,
    bit := 128 }

private noncomputable def s31l0 : SecondLargestSubsetCert := ⟨[(4, []), (2, []), (30, []), (4, []), (22, []), (4, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s31l1 : SecondLargestSubsetCert := ⟨[(6, []), (2, []), (30, []), (4, []), (22, []), (4, []), (16, []), (12, [])], (pi [pc 5])⟩
private noncomputable def s31l2 : SecondLargestSubsetCert := ⟨[(6, []), (4, []), (30, []), (4, []), (22, []), (4, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s31l3 : SecondLargestSubsetCert := ⟨[(30, []), (2, []), (30, []), (4, []), (22, []), (4, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s31l4 : SecondLargestSubsetCert := ⟨[(30, []), (6, []), (4, []), (2, []), (30, []), (4, []), (22, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s31l5 : SecondLargestSubsetCert := ⟨[(12, []), (6, []), (4, []), (2, []), (30, []), (4, []), (4, []), (16, []), (12, [])], (pi [pc 5, pr 4 [] (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pc 3, pr 4 [] (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pr 6 [] (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pc 3, pr 2 [] (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pc 7, pc 3])⟩
private noncomputable def s31l6 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (4, []), (2, []), (30, []), (22, []), (4, []), (16, []), (12, [])], (pi [pc 3, pr 2 [] (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pc 7, pc 3, pc 5, pr 8 [] (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pc 3])⟩
private noncomputable def s31l7 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (4, []), (2, []), (30, []), (4, []), (4, []), (16, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s31l8 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (6, []), (2, []), (30, []), (22, []), (4, []), (16, []), (12, [])], (pi [pc 17])⟩
private noncomputable def s31l9 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (6, []), (2, []), (30, []), (4, []), (4, []), (16, []), (12, [])], (pi [pc 5])⟩
private noncomputable def s31l10 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (6, []), (4, []), (30, []), (22, []), (4, []), (16, []), (12, [])], (pi [pc 5])⟩
private noncomputable def s31l11 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (6, []), (4, []), (30, []), (4, []), (4, []), (16, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s31l12 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (6, []), (4, []), (2, []), (22, []), (4, []), (16, []), (12, [])], (pi [pc 11])⟩
private noncomputable def s31l13 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (6, []), (4, []), (2, []), (4, []), (4, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s31l14 : SecondLargestSubsetCert := ⟨[(6, []), (6, []), (4, []), (2, []), (30, []), (4, []), (4, []), (16, []), (12, [])], (pi [pr 8 [] (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pc 3, pr 6 [] (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pc 7])⟩
private noncomputable def s31l15 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (4, []), (2, []), (30, []), (22, []), (4, []), (16, []), (12, [])], (pi [pc 3, pc 13, pr 30 [] (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)])⟩
private noncomputable def s31l16 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (4, []), (2, []), (30, []), (4, []), (4, []), (16, []), (12, [])], (pi [pc 11])⟩
private noncomputable def s31l17 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (6, []), (2, []), (30, []), (22, []), (4, []), (16, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s31l18 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (6, []), (2, []), (30, []), (4, []), (4, []), (16, []), (12, [])], (pi [pr 2 [] ov])⟩
private noncomputable def s31l19 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (6, []), (4, []), (30, []), (22, []), (4, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s31l20 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (6, []), (4, []), (30, []), (4, []), (4, []), (16, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s31l21 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (6, []), (4, []), (2, []), (22, []), (4, []), (16, []), (12, [])], (pi [pc 7])⟩
private noncomputable def s31l22 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (4, []), (2, []), (30, []), (22, []), (4, []), (16, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s31l23 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (4, []), (2, []), (30, []), (4, []), (4, []), (16, []), (12, [])], (pi [pc 13])⟩
private noncomputable def s31l24 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (6, []), (2, []), (4, []), (22, []), (4, []), (16, []), (12, [])], (ssp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] (pi [pc 5, pc 3, pc 7, pc 29, pc 3, pc 5, pr 4 [] (sp 9 36 [m8, (cy 17 1871), m8, (cy 3 13), m8, (cp 11), m8, (cp 59), m8, (cp 23), m8] st (sp 7 12 [(cp 29), (cy 3 7), (cp 11)] (sp 5 6 [] st ov) ov)), pc 3]) (pi [pr 4 [] ov, pc 3, pc 17, pc 11, pc 3, pc 7, pc 5, pc 3, pc 31]))⟩
private noncomputable def s31l25 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (6, []), (2, []), (30, []), (22, []), (4, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s31l26 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (6, []), (2, []), (30, []), (4, []), (4, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s31l27 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (6, []), (4, []), (4, []), (22, []), (4, []), (16, []), (12, [])], (pi [pc 5])⟩
private noncomputable def s31l28 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (6, []), (4, []), (30, []), (22, []), (4, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s31l29 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (6, []), (4, []), (30, []), (4, []), (4, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s31l30 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (6, []), (4, []), (2, []), (22, []), (4, []), (16, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s31l31 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (2, []), (4, []), (22, []), (4, []), (16, []), (12, [])], (pi [pr 22 [] (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)])⟩
private noncomputable def s31l32 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (2, []), (30, []), (22, []), (4, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s31l33 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (4, []), (4, []), (22, []), (4, []), (16, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s31l34 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (4, []), (30, []), (22, []), (4, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s31l35 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (6, []), (4, []), (22, []), (4, []), (16, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s31l36 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (6, []), (4, []), (2, []), (4, []), (22, []), (16, []), (12, [])], (pi [pc 5, pc 3, pr 2 [] (sp 6 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st (sp 10 36 [m8, (cy 17 1871), m8, (cy 3 13), m8, (cp 11), m8, (cp 59), m8, (cy 3 13), m8] st ov))])⟩
private noncomputable def s31l37 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (6, []), (4, []), (2, []), (30, []), (22, []), (16, []), (12, [])], (pi [pc 7])⟩
private noncomputable def s31l38 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (4, []), (2, []), (30, []), (22, []), (4, []), (16, []), (12, [])], (ssp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] (pi [pc 5, pc 7]) (pi [pc 11, pc 3]))⟩
private noncomputable def s31l39 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (4, []), (2, []), (30, []), (4, []), (4, []), (16, []), (12, [])], (pi [pr 8 [] (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)])⟩
private noncomputable def s31l40 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (4, []), (2, []), (30, []), (22, []), (4, []), (16, []), (12, [])], (pi [pc 11])⟩
private noncomputable def s31l41 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (4, []), (2, []), (30, []), (4, []), (4, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s31l42 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (6, []), (2, []), (30, []), (22, []), (4, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s31l43 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (6, []), (2, []), (30, []), (4, []), (4, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s31l44 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (6, []), (4, []), (4, []), (22, []), (4, []), (16, []), (12, [])], (pi [pr 4 [] (sp 9 28 [m8, (cy 17 1871), m8, (cy 3 13), m8, (cp 11), m8] (sp 7 12 [(cp 29), (cy 3 7), (cp 11)] (sp 5 6 [] st ov) ov) ov)])⟩
private noncomputable def s31l45 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (6, []), (4, []), (30, []), (22, []), (4, []), (16, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s31l46 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (6, []), (4, []), (30, []), (4, []), (4, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s31l47 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (6, []), (4, []), (2, []), (22, []), (4, []), (16, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s31l48 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (4, []), (2, []), (30, []), (22, []), (4, []), (16, []), (12, [])], (pi [pr 30 [] (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 9 36 [m8, (cy 17 1871), m8, (cy 3 13), m8, (cp 11), m8, (cp 59), m8, (cp 23), m8] st (sp 7 12 [(cp 29), (cy 3 7), (cp 11)] st ov)) ov)])⟩
private noncomputable def s31l49 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (4, []), (2, []), (30, []), (4, []), (4, []), (16, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s31l50 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (6, []), (2, []), (4, []), (22, []), (4, []), (16, []), (12, [])], (pi [pc 7, pc 11, pc 3])⟩
private noncomputable def s31l51 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (6, []), (2, []), (30, []), (22, []), (4, []), (16, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s31l52 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (6, []), (2, []), (30, []), (4, []), (4, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s31l53 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (6, []), (4, []), (4, []), (22, []), (4, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s31l54 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (6, []), (4, []), (30, []), (22, []), (4, []), (16, []), (12, [])], (pi [pc 11])⟩
private noncomputable def s31l55 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (30, []), (4, []), (22, []), (4, []), (16, []), (12, [])], (pi [pc 5])⟩
private noncomputable def s31l56 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (2, []), (4, []), (22, []), (4, []), (16, []), (12, [])], (pi [pr 2 [] ov])⟩
private noncomputable def s31l57 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (2, []), (30, []), (22, []), (4, []), (16, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s31l58 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (4, []), (4, []), (22, []), (4, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s31l59 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (6, []), (4, []), (22, []), (4, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s31l60 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (6, []), (4, []), (30, []), (4, []), (22, []), (16, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s31l61 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (6, []), (4, []), (2, []), (4, []), (22, []), (16, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s31l62 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (6, []), (4, []), (2, []), (30, []), (22, []), (16, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s31l63 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (4, []), (2, []), (4, []), (22, []), (4, []), (16, []), (12, [])], (ssp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] (pi [pc 7, pc 3, pc 17, pr 8 [] (sp 9 28 [m8, (cy 17 1871), m8, (cy 3 13), m8, (cp 11), m8] st ov), pc 3, pr 6 [] (sp 9 28 [m8, (cy 17 1871), m8, (cy 3 13), m8, (cp 11), m8] st (sp 7 12 [(cp 29), (cy 3 7), (cp 11)] (sp 5 6 [] (sp 3 12 [m8, m3, m8] st ov) ov) ov)), pc 29]) (pi [pc 19, pc 3, pr 6 [] (sp 9 28 [m8, (cy 17 1871), m8, (cy 3 13), m8, (cp 11), m8] st ov), pc 5, pc 3, pr 4 [] (sp 9 28 [m8, (cy 17 1871), m8, (cy 3 13), m8, (cp 11), m8] st (sp 7 12 [(cp 29), (cy 3 7), (cp 11)] st ov)), pr 6 [] (sp 9 28 [m8, (cy 17 1871), m8, (cy 3 13), m8, (cp 11), m8] st (sp 7 12 [(cp 29), (cy 3 7), (cp 11)] st (sp 5 6 [] st ov)))]))⟩
private noncomputable def s31l64 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (4, []), (2, []), (30, []), (22, []), (4, []), (16, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s31l65 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (4, []), (2, []), (30, []), (4, []), (4, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s31l66 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (6, []), (2, []), (4, []), (22, []), (4, []), (16, []), (12, [])], (pi [pc 19, pr 4 [] (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)])⟩
private noncomputable def s31l67 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (6, []), (2, []), (30, []), (22, []), (4, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s31l68 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (6, []), (4, []), (4, []), (22, []), (4, []), (16, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s31l69 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (6, []), (4, []), (30, []), (22, []), (4, []), (16, []), (12, [])], (pi [pr 10 [] ov])⟩
private noncomputable def s31l70 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (30, []), (4, []), (22, []), (4, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s31l71 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (2, []), (4, []), (22, []), (4, []), (16, []), (12, [])], (pi [pr 36 [] ov])⟩
private noncomputable def s31l72 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (4, []), (4, []), (22, []), (4, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s31l73 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (6, []), (4, []), (22, []), (4, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s31l74 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (6, []), (2, []), (30, []), (4, []), (22, []), (16, []), (12, [])], (ssp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (pi [pc 3, pc 13, pc 11, pc 3]) (pi [pc 5, pc 3, pc 59, pc 13, pc 3]))⟩
private noncomputable def s31l75 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (6, []), (4, []), (30, []), (4, []), (22, []), (16, []), (12, [])], (pi [pc 5])⟩
private noncomputable def s31l76 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (6, []), (4, []), (2, []), (4, []), (22, []), (16, []), (12, [])], (pi [pr 8 [] (sp 6 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov)])⟩
private noncomputable def s31l77 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (6, []), (4, []), (2, []), (30, []), (4, []), (16, []), (12, [])], (ssp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] (pi [pc 5, pc 3, pc 17, pc 23, pc 3, pc 5, pr 4 [] (sp 10 28 [m8, (cy 17 1871), m8, (cy 3 13), m8, (cp 11), m8] st ov), pc 3, pr 2 [] (sp 10 28 [m8, (cy 17 1871), m8, (cy 3 13), m8, (cp 11), m8] st ov), pr 8 [] (sp 10 28 [m8, (cy 17 1871), m8, (cy 3 13), m8, (cp 11), m8] st (sp 8 12 [(cy 7 29), (cy 3 7), (cp 11)] st ov)), pc 3]) (pi [pc 3, pc 5, pr 4 [] (sp 10 28 [m8, (cy 17 1871), m8, (cy 3 13), m8, (cp 11), m8] (sp 8 12 [(cy 7 29), (cy 3 7), (cp 11)] st (sp 5 12 [m8, m3, m8] (sp 1 24 [m8, m3, m8, (cy 13 79), m8, (cy 17 239), m8, m3, m8] st ov) ov)) ov), pc 3, pr 4 [] (sp 10 28 [m8, (cy 17 1871), m8, (cy 3 13), m8, (cp 11), m8] st ov), pr 6 [] (sp 10 28 [m8, (cy 17 1871), m8, (cy 3 13), m8, (cp 11), m8] st ov), pc 3, pr 2 [] (sp 10 28 [m8, (cy 17 1871), m8, (cy 3 13), m8, (cp 11), m8] st ov), pr 4 [] (sp 10 28 [m8, (cy 17 1871), m8, (cy 3 13), m8, (cp 11), m8] st ov), pc 3, pc 7, pc 5, pc 3]))⟩
private noncomputable def s31l78 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (6, []), (4, []), (2, []), (30, []), (22, []), (16, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s31l79 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (4, []), (22, []), (4, []), (16, []), (12, [])], (pi [pr 12 [] ov])⟩
private noncomputable def s31l80 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (2, []), (4, []), (22, []), (4, []), (16, []), (12, [])], (pi [pr 6 [] ov])⟩
private noncomputable def s31l81 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (4, []), (4, []), (22, []), (4, []), (16, []), (12, [])], (pi [pr 4 [] ov])⟩
private noncomputable def s31l82 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (4, []), (2, []), (30, []), (4, []), (22, []), (16, []), (12, [])], (ssp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (pi [pc 7, pc 3, pc 5, pr 4 [] (sp 10 36 [m8, (cy 17 1871), m8, (cy 3 13), m8, (cp 11), m8, (cp 59), m8, (cy 3 13), m8] st ov), pc 3, pc 13, pr 8 [] (sp 10 36 [m8, (cy 17 1871), m8, (cy 3 13), m8, (cp 11), m8, (cp 59), m8, (cy 3 13), m8] st ov)]) (pi [pc 3, pr 2 [] (sp 10 36 [m8, (cy 17 1871), m8, (cy 3 13), m8, (cp 11), m8, (cp 59), m8, (cy 3 13), m8] st ov), pc 61, pc 3, pc 7, pc 5, pc 3, pc 11]))⟩
private noncomputable def s31l83 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (6, []), (2, []), (30, []), (4, []), (22, []), (16, []), (12, [])], (pi [pc 5, pc 3])⟩
private noncomputable def s31l84 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (6, []), (4, []), (30, []), (4, []), (22, []), (16, []), (12, [])], (pi [pc 5])⟩
private noncomputable def s31l85 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (6, []), (4, []), (2, []), (4, []), (22, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s31l86 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (6, []), (4, []), (2, []), (30, []), (4, []), (16, []), (12, [])], (pi [pr 36 [] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pc 7])⟩
private noncomputable def s31l87 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (2, []), (30, []), (4, []), (22, []), (16, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s31l88 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (4, []), (30, []), (4, []), (22, []), (16, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s31l89 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (4, []), (2, []), (4, []), (22, []), (16, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s31l90 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (4, []), (2, []), (30, []), (4, []), (16, []), (12, [])], (pi [pc 7])⟩
private noncomputable def s31l91 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (30, []), (4, []), (22, []), (16, []), (12, [])], (pi [pr 4 [] ov])⟩
private noncomputable def s31l92 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (2, []), (4, []), (4, []), (16, []), (12, [])], (pi [pr 2 [] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 10 36 [m8, (cy 17 1871), m8, (cy 3 13), m8, (cp 11), m8, (cp 59), m8, (cp 23), m8] (sp 8 12 [(cy 7 29), (cy 3 7), (cp 11)] st ov) ov) ov), pr 4 [] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pc 3, pc 5, pc 19, pc 3])⟩
private noncomputable def s31l93 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (2, []), (30, []), (4, []), (16, []), (12, [])], (pi [pr 6 [] ov])⟩
private noncomputable def s31l94 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (4, []), (22, []), (4, []), (16, []), (12, [])], (ssp 9 36 [m8, (cy 17 1871), m8, (cy 3 13), m8, (cp 11), m8, (cp 59), m8, (cp 23), m8] (pi [pc 5, pr 6 [] (sp 8 12 [(cp 29), (cy 3 7), (cp 11)] st ov), pc 3, pr 2 [] (sp 8 12 [(cp 29), (cy 3 7), (cp 11)] st ov), pr 4 [] (sp 8 12 [(cp 29), (cy 3 7), (cp 11)] st ov), pc 3, pc 7, pr 8 [] (sp 8 12 [(cp 29), (cy 3 7), (cp 11)] st ov), pc 3, pc 17, pc 5, pc 3, pc 31]) (pi [pc 67, pc 3, pc 7, pc 11, pc 3, pc 53, pc 61, pc 3, pr 2 [] (sp 8 12 [(cp 29), (cy 3 7), (cp 11)] st ov), pc 5, pc 3, pr 6 [] (sp 8 12 [(cp 29), (cy 3 7), (cp 11)] st ov), pc 29]))⟩
private noncomputable def s31l95 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (4, []), (4, []), (4, []), (16, []), (12, [])], (pi [pr 12 [] ov])⟩
private noncomputable def s31l96 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (4, []), (30, []), (4, []), (16, []), (12, [])], (pi [pc 3])⟩

noncomputable def shard31Certs : BTree SecondLargestSubsetCert :=
  (bn 685604 s31l48 (bn 437796 s31l24 (bn 255524 s31l12 (bn 226852 s31l6 (bn 81444 s31l3 (bn 48676 s31l1 (bn 32292 s31l0 be be) (bn 56868 s31l2 be be)) (bn 195108 s31l5 (bn 130084 s31l4 be be) be)) (bn 244260 s31l9 (bn 243236 s31l8 (bn 227876 s31l7 be be) be) (bn 252452 s31l11 (bn 251428 s31l10 be be) be))) (bn 375332 s31l18 (bn 357924 s31l15 (bn 326180 s31l14 (bn 256548 s31l13 be be) be) (bn 374308 s31l17 (bn 358948 s31l16 be be) be)) (bn 386596 s31l21 (bn 383524 s31l20 (bn 382500 s31l19 be be) be) (bn 424484 s31l23 (bn 423460 s31l22 be be) be)))) (bn 519204 s31l36 (bn 452132 s31l30 (bn 445988 s31l27 (bn 440868 s31l26 (bn 439844 s31l25 be be) be) (bn 449060 s31l29 (bn 448036 s31l28 be be) be)) (bn 478756 s31l33 (bn 472612 s31l32 (bn 470564 s31l31 be be) be) (bn 495140 s31l35 (bn 480804 s31l34 be be) be))) (bn 636452 s31l42 (bn 588324 s31l39 (bn 587300 s31l38 (bn 521252 s31l37 be be) be) (bn 621092 s31l41 (bn 620068 s31l40 be be) be)) (bn 644644 s31l45 (bn 642596 s31l44 (bn 637476 s31l43 be be) be) (bn 648740 s31l47 (bn 645668 s31l46 be be) be))))) (bn 888356 s31l73 (bn 781348 s31l61 (bn 728612 s31l55 (bn 703012 s31l52 (bn 699940 s31l50 (bn 686628 s31l49 be be) (bn 701988 s31l51 be be)) (bn 710180 s31l54 (bn 708132 s31l53 be be) be)) (bn 740900 s31l58 (bn 734756 s31l57 (bn 732708 s31l56 be be) be) (bn 777252 s31l60 (bn 757284 s31l59 be be) be))) (bn 833060 s31l67 (bn 816676 s31l64 (bn 814628 s31l63 (bn 783396 s31l62 be be) be) (bn 831012 s31l66 (bn 817700 s31l65 be be) be)) (bn 859684 s31l70 (bn 841252 s31l69 (bn 839204 s31l68 be be) be) (bn 871972 s31l72 (bn 863780 s31l71 be be) be)))) (bn 977956 s31l85 (bn 925220 s31l79 (bn 912420 s31l76 (bn 908324 s31l75 (bn 900132 s31l74 be be) be) (bn 914468 s31l78 (bn 913956 s31l77 be be) be)) (bn 949284 s31l82 (bn 937508 s31l81 (bn 929316 s31l80 be be) be) (bn 973860 s31l84 (bn 965668 s31l83 be be) be))) (bn 1023012 s31l91 (bn 1006628 s31l88 (bn 998436 s31l87 (bn 979492 s31l86 be be) be) (bn 1012260 s31l90 (bn 1010724 s31l89 be be) be)) (bn 1033764 s31l94 (bn 1028644 s31l93 (bn 1026596 s31l92 be be) be) (bn 1036836 s31l96 (bn 1034788 s31l95 be be) be))))))

theorem shard31_ok :
    checkSecondLargestShard 103 204 103 13 shard31State shard31Certs = true :=
  rfl

end UALBF.QPN.SecondLargest.SecondLargest71Cert
