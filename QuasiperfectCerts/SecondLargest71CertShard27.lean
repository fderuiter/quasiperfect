import Quasiperfect.Kernel.SecondLargestCore
/-! Auto-generated pure-kernel second-largest prime factor shard `27` (`B = 71`, 131 leaves).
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

def shard27State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67],
    chosen := [13, 11, 3],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 3,
    eNum := 429,
    eDen := 240,
    uNum := 429,
    uDen := 240,
    lNum := 210689990794093642683826856971,
    lDen := 117868602126991263642495352809,
    mask := 25,
    bit := 128 }

private noncomputable def s27l0 : SecondLargestSubsetCert := ⟨[(4, []), (2, []), (30, []), (22, []), (6, []), (16, []), (12, [])], (pi [pr 30 [] ov, pc 3, pr 2 [] (sp 2 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pr 28 [] (sp 2 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov)])⟩
private noncomputable def s27l1 : SecondLargestSubsetCert := ⟨[(4, []), (2, []), (30, []), (4, []), (6, []), (16, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s27l2 : SecondLargestSubsetCert := ⟨[(6, []), (2, []), (30, []), (22, []), (6, []), (16, []), (12, [])], (pi [pc 5])⟩
private noncomputable def s27l3 : SecondLargestSubsetCert := ⟨[(6, []), (2, []), (30, []), (4, []), (6, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s27l4 : SecondLargestSubsetCert := ⟨[(6, []), (4, []), (30, []), (22, []), (6, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s27l5 : SecondLargestSubsetCert := ⟨[(6, []), (4, []), (30, []), (4, []), (6, []), (16, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s27l6 : SecondLargestSubsetCert := ⟨[(6, []), (4, []), (2, []), (22, []), (6, []), (16, []), (12, [])], (pi [pc 7])⟩
private noncomputable def s27l7 : SecondLargestSubsetCert := ⟨[(30, []), (2, []), (4, []), (22, []), (6, []), (16, []), (12, [])], (pi [pc 5, pc 19, pc 3, pc 13, pc 7, pc 3, pc 11, pr 4 [] (sp 2 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 3, pc 23, pc 5, pc 3, pr 2 [] (sp 2 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 17, pc 3])⟩
private noncomputable def s27l8 : SecondLargestSubsetCert := ⟨[(30, []), (2, []), (30, []), (22, []), (6, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s27l9 : SecondLargestSubsetCert := ⟨[(30, []), (2, []), (30, []), (4, []), (6, []), (16, []), (12, [])], (pi [pc 7])⟩
private noncomputable def s27l10 : SecondLargestSubsetCert := ⟨[(30, []), (4, []), (4, []), (22, []), (6, []), (16, []), (12, [])], (pi [pc 5])⟩
private noncomputable def s27l11 : SecondLargestSubsetCert := ⟨[(30, []), (4, []), (30, []), (22, []), (6, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s27l12 : SecondLargestSubsetCert := ⟨[(30, []), (4, []), (30, []), (4, []), (6, []), (16, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s27l13 : SecondLargestSubsetCert := ⟨[(30, []), (4, []), (2, []), (4, []), (6, []), (16, []), (12, [])], (ssp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] (pi [pr 8 [] ov, pc 3]) (pi [pc 17]))⟩
private noncomputable def s27l14 : SecondLargestSubsetCert := ⟨[(30, []), (6, []), (4, []), (22, []), (6, []), (16, []), (12, [])], (pi [pr 16 [] ov])⟩
private noncomputable def s27l15 : SecondLargestSubsetCert := ⟨[(30, []), (6, []), (30, []), (22, []), (6, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s27l16 : SecondLargestSubsetCert := ⟨[(30, []), (6, []), (2, []), (4, []), (6, []), (16, []), (12, [])], (pi [pr 4 [] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)])⟩
private noncomputable def s27l17 : SecondLargestSubsetCert := ⟨[(30, []), (6, []), (4, []), (4, []), (6, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s27l18 : SecondLargestSubsetCert := ⟨[(12, []), (2, []), (4, []), (22, []), (6, []), (16, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s27l19 : SecondLargestSubsetCert := ⟨[(12, []), (2, []), (30, []), (22, []), (6, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s27l20 : SecondLargestSubsetCert := ⟨[(12, []), (4, []), (4, []), (22, []), (6, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s27l21 : SecondLargestSubsetCert := ⟨[(12, []), (4, []), (30, []), (22, []), (6, []), (16, []), (12, [])], (pi [pr 6 [] ov])⟩
private noncomputable def s27l22 : SecondLargestSubsetCert := ⟨[(12, []), (4, []), (2, []), (4, []), (6, []), (16, []), (12, [])], (pi [pr 16 [] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pc 17])⟩
private noncomputable def s27l23 : SecondLargestSubsetCert := ⟨[(12, []), (6, []), (4, []), (22, []), (6, []), (16, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s27l24 : SecondLargestSubsetCert := ⟨[(12, []), (6, []), (30, []), (4, []), (6, []), (16, []), (12, [])], (pi [pc 13])⟩
private noncomputable def s27l25 : SecondLargestSubsetCert := ⟨[(12, []), (6, []), (2, []), (4, []), (6, []), (16, []), (12, [])], (pi [pc 7])⟩
private noncomputable def s27l26 : SecondLargestSubsetCert := ⟨[(12, []), (6, []), (4, []), (4, []), (6, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s27l27 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (4, []), (22, []), (6, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s27l28 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (30, []), (4, []), (6, []), (16, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s27l29 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (2, []), (4, []), (6, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s27l30 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (4, []), (4, []), (6, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s27l31 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (4, []), (2, []), (30, []), (6, []), (16, []), (12, [])], (ssp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (pi [pc 3, pc 11]) (pi [pc 7]))⟩
private noncomputable def s27l32 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (6, []), (2, []), (30, []), (6, []), (16, []), (12, [])], (pi [pc 5])⟩
private noncomputable def s27l33 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (6, []), (4, []), (30, []), (6, []), (16, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s27l34 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (6, []), (4, []), (2, []), (6, []), (16, []), (12, [])], (pi [pc 5])⟩
private noncomputable def s27l35 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (4, []), (22, []), (6, []), (16, []), (12, [])], (pi [pc 17, pc 3])⟩
private noncomputable def s27l36 : SecondLargestSubsetCert := ⟨[(6, []), (2, []), (4, []), (22, []), (6, []), (16, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s27l37 : SecondLargestSubsetCert := ⟨[(6, []), (2, []), (30, []), (22, []), (6, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s27l38 : SecondLargestSubsetCert := ⟨[(6, []), (4, []), (4, []), (22, []), (6, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s27l39 : SecondLargestSubsetCert := ⟨[(6, []), (4, []), (30, []), (4, []), (6, []), (16, []), (12, [])], (pi [pc 3, pc 7, pr 6 [] (sp 7 28 [m8, (cy 17 1871), m8, (cp 13), m8, (cp 11), m8] st (sp 4 12 [(cy 7 29), (cy 3 7), (cp 11)] st ov))])⟩
private noncomputable def s27l40 : SecondLargestSubsetCert := ⟨[(6, []), (4, []), (2, []), (4, []), (6, []), (16, []), (12, [])], (pi [pc 11])⟩
private noncomputable def s27l41 : SecondLargestSubsetCert := ⟨[(6, []), (6, []), (4, []), (22, []), (6, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s27l42 : SecondLargestSubsetCert := ⟨[(6, []), (6, []), (30, []), (4, []), (6, []), (16, []), (12, [])], (pi [pr 8 [] ov])⟩
private noncomputable def s27l43 : SecondLargestSubsetCert := ⟨[(6, []), (6, []), (2, []), (4, []), (6, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s27l44 : SecondLargestSubsetCert := ⟨[(6, []), (6, []), (4, []), (4, []), (6, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s27l45 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (4, []), (22, []), (6, []), (16, []), (12, [])], (pi [pr 10 [] ov])⟩
private noncomputable def s27l46 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (30, []), (4, []), (6, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s27l47 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (2, []), (4, []), (6, []), (16, []), (12, [])], (pi [pr 16 [] ov])⟩
private noncomputable def s27l48 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (4, []), (4, []), (6, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s27l49 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (4, []), (2, []), (30, []), (6, []), (16, []), (12, [])], (pi [pc 5, pr 6 [] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 3, pr 2 [] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pr 4 [] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 3])⟩
private noncomputable def s27l50 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (6, []), (2, []), (30, []), (6, []), (16, []), (12, [])], (pi [pr 6 [] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov)])⟩
private noncomputable def s27l51 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (6, []), (4, []), (30, []), (6, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s27l52 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (6, []), (4, []), (2, []), (6, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s27l53 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (4, []), (4, []), (6, []), (16, []), (12, [])], (pi [pr 28 [] ov])⟩
private noncomputable def s27l54 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (4, []), (6, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s27l55 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (2, []), (4, []), (6, []), (16, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s27l56 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (4, []), (2, []), (30, []), (6, []), (16, []), (12, [])], (pi [pc 17])⟩
private noncomputable def s27l57 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (6, []), (2, []), (30, []), (6, []), (16, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s27l58 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (6, []), (4, []), (4, []), (6, []), (16, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s27l59 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (6, []), (4, []), (30, []), (6, []), (16, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s27l60 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (6, []), (4, []), (2, []), (6, []), (16, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s27l61 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (2, []), (4, []), (6, []), (16, []), (12, [])], (pi [pr 16 [] ov, pc 3])⟩
private noncomputable def s27l62 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (2, []), (30, []), (6, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s27l63 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (4, []), (22, []), (6, []), (16, []), (12, [])], (pi [pc 5])⟩
private noncomputable def s27l64 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (4, []), (4, []), (6, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s27l65 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (4, []), (30, []), (6, []), (16, []), (12, [])], (pi [pc 5])⟩
private noncomputable def s27l66 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (6, []), (22, []), (6, []), (16, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s27l67 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (6, []), (4, []), (6, []), (16, []), (12, [])], (pi [pc 11])⟩
private noncomputable def s27l68 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (4, []), (22, []), (6, []), (16, []), (12, [])], (pi [pc 7])⟩
private noncomputable def s27l69 : SecondLargestSubsetCert := ⟨[(4, []), (2, []), (4, []), (22, []), (6, []), (16, []), (12, [])], (pi [pr 36 [] ov])⟩
private noncomputable def s27l70 : SecondLargestSubsetCert := ⟨[(4, []), (2, []), (30, []), (4, []), (6, []), (16, []), (12, [])], (pi [pc 3, pc 13, pc 5, pc 3, pr 2 [] (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pr 8 [] (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pc 3, pc 5, pr 4 [] (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pc 3, pc 11, pc 31, pc 3, pc 7])⟩
private noncomputable def s27l71 : SecondLargestSubsetCert := ⟨[(4, []), (4, []), (4, []), (22, []), (6, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s27l72 : SecondLargestSubsetCert := ⟨[(4, []), (4, []), (30, []), (4, []), (6, []), (16, []), (12, [])], (pi [pr 4 [] ov])⟩
private noncomputable def s27l73 : SecondLargestSubsetCert := ⟨[(4, []), (4, []), (2, []), (4, []), (6, []), (16, []), (12, [])], (pi [pc 7])⟩
private noncomputable def s27l74 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (4, []), (22, []), (6, []), (16, []), (12, [])], (pi [pr 4 [] ov])⟩
private noncomputable def s27l75 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (4, []), (6, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s27l76 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (2, []), (4, []), (6, []), (16, []), (12, [])], (pi [pr 6 [] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)])⟩
private noncomputable def s27l77 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (4, []), (4, []), (6, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s27l78 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (4, []), (2, []), (30, []), (6, []), (16, []), (12, [])], (ssp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (pi [pc 3, pc 5, pc 41, pc 3, pc 7, pr 4 [] (sp 8 28 [m8, (cy 17 1871), m8, (cp 13), m8, (cp 11), m8] st ov), pc 3, pc 17, pc 13, pc 3, pc 43]) (pi [pc 3, pr 2 [] (sp 8 28 [m8, (cy 17 1871), m8, (cp 13), m8, (cp 11), m8] st ov), pc 5, pc 3, pc 29, pr 8 [] (sp 8 28 [m8, (cy 17 1871), m8, (cp 13), m8, (cp 11), m8] st ov), pc 3, pc 5, pc 11, pc 3, pr 4 [] (sp 8 28 [m8, (cy 17 1871), m8, (cp 13), m8, (cp 11), m8] st ov), pr 6 [] (sp 8 28 [m8, (cy 17 1871), m8, (cp 13), m8, (cp 11), m8] st ov)]))⟩
private noncomputable def s27l79 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (4, []), (4, []), (6, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s27l80 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (30, []), (4, []), (6, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s27l81 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (2, []), (4, []), (6, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s27l82 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (4, []), (2, []), (30, []), (6, []), (16, []), (12, [])], (pi [pr 4 [] ov, pc 3])⟩
private noncomputable def s27l83 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (6, []), (2, []), (30, []), (6, []), (16, []), (12, [])], (pi [pc 5])⟩
private noncomputable def s27l84 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (6, []), (4, []), (4, []), (6, []), (16, []), (12, [])], (pi [pc 3, pr 2 [] (sp 8 28 [m8, (cy 17 1871), m8, (cp 13), m8, (cp 11), m8] st ov)])⟩
private noncomputable def s27l85 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (6, []), (4, []), (30, []), (6, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s27l86 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (6, []), (4, []), (2, []), (6, []), (16, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s27l87 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (22, []), (4, []), (6, []), (16, []), (12, [])], (pi [pc 11])⟩
private noncomputable def s27l88 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (4, []), (4, []), (6, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s27l89 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (4, []), (6, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s27l90 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (4, []), (2, []), (30, []), (6, []), (16, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s27l91 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (6, []), (2, []), (4, []), (6, []), (16, []), (12, [])], (pi [pc 19, pc 3, pr 6 [] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pr 4 [] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 3, pr 4 [] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov)])⟩
private noncomputable def s27l92 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (6, []), (2, []), (30, []), (6, []), (16, []), (12, [])], (pi [pr 6 [] ov])⟩
private noncomputable def s27l93 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (6, []), (4, []), (22, []), (6, []), (16, []), (12, [])], (ssp 7 36 [m8, (cy 17 1871), m8, (cp 13), m8, (cp 11), m8, (cp 59), m8, (cp 13), m8] (pi [pr 6 [] (sp 6 40 [m3, m8, m8, m3, (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), m3, m8, m8, m3] (sp 4 12 [m8, m3, m8] st ov) ov), pc 3, pc 37]) (pi [pr 2 [] ov, pc 13, pc 3]))⟩
private noncomputable def s27l94 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (6, []), (4, []), (4, []), (6, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s27l95 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (6, []), (4, []), (30, []), (6, []), (16, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s27l96 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (30, []), (4, []), (6, []), (16, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s27l97 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (2, []), (22, []), (6, []), (16, []), (12, [])], (pi [pc 5, pr 4 [] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 3, pc 17, pr 6 [] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st (sp 8 36 [m8, (cy 17 1871), m8, (cp 13), m8, (cp 11), m8, (cp 59), m8, (cp 13), m8] st ov))])⟩
private noncomputable def s27l98 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (2, []), (4, []), (6, []), (16, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s27l99 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (2, []), (30, []), (6, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s27l100 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (4, []), (22, []), (6, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s27l101 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (4, []), (4, []), (6, []), (16, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s27l102 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (6, []), (22, []), (6, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s27l103 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (6, []), (4, []), (6, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s27l104 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (22, []), (4, []), (6, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s27l105 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (4, []), (4, []), (6, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s27l106 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (4, []), (6, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s27l107 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (4, []), (2, []), (30, []), (6, []), (16, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s27l108 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (6, []), (2, []), (4, []), (6, []), (16, []), (12, [])], (pi [pc 13, pc 3, pr 4 [] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov)])⟩
private noncomputable def s27l109 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (6, []), (2, []), (30, []), (6, []), (16, []), (12, [])], (pi [pr 4 [] ov])⟩
private noncomputable def s27l110 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (6, []), (4, []), (22, []), (6, []), (16, []), (12, [])], (pi [pc 19])⟩
private noncomputable def s27l111 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (6, []), (4, []), (4, []), (6, []), (16, []), (12, [])], (pi [pc 11])⟩
private noncomputable def s27l112 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (6, []), (4, []), (30, []), (6, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s27l113 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (30, []), (4, []), (6, []), (16, []), (12, [])], (pi [pc 5])⟩
private noncomputable def s27l114 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (2, []), (22, []), (6, []), (16, []), (12, [])], (pi [pc 5, pc 11])⟩
private noncomputable def s27l115 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (2, []), (4, []), (6, []), (16, []), (12, [])], (pi [pc 5])⟩
private noncomputable def s27l116 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (2, []), (30, []), (6, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s27l117 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (4, []), (22, []), (6, []), (16, []), (12, [])], (pi [pc 17])⟩
private noncomputable def s27l118 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (4, []), (4, []), (6, []), (16, []), (12, [])], (pi [pc 5])⟩
private noncomputable def s27l119 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (6, []), (22, []), (6, []), (16, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s27l120 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (6, []), (4, []), (6, []), (16, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s27l121 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (22, []), (6, []), (16, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s27l122 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (4, []), (6, []), (16, []), (12, [])], (pi [pc 7])⟩
private noncomputable def s27l123 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (2, []), (22, []), (6, []), (16, []), (12, [])], (pi [pr 16 [] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (sp 8 36 [m8, (cy 17 1871), m8, (cp 13), m8, (cp 11), m8, (cp 59), m8, (cp 13), m8] st ov) ov)])⟩
private noncomputable def s27l124 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (2, []), (4, []), (6, []), (16, []), (12, [])], (pi [pc 7])⟩
private noncomputable def s27l125 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (4, []), (22, []), (6, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s27l126 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (4, []), (4, []), (6, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s27l127 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (6, []), (22, []), (6, []), (16, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s27l128 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (6, []), (4, []), (6, []), (16, []), (12, [])], (pi [pr 4 [] ov])⟩
private noncomputable def s27l129 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (4, []), (6, []), (16, []), (12, [])], (pi [pr 4 [] (sp 8 36 [m8, (cy 17 1871), m8, (cp 13), m8, (cp 11), m8, (cp 59), m8, (cp 23), m8] (sp 5 12 [(cy 7 29), (cy 3 7), (cp 11)] st ov) ov), pc 13, pc 3, pc 5, pc 19, pc 3, pc 11, pr 8 [] (sp 8 36 [m8, (cy 17 1871), m8, (cp 13), m8, (cp 11), m8, (cp 59), m8, (cp 23), m8] st ov), pc 3, pc 7, pc 59, pc 3, pc 67, pc 5])⟩
private noncomputable def s27l130 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (22, []), (6, []), (16, []), (12, [])], (pi [pc 3])⟩

noncomputable def shard27Certs : BTree SecondLargestSubsetCert :=
  (bn 479332 s27l65 (bn 241764 s27l32 (bn 107108 s27l16 (bn 78948 s27l8 (bn 54372 s27l4 (bn 46180 s27l2 (bn 30820 s27l1 (bn 29796 s27l0 be be) be) (bn 47204 s27l3 be be)) (bn 58468 s27l6 (bn 55396 s27l5 be be) (bn 76900 s27l7 be be))) (bn 88164 s27l12 (bn 85092 s27l10 (bn 79972 s27l9 be be) (bn 87140 s27l11 be be)) (bn 101476 s27l14 (bn 90724 s27l13 be be) (bn 103524 s27l15 be be)))) (bn 168548 s27l24 (bn 150628 s27l20 (bn 142436 s27l18 (bn 115300 s27l17 be be) (bn 144484 s27l19 be be)) (bn 156260 s27l22 (bn 152676 s27l21 be be) (bn 167012 s27l23 be be))) (bn 201316 s27l28 (bn 180836 s27l26 (bn 172644 s27l25 be be) (bn 199780 s27l27 be be)) (bn 213604 s27l30 (bn 205412 s27l29 be be) (bn 225380 s27l31 be be))))) (bn 356452 s27l49 (bn 298084 s27l41 (bn 275556 s27l37 (bn 269412 s27l35 (bn 254052 s27l34 (bn 249956 s27l33 be be) be) (bn 273508 s27l36 be be)) (bn 283236 s27l39 (bn 281700 s27l38 be be) (bn 287332 s27l40 be be))) (bn 330852 s27l45 (bn 303716 s27l43 (bn 299620 s27l42 be be) (bn 311908 s27l44 be be)) (bn 336484 s27l47 (bn 332388 s27l46 be be) (bn 344676 s27l48 be be)))) (bn 438372 s27l57 (bn 395876 s27l53 (bn 381028 s27l51 (bn 372836 s27l50 be be) (bn 385124 s27l52 be be)) (bn 402020 s27l55 (bn 397924 s27l54 be be) (bn 421988 s27l56 be be))) (bn 469092 s27l61 (bn 446564 s27l59 (bn 444516 s27l58 be be) (bn 450660 s27l60 be be)) (bn 476260 s27l63 (bn 471140 s27l62 be be) (bn 477284 s27l64 be be)))))) (bn 731236 s27l98 (bn 618596 s27l82 (bn 560228 s27l74 (bn 537188 s27l70 (bn 531556 s27l68 (bn 493668 s27l67 (bn 492644 s27l66 be be) be) (bn 535652 s27l69 be be)) (bn 545380 s27l72 (bn 543844 s27l71 be be) (bn 549476 s27l73 be be))) (bn 585828 s27l78 (bn 565860 s27l76 (bn 561764 s27l75 be be) (bn 574052 s27l77 be be)) (bn 594532 s27l80 (bn 592484 s27l79 be be) (bn 598628 s27l81 be be)))) (bn 684132 s27l90 (bn 647268 s27l86 (bn 641124 s27l84 (bn 634980 s27l83 be be) (bn 643172 s27l85 be be)) (bn 658020 s27l88 (bn 656996 s27l87 be be) (bn 660068 s27l89 be be))) (bn 706660 s27l94 (bn 700516 s27l92 (bn 698468 s27l91 be be) (bn 705636 s27l93 be be)) (bn 727140 s27l96 (bn 708708 s27l95 be be) (bn 730212 s27l97 be be))))) (bn 862308 s27l115 (bn 815204 s27l107 (bn 755812 s27l103 (bn 739428 s27l101 (bn 738404 s27l100 (bn 733284 s27l99 be be) be) (bn 754788 s27l102 be be)) (bn 789092 s27l105 (bn 788068 s27l104 be be) (bn 791140 s27l106 be be))) (bn 837732 s27l111 (bn 831588 s27l109 (bn 829540 s27l108 be be) (bn 836708 s27l110 be be)) (bn 858212 s27l113 (bn 839780 s27l112 be be) (bn 861284 s27l114 be be)))) (bn 926820 s27l123 (bn 885860 s27l119 (bn 869476 s27l117 (bn 864356 s27l116 be be) (bn 870500 s27l118 be be)) (bn 922724 s27l121 (bn 886884 s27l120 be be) (bn 923748 s27l122 be be))) (bn 951396 s27l127 (bn 935012 s27l125 (bn 927844 s27l124 be be) (bn 936036 s27l126 be be)) (bn 983652 s27l129 (bn 952420 s27l128 be be) (bn 984164 s27l130 be be)))))))

theorem shard27_ok :
    checkSecondLargestShard 103 204 103 13 shard27State shard27Certs = true :=
  rfl

end UALBF.QPN.SecondLargest.SecondLargest71Cert
