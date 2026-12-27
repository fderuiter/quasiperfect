import Quasiperfect.Kernel.SecondLargestCore
/-! Auto-generated pure-kernel second-largest prime factor shard `28` (`B = 71`, 62 leaves).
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

def shard28State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67],
    chosen := [19, 17, 11, 3],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 4,
    eNum := 10659,
    eDen := 5760,
    uNum := 10659,
    uDen := 5760,
    lNum := 3766160096181704012273409356784189765683749739,
    lDen := 2035604851048472408733936804392284684269985809,
    mask := 105,
    bit := 128 }

private noncomputable def s28l0 : SecondLargestSubsetCert := ⟨[(4, []), (2, []), (30, []), (16, []), (2, []), (16, []), (12, [])], (ssp 4 10 [m8, m8, (cp 19)] (pi [pr 4 [] ov, pc 3]) (pi [pc 3, pc 5]))⟩
private noncomputable def s28l1 : SecondLargestSubsetCert := ⟨[(6, []), (2, []), (30, []), (16, []), (2, []), (16, []), (12, [])], (pi [pr 16 [] ov, pc 5, pc 3, pr 2 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pr 8 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 5])⟩
private noncomputable def s28l2 : SecondLargestSubsetCert := ⟨[(6, []), (4, []), (4, []), (16, []), (2, []), (16, []), (12, [])], (ssp 4 10 [m8, m8, (cp 19)] (ssp 6 28 [m8, (cy 17 1871), m8, (cy 3 13), m8, (cp 11), m8] (pi [pc 5, pr 6 [] (sp 3 6 [] st ov), pc 3, pr 2 [] (sp 3 6 [] st ov), pc 17, pc 3, pr 2 [] (sp 3 6 [] st (sp 2 12 [m8, m3, m8] st ov))]) (pi [pc 3, pc 7, pr 6 [] (sp 3 6 [] st ov), pc 3, pc 83, pc 5, pc 3])) sov)⟩
private noncomputable def s28l3 : SecondLargestSubsetCert := ⟨[(6, []), (4, []), (30, []), (16, []), (2, []), (16, []), (12, [])], (pi [pc 5, pc 11, pc 3, pr 12 [] (sp 5 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s28l4 : SecondLargestSubsetCert := ⟨[(6, []), (4, []), (2, []), (16, []), (2, []), (16, []), (12, [])], (pi [pc 3, pc 5])⟩
private noncomputable def s28l5 : SecondLargestSubsetCert := ⟨[(30, []), (2, []), (4, []), (16, []), (2, []), (16, []), (12, [])], (ssp 4 10 [m8, m8, (cp 19)] (pi [pc 17, pr 6 [] (sp 2 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 3, pc 11, pr 4 [] (sp 2 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov)]) (pi [pr 4 [] ov, pc 3, pr 2 [] (sp 2 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 5, pc 3, pc 11]))⟩
private noncomputable def s28l6 : SecondLargestSubsetCert := ⟨[(30, []), (2, []), (30, []), (16, []), (2, []), (16, []), (12, [])], (pi [pr 6 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pr 6 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3])⟩
private noncomputable def s28l7 : SecondLargestSubsetCert := ⟨[(30, []), (4, []), (22, []), (16, []), (2, []), (16, []), (12, [])], (ssp 4 10 [m8, m8, (cp 19)] (pi [pc 7, pc 3, pr 2 [] (sp 7 28 [m8, (cy 17 1871), m8, (cy 3 13), m8, (cp 11), m8] st ov), pc 5, pc 3, pr 2 [] (sp 7 28 [m8, (cy 17 1871), m8, (cy 3 13), m8, (cp 11), m8] st ov), pc 31]) (ssp 6 28 [m8, (cy 17 1871), m8, (cy 3 13), m8, (cp 11), m8] (ssp 1 12 [m8, m3, m8] (pi []) (pi [])) (ssp 1 12 [m8, m3, m8] (pi []) (pi []))))⟩
private noncomputable def s28l8 : SecondLargestSubsetCert := ⟨[(30, []), (4, []), (4, []), (16, []), (2, []), (16, []), (12, [])], (ssp 4 10 [m8, m8, (cp 19)] (pi [pr 30 [] ov]) (pi [pr 10 [] (sp 7 28 [m8, (cy 17 1871), m8, (cy 3 13), m8, (cp 11), m8] st ov)]))⟩
private noncomputable def s28l9 : SecondLargestSubsetCert := ⟨[(30, []), (4, []), (30, []), (16, []), (2, []), (16, []), (12, [])], (pi [pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3])⟩
private noncomputable def s28l10 : SecondLargestSubsetCert := ⟨[(30, []), (6, []), (22, []), (16, []), (2, []), (16, []), (12, [])], (ssp 4 10 [m8, m8, (cp 19)] (pi [pc 3]) (pi [pr 40 [] ov]))⟩
private noncomputable def s28l11 : SecondLargestSubsetCert := ⟨[(30, []), (6, []), (4, []), (16, []), (2, []), (16, []), (12, [])], (pi [pc 13, pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pr 6 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3])⟩
private noncomputable def s28l12 : SecondLargestSubsetCert := ⟨[(30, []), (6, []), (30, []), (16, []), (2, []), (16, []), (12, [])], (pi [pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s28l13 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (4, []), (16, []), (2, []), (16, []), (12, [])], (ssp 4 10 [m8, m8, (cp 19)] (pi [pc 3]) (pi [pc 3, pc 11]))⟩
private noncomputable def s28l14 : SecondLargestSubsetCert := ⟨[(12, []), (2, []), (22, []), (16, []), (2, []), (16, []), (12, [])], (ssp 4 10 [m8, m8, (cp 19)] (pi [pc 3, pr 2 [] (sp 2 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 5, pc 3, pc 23, pr 4 [] (sp 2 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 3, pc 5]) (pi [pc 5, pc 3, pr 6 [] (sp 2 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pr 4 [] (sp 2 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 3, pc 5, pr 6 [] (sp 2 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 3, pc 17, pc 11, pc 3, pc 29]))⟩
private noncomputable def s28l15 : SecondLargestSubsetCert := ⟨[(12, []), (2, []), (4, []), (16, []), (2, []), (16, []), (12, [])], (pi [pc 7, pc 3, pc 5, pr 28 [] (sp 5 10 [m8, m8, (cp 307)] st ov), pc 3, pr 2 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pr 6 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 11, pc 3])⟩
private noncomputable def s28l16 : SecondLargestSubsetCert := ⟨[(12, []), (2, []), (30, []), (16, []), (2, []), (16, []), (12, [])], (pi [pc 5, pc 3])⟩
private noncomputable def s28l17 : SecondLargestSubsetCert := ⟨[(12, []), (4, []), (22, []), (16, []), (2, []), (16, []), (12, [])], (ssp 4 10 [m8, m8, (cp 19)] (pi [pr 6 [] ov]) (pi [pr 30 [] ov]))⟩
private noncomputable def s28l18 : SecondLargestSubsetCert := ⟨[(12, []), (4, []), (4, []), (16, []), (2, []), (16, []), (12, [])], (pi [pc 3, pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pr 6 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s28l19 : SecondLargestSubsetCert := ⟨[(12, []), (4, []), (30, []), (16, []), (2, []), (16, []), (12, [])], (pi [pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s28l20 : SecondLargestSubsetCert := ⟨[(12, []), (6, []), (22, []), (16, []), (2, []), (16, []), (12, [])], (pi [pr 2 [] ov, pr 8 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 5, pc 13, pc 3, pr 12 [] (sp 5 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s28l21 : SecondLargestSubsetCert := ⟨[(12, []), (6, []), (4, []), (16, []), (2, []), (16, []), (12, [])], (pi [pc 5, pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3])⟩
private noncomputable def s28l22 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (22, []), (16, []), (2, []), (16, []), (12, [])], (pi [pr 6 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 5])⟩
private noncomputable def s28l23 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (4, []), (16, []), (2, []), (16, []), (12, [])], (pi [pr 10 [] (sp 5 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s28l24 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (4, []), (16, []), (2, []), (16, []), (12, [])], (ssp 4 10 [m8, m8, (cp 19)] (pi []) (pi [pr 4 [] ov]))⟩
private noncomputable def s28l25 : SecondLargestSubsetCert := ⟨[(6, []), (2, []), (22, []), (16, []), (2, []), (16, []), (12, [])], (ssp 4 10 [m8, m8, (cp 19)] (pi [pr 4 [] ov, pc 3, pc 5, pc 7]) (pi [pc 5, pr 4 [] (sp 2 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 3, pc 17]))⟩
private noncomputable def s28l26 : SecondLargestSubsetCert := ⟨[(6, []), (2, []), (4, []), (16, []), (2, []), (16, []), (12, [])], (pi [pr 16 [] ov, pc 7, pc 3, pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 5, pc 3, pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3])⟩
private noncomputable def s28l27 : SecondLargestSubsetCert := ⟨[(6, []), (2, []), (30, []), (16, []), (2, []), (16, []), (12, [])], (pi [pr 6 [] (sp 5 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s28l28 : SecondLargestSubsetCert := ⟨[(6, []), (4, []), (22, []), (16, []), (2, []), (16, []), (12, [])], (pi [pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 7, pr 22 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 13, pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pr 2 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 5, pc 3, pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 17, pc 3, pc 5])⟩
private noncomputable def s28l29 : SecondLargestSubsetCert := ⟨[(6, []), (4, []), (4, []), (16, []), (2, []), (16, []), (12, [])], (pi [pr 4 [] ov, pc 3, pc 7, pc 5, pc 3])⟩
private noncomputable def s28l30 : SecondLargestSubsetCert := ⟨[(6, []), (6, []), (22, []), (16, []), (2, []), (16, []), (12, [])], (pi [pr 36 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 5, pc 7, pc 3])⟩
private noncomputable def s28l31 : SecondLargestSubsetCert := ⟨[(6, []), (6, []), (4, []), (16, []), (2, []), (16, []), (12, [])], (pi [pc 11, pc 5])⟩
private noncomputable def s28l32 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (22, []), (16, []), (2, []), (16, []), (12, [])], (pi [pr 4 [] ov, pc 3, pc 11])⟩
private noncomputable def s28l33 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (4, []), (16, []), (2, []), (16, []), (12, [])], (pi [pc 3, pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s28l34 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (22, []), (16, []), (2, []), (16, []), (12, [])], (pi [pr 6 [] ov, pc 3])⟩
private noncomputable def s28l35 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (2, []), (16, []), (2, []), (16, []), (12, [])], (ssp 5 10 [m8, m8, (cp 19)] (ssp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (pi [pr 8 [] (sp 8 36 [m8, (cy 17 1871), m8, (cy 3 13), m8, (cp 11), m8, (cp 59), m8, (cy 3 13), m8] st ov)]) (pi [pc 5, pc 41])) (ssp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (pi [pc 5, pc 3, pc 13]) (pi [pr 4 [] ov, pc 3, pr 2 [] (sp 8 36 [m8, (cy 17 1871), m8, (cy 3 13), m8, (cp 11), m8, (cp 59), m8, (cy 3 13), m8] st ov), pr 8 [] (sp 8 36 [m8, (cy 17 1871), m8, (cy 3 13), m8, (cp 11), m8, (cp 59), m8, (cy 3 13), m8] st ov)])))⟩
private noncomputable def s28l36 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (4, []), (16, []), (2, []), (16, []), (12, [])], (ssp 5 10 [m8, m8, (cp 19)] (pi [pc 5]) (pi [pr 6 [] (sp 8 36 [m8, (cy 17 1871), m8, (cy 3 13), m8, (cp 11), m8, (cp 59), m8, (cy 3 13), m8] st ov)]))⟩
private noncomputable def s28l37 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (6, []), (16, []), (2, []), (16, []), (12, [])], (pi [pr 4 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3, pc 5, pr 16 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3, pr 10 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pr 28 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3])⟩
private noncomputable def s28l38 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (22, []), (16, []), (2, []), (16, []), (12, [])], (ssp 4 10 [m8, m8, (cp 19)] (pi [pc 53, pc 3, pc 29]) (pi [pc 79, pc 7, pc 3, pr 4 [] (sp 7 28 [m8, (cy 17 1871), m8, (cy 3 13), m8, (cp 11), m8] st ov), pc 5, pc 3, pr 2 [] (sp 7 28 [m8, (cy 17 1871), m8, (cy 3 13), m8, (cp 11), m8] st ov), pr 4 [] (sp 7 28 [m8, (cy 17 1871), m8, (cy 3 13), m8, (cp 11), m8] st ov), pc 3, pc 5, pr 8 [] (sp 7 28 [m8, (cy 17 1871), m8, (cy 3 13), m8, (cp 11), m8] st ov), pc 3, pr 6 [] (sp 7 28 [m8, (cy 17 1871), m8, (cy 3 13), m8, (cp 11), m8] st ov), pc 29]))⟩
private noncomputable def s28l39 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (4, []), (16, []), (2, []), (16, []), (12, [])], (pi [pc 13, pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pr 2 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 5, pc 3, pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 17, pc 3, pc 5, pr 30 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pr 10 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 13, pc 3, pc 11])⟩
private noncomputable def s28l40 : SecondLargestSubsetCert := ⟨[(4, []), (2, []), (22, []), (16, []), (2, []), (16, []), (12, [])], (pi [pc 5, pc 3, pc 7, pr 28 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 5, pr 8 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 11, pc 7, pc 3, pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pr 6 [] (sp 5 10 [m8, m8, (cp 19)] st (sp 2 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov))])⟩
private noncomputable def s28l41 : SecondLargestSubsetCert := ⟨[(4, []), (2, []), (4, []), (16, []), (2, []), (16, []), (12, [])], (pi [pc 11, pc 3, pr 12 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s28l42 : SecondLargestSubsetCert := ⟨[(4, []), (4, []), (22, []), (16, []), (2, []), (16, []), (12, [])], (pi [pc 3, pr 2 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pr 8 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 5, pc 13, pc 3])⟩
private noncomputable def s28l43 : SecondLargestSubsetCert := ⟨[(4, []), (4, []), (4, []), (16, []), (2, []), (16, []), (12, [])], (pi [pc 3, pc 5, pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s28l44 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (22, []), (16, []), (2, []), (16, []), (12, [])], (pi [pc 7, pr 12 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3])⟩
private noncomputable def s28l45 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (4, []), (16, []), (2, []), (16, []), (12, [])], (pi [pc 3, pc 7])⟩
private noncomputable def s28l46 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (22, []), (16, []), (2, []), (16, []), (12, [])], (pi [pc 5, pc 3])⟩
private noncomputable def s28l47 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (4, []), (16, []), (2, []), (16, []), (12, [])], (ssp 4 10 [m8, m8, (cp 19)] (pi [pr 8 [] ov]) (pi []))⟩
private noncomputable def s28l48 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (6, []), (4, []), (16, []), (2, []), (16, []), (12, [])], (ssp 5 10 [m8, m8, (cp 19)] (pi [pr 4 [] (sp 8 36 [m8, (cy 17 1871), m8, (cy 3 13), m8, (cp 11), m8, (cp 59), m8, (cy 3 13), m8] st ov)]) (pi [pc 5, pc 19]))⟩
private noncomputable def s28l49 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (2, []), (16, []), (2, []), (16, []), (12, [])], (ssp 5 10 [m8, m8, (cp 19)] (pi [pc 3, pc 7]) (pi [pc 3, pc 19, pc 7]))⟩
private noncomputable def s28l50 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (4, []), (16, []), (2, []), (16, []), (12, [])], (pi [pc 3, pr 6 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 11, pc 3, pc 17, pc 5, pc 3, pc 7, pr 28 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3, pc 5, pr 8 [] (sp 6 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s28l51 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (6, []), (16, []), (2, []), (16, []), (12, [])], (pi [pr 16 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3, pr 30 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pr 4 [] (sp 6 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s28l52 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (4, []), (16, []), (2, []), (16, []), (12, [])], (ssp 4 10 [m8, m8, (cp 19)] (pi []) (pi []))⟩
private noncomputable def s28l53 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (6, []), (2, []), (16, []), (2, []), (16, []), (12, [])], (ssp 5 10 [m8, m8, (cp 19)] (ssp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (ssp 7 28 [m8, (cy 17 1871), m8, (cy 3 13), m8, (cp 11), m8] (pi [pc 3]) (pi [pc 3])) (ssp 7 28 [m8, (cy 17 1871), m8, (cy 3 13), m8, (cp 11), m8] (pi [pc 3]) (pi []))) sov)⟩
private noncomputable def s28l54 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (6, []), (4, []), (16, []), (2, []), (16, []), (12, [])], (ssp 5 10 [m8, m8, (cp 19)] (pi [pc 11]) (pi [pr 2 [] ov]))⟩
private noncomputable def s28l55 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (2, []), (16, []), (2, []), (16, []), (12, [])], (ssp 5 10 [m8, m8, (cp 19)] (pi [pc 3]) (pi [pr 12 [] ov, pr 40 [] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov)]))⟩
private noncomputable def s28l56 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (4, []), (16, []), (2, []), (16, []), (12, [])], (pi [pc 3, pr 16 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pr 4 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3, pc 5, pr 16 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3, pr 10 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pr 28 [] (sp 6 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s28l57 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (6, []), (16, []), (2, []), (16, []), (12, [])], (pi [pc 5, pc 3, pr 4 [] (sp 6 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s28l58 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (16, []), (2, []), (16, []), (12, [])], (ssp 5 10 [m8, m8, (cp 19)] (pi [pc 3]) (pi [pr 2 [] ov]))⟩
private noncomputable def s28l59 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (2, []), (16, []), (2, []), (16, []), (12, [])], (pi [pc 13, pr 4 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3, pr 4 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pr 6 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 3])⟩
private noncomputable def s28l60 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (4, []), (16, []), (2, []), (16, []), (12, [])], (pi [pc 3, pr 4 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pr 16 [] (sp 6 10 [m8, m8, (cp 19)] st ov)])⟩
private noncomputable def s28l61 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (6, []), (16, []), (2, []), (16, []), (12, [])], (pi [pr 16 [] (sp 6 10 [m8, m8, (cp 19)] st ov), pc 7])⟩

noncomputable def shard28Certs : BTree SecondLargestSubsetCert :=
  (bn 297380 s28l31 (bn 141732 s28l15 (bn 83364 s28l7 (bn 53668 s28l3 (bn 45476 s28l1 (bn 29092 s28l0 be be) (bn 51620 s28l2 be be)) (bn 76196 s28l5 (bn 57764 s28l4 be be) (bn 78244 s28l6 be be))) (bn 100772 s28l11 (bn 86436 s28l9 (bn 84388 s28l8 be be) (bn 99748 s28l10 be be)) (bn 137636 s28l13 (bn 102820 s28l12 be be) (bn 140708 s28l14 be be)))) (bn 199076 s28l23 (bn 151972 s28l19 (bn 148900 s28l17 (bn 143780 s28l16 be be) (bn 149924 s28l18 be be)) (bn 166308 s28l21 (bn 165284 s28l20 be be) (bn 198052 s28l22 be be))) (bn 274852 s28l27 (bn 271780 s28l25 (bn 268708 s28l24 be be) (bn 272804 s28l26 be be)) (bn 280996 s28l29 (bn 279972 s28l28 be be) (bn 296356 s28l30 be be))))) (bn 656292 s28l47 (bn 530852 s28l39 (bn 467364 s28l35 (bn 330148 s28l33 (bn 329124 s28l32 be be) (bn 394660 s28l34 be be)) (bn 491940 s28l37 (bn 475556 s28l36 be be) (bn 529828 s28l38 be be))) (bn 543140 s28l43 (bn 534948 s28l41 (bn 533924 s28l40 be be) (bn 542116 s28l42 be be)) (bn 559524 s28l45 (bn 558500 s28l44 be be) (bn 591268 s28l46 be be)))) (bn 860580 s28l55 (bn 754084 s28l51 (bn 729508 s28l49 (bn 704932 s28l48 be be) (bn 737700 s28l50 be be)) (bn 827812 s28l53 (bn 787364 s28l52 be be) (bn 836004 s28l54 be be))) (bn 926116 s28l59 (bn 885156 s28l57 (bn 868772 s28l56 be be) (bn 922020 s28l58 be be)) (bn 950692 s28l61 (bn 934308 s28l60 be be) be)))))

theorem shard28_ok :
    checkSecondLargestShard 103 204 103 13 shard28State shard28Certs = true :=
  rfl

end UALBF.QPN.SecondLargest.SecondLargest71Cert
