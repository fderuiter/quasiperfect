import Quasiperfect.Kernel.SecondLargestCore
/-! Auto-generated pure-kernel second-largest prime factor shard `37` (`B = 71`, 35 leaves).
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

def shard37State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67],
    chosen := [17, 3],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 2,
    eNum := 51,
    eDen := 32,
    uNum := 51,
    uDen := 32,
    lNum := 244728427,
    lDen := 153586449,
    mask := 33,
    bit := 128 }

private noncomputable def s37l0 : SecondLargestSubsetCert := ⟨[(12, []), (6, []), (4, []), (2, []), (30, []), (4, []), (22, []), (4, []), (2, []), (12, [])], (ssp 8 8 [m8, m8] (pi [pc 3, pc 13, pc 7, pc 3, pc 11, pr 4 [] (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pc 3, pc 23, pc 5, pc 3, pr 2 [] (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pc 17, pc 3, pc 5, pc 13]) (ssp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] (pi [pc 3, pc 13]) (pi [pc 3, pc 11, pr 8 [] (sp 10 24 [m8, (cy 17 1871), m8, (cy 3 13), m8] st (sp 8 10 [(cp 29), (cy 3 7)] st ov))])))⟩
private noncomputable def s37l1 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (4, []), (2, []), (30, []), (4, []), (22, []), (4, []), (2, []), (12, [])], (pi [pc 3, pr 6 [] (sp 9 8 [m8, m8] st ov), pc 11, pc 3, pc 17, pc 5, pc 3, pc 7, pr 28 [] (sp 9 8 [m8, m8] st ov), pc 3, pc 5, pr 8 [] (sp 9 8 [m8, m8] st (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov))])⟩
private noncomputable def s37l2 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (6, []), (2, []), (30, []), (4, []), (22, []), (4, []), (2, []), (12, [])], (pi [pr 16 [] (sp 9 8 [m8, m8] (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov), pc 3, pr 30 [] (sp 9 8 [m8, m8] st ov), pr 4 [] (sp 9 8 [m8, m8] st ov), pc 3])⟩
private noncomputable def s37l3 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (6, []), (4, []), (30, []), (4, []), (22, []), (4, []), (2, []), (12, [])], (pi [pr 16 [] ov, pc 3, pc 7, pr 12 [] (sp 9 8 [m8, m8] st ov)])⟩
private noncomputable def s37l4 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (6, []), (4, []), (2, []), (4, []), (22, []), (4, []), (2, []), (12, [])], (pi [pc 3, pr 10 [] (sp 9 8 [m8, m8] st ov)])⟩
private noncomputable def s37l5 : SecondLargestSubsetCert := ⟨[(6, []), (6, []), (4, []), (2, []), (30, []), (4, []), (22, []), (4, []), (2, []), (12, [])], (ssp 8 8 [m8, m8] (pi [pc 19, pc 11, pc 3, pc 5, pr 4 [] (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)]) (pi [pc 5, pc 3, pr 2 [] (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pc 7, pc 3, pc 5, pr 8 [] (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)]))⟩
private noncomputable def s37l6 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (4, []), (2, []), (30, []), (4, []), (22, []), (4, []), (2, []), (12, [])], (pi [pc 3, pr 16 [] (sp 9 8 [m8, m8] st ov), pr 4 [] (sp 9 8 [m8, m8] st ov), pc 3, pc 5, pr 16 [] (sp 9 8 [m8, m8] st ov), pc 3, pr 10 [] (sp 9 8 [m8, m8] st ov), pr 28 [] (sp 9 8 [m8, m8] st (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 10 24 [m8, (cy 17 1871), m8, (cy 3 13), m8] st ov) ov))])⟩
private noncomputable def s37l7 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (6, []), (2, []), (30, []), (4, []), (22, []), (4, []), (2, []), (12, [])], (pi [pr 16 [] ov, pc 5, pc 3, pr 4 [] (sp 9 8 [m8, m8] st ov)])⟩
private noncomputable def s37l8 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (6, []), (4, []), (30, []), (4, []), (22, []), (4, []), (2, []), (12, [])], (pi [pc 5, pc 3, pr 6 [] (sp 9 8 [m8, m8] st ov)])⟩
private noncomputable def s37l9 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (6, []), (4, []), (2, []), (4, []), (22, []), (4, []), (2, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s37l10 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (4, []), (2, []), (30, []), (4, []), (22, []), (4, []), (2, []), (12, [])], (pi [pc 3, pr 4 [] (sp 9 8 [m8, m8] st ov), pr 16 [] (sp 9 8 [m8, m8] st ov), pc 3])⟩
private noncomputable def s37l11 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (6, []), (2, []), (30, []), (4, []), (22, []), (4, []), (2, []), (12, [])], (pi [pr 16 [] (sp 9 8 [m8, m8] st ov), pc 7])⟩
private noncomputable def s37l12 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (6, []), (4, []), (30, []), (4, []), (22, []), (4, []), (2, []), (12, [])], (pi [pr 10 [] ov, pc 5])⟩
private noncomputable def s37l13 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (6, []), (4, []), (2, []), (30, []), (4, []), (4, []), (2, []), (12, [])], (ssp 9 8 [m8, m8] (ssp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] (pi [pc 5, pc 17, pc 3, pr 2 [] (sp 11 24 [m8, (cy 17 1871), m8, (cy 3 13), m8] st ov), pr 8 [] (sp 11 24 [m8, (cy 17 1871), m8, (cy 3 13), m8] st ov), pc 3, pc 7, pc 11]) (pi [pc 3, pr 4 [] (sp 11 24 [m8, (cy 17 1871), m8, (cy 3 13), m8] (sp 9 10 [(cy 7 29), (cy 3 7)] st ov) ov), pr 6 [] (sp 11 24 [m8, (cy 17 1871), m8, (cy 3 13), m8] (sp 9 10 [(cy 7 29), (cy 3 7)] st (sp 8 6 [] st ov)) ov), pc 3, pc 29, pc 5, pc 3, pc 47, pr 8 [] (sp 11 24 [m8, (cy 17 1871), m8, (cy 3 13), m8] st (sp 9 10 [(cy 7 29), (cy 3 7)] st ov))])) (ssp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] (ssp 10 24 [m8, (cy 17 1871), m8, (cy 3 13), m8] (ssp 8 10 [(cy 7 29), (cy 3 7)] (ssp 7 6 [] (pi [pc 19, pc 3, pc 5, pc 83]) (pi [pc 17, pc 3, pr 2 [] (sp 5 12 [m8, m3, m8] st ov), pr 4 [] (sp 5 12 [m8, m3, m8] st ov)])) (ssp 7 6 [] (pi [pr 4 [] (sp 5 12 [m8, m3, m8] st ov), pc 3, pc 71, pc 37]) (pi [pr 4 [] ov, pc 3, pc 11, pc 5]))) (ssp 8 10 [(cy 7 29), (cy 3 7)] (ssp 7 6 [] (pi [pc 47, pc 3, pc 83, pc 31]) (pi [pc 3, pr 4 [] (sp 5 12 [m8, m3, m8] st ov), pc 11, pc 3])) (ssp 7 6 [] (pi [pc 3, pr 2 [] (sp 5 12 [m8, m3, m8] st ov), pc 11, pc 3]) (pi [pc 5, pc 71, pc 3, pr 2 [] (sp 5 12 [m8, m3, m8] st ov)])))) (ssp 10 24 [m8, (cy 17 1871), m8, (cy 3 13), m8] (ssp 8 10 [(cy 7 29), (cy 3 7)] (ssp 7 6 [] (pi [pc 3, pr 2 [] (sp 5 12 [m8, m3, m8] st ov), pc 41, pc 3, pc 5, pr 4 [] (sp 5 12 [m8, m3, m8] st ov), pc 3, pc 11, pr 6 [] (sp 5 12 [m8, m3, m8] st ov), pc 3, pr 2 [] (sp 5 12 [m8, m3, m8] st ov), pc 7, pc 3]) (pi [pc 71, pc 3, pc 7, pc 13, pc 3, pc 19, pr 4 [] (sp 5 12 [m8, m3, m8] st ov), pc 3, pc 11, pc 5, pc 3, pr 6 [] (sp 5 12 [m8, m3, m8] st ov), pc 29])) (ssp 7 6 [] (pi [pc 5, pr 8 [] (sp 5 12 [m8, m3, m8] st ov), pc 3, pc 59, pc 11, pc 3, pc 101, pc 37, pc 3, pc 7, pc 5, pc 3, pc 17, pc 13]) (pi [pc 19, pc 47, pc 3, pc 23, pc 5, pc 3, pc 7, pr 8 [] (sp 5 12 [m8, m3, m8] st ov), pc 3, pc 5, pc 43, pc 3, pc 13]))) (ssp 8 10 [(cy 7 29), (cy 3 7)] (ssp 7 6 [] (pi [pc 17, pc 3, pc 5, pr 4 [] (sp 5 12 [m8, m3, m8] st ov), pc 3, pr 4 [] (sp 5 12 [m8, m3, m8] st ov), pc 7, pc 3, pc 19, pc 103, pc 3, pc 233, pc 5, pc 3]) (pi [pc 3, pc 41, pc 5, pc 3, pc 151, pc 13, pc 3, pc 5, pr 6 [] (sp 5 12 [m8, m3, m8] st ov), pc 3, pr 2 [] (sp 5 12 [m8, m3, m8] st ov), pc 11, pc 3, pc 7])) (ssp 7 6 [] (pi [pc 3, pc 7, pc 37, pc 3, pc 5, pc 103, pc 3, pr 2 [] (sp 5 12 [m8, m3, m8] st ov), pc 7, pc 3, pc 11, pc 43, pc 3, pr 6 [] (sp 5 12 [m8, m3, m8] st ov)]) (pi [pc 7, pc 3, pc 181, pc 5, pc 3, pc 11, pr 6 [] (sp 5 12 [m8, m3, m8] st ov), pc 3, pc 5, pr 4 [] (sp 5 12 [m8, m3, m8] st ov), pc 3, pc 79, pr 8 [] (sp 5 12 [m8, m3, m8] st ov), pc 3]))))))⟩
private noncomputable def s37l14 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (6, []), (4, []), (2, []), (30, []), (4, []), (22, []), (2, []), (12, [])], (pi [pc 3, pr 4 [] (sp 10 8 [m8, m8] st (sp 6 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov))])⟩
private noncomputable def s37l15 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (4, []), (2, []), (30, []), (4, []), (22, []), (4, []), (2, []), (12, [])], (pi [pc 19, pc 3, pc 5, pr 4 [] (sp 9 8 [m8, m8] st ov), pc 3, pc 7, pr 22 [] (sp 9 8 [m8, m8] st ov), pc 3, pc 13, pr 4 [] (sp 9 8 [m8, m8] st ov), pc 3, pr 2 [] (sp 9 8 [m8, m8] st ov), pc 5, pc 3, pr 16 [] (sp 9 8 [m8, m8] st ov), pc 17])⟩
private noncomputable def s37l16 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (4, []), (2, []), (30, []), (4, []), (22, []), (4, []), (2, []), (12, [])], (pi [pr 12 [] ov, pr 16 [] (sp 9 8 [m8, m8] st ov), pc 3, pr 30 [] (sp 9 8 [m8, m8] st ov), pr 4 [] (sp 9 8 [m8, m8] st ov)])⟩
private noncomputable def s37l17 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (6, []), (2, []), (30, []), (4, []), (22, []), (4, []), (2, []), (12, [])], (pi [pr 4 [] (sp 9 8 [m8, m8] st ov), pc 3])⟩
private noncomputable def s37l18 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (6, []), (4, []), (30, []), (4, []), (22, []), (4, []), (2, []), (12, [])], (pi [pc 7, pc 11])⟩
private noncomputable def s37l19 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (4, []), (2, []), (30, []), (4, []), (22, []), (4, []), (2, []), (12, [])], (pi [pr 4 [] ov, pc 3, pc 11])⟩
private noncomputable def s37l20 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (6, []), (2, []), (30, []), (4, []), (22, []), (4, []), (2, []), (12, [])], (pi [pr 6 [] ov, pc 3])⟩
private noncomputable def s37l21 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (6, []), (4, []), (2, []), (30, []), (4, []), (4, []), (2, []), (12, [])], (ssp 9 8 [m8, m8] (pi [pc 3, pc 7, pc 11, pc 3]) (pi [pc 3, pr 12 [] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pr 16 [] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pc 3]))⟩
private noncomputable def s37l22 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (4, []), (2, []), (30, []), (4, []), (22, []), (4, []), (2, []), (12, [])], (pi [pc 3, pr 16 [] (sp 9 8 [m8, m8] st ov), pc 7])⟩
private noncomputable def s37l23 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (6, []), (2, []), (30, []), (4, []), (22, []), (4, []), (2, []), (12, [])], (pi [pr 4 [] (sp 9 8 [m8, m8] st ov), pc 3])⟩
private noncomputable def s37l24 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (6, []), (4, []), (2, []), (30, []), (4, []), (4, []), (2, []), (12, [])], (ssp 9 8 [m8, m8] (pi [pc 19, pr 4 [] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)]) (pi [pr 2 [] ov, pc 13, pc 3]))⟩
private noncomputable def s37l25 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (6, []), (4, []), (2, []), (30, []), (22, []), (4, []), (2, []), (12, [])], (ssp 9 8 [m8, m8] (pi [pc 5, pc 11, pc 3]) (pi [pc 5, pr 8 [] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pc 3]))⟩
private noncomputable def s37l26 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (6, []), (4, []), (2, []), (30, []), (4, []), (4, []), (2, []), (12, [])], (pi [pc 3, pr 2 [] (sp 10 8 [m8, m8] st ov), pr 8 [] (sp 10 8 [m8, m8] st ov), pc 3, pc 5, pc 13])⟩
private noncomputable def s37l27 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (4, []), (2, []), (30, []), (22, []), (4, []), (2, []), (12, [])], (pi [pr 4 [] ov, pr 6 [] (sp 10 8 [m8, m8] st ov), pc 3, pr 16 [] (sp 10 8 [m8, m8] st ov), pc 5, pc 3, pr 2 [] (sp 10 8 [m8, m8] st (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov))])⟩
private noncomputable def s37l28 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (4, []), (2, []), (30, []), (4, []), (4, []), (2, []), (12, [])], (pi [pr 6 [] ov, pr 6 [] (sp 10 8 [m8, m8] st ov), pc 3])⟩
private noncomputable def s37l29 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (2, []), (4, []), (22, []), (4, []), (2, []), (12, [])], (ssp 9 8 [m8, m8] (pi [pr 4 [] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 11 24 [m8, (cy 17 1871), m8, (cy 3 13), m8] (sp 9 10 [(cp 29), (cy 3 7)] st ov) ov) ov), pc 3, pr 4 [] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pc 7, pc 3, pr 2 [] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pc 11, pc 3]) (pi [pc 3, pc 5, pc 17, pc 3, pc 7, pr 6 [] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pc 3, pr 2 [] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pc 23, pc 3, pr 2 [] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pc 5]))⟩
private noncomputable def s37l30 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (2, []), (30, []), (22, []), (4, []), (2, []), (12, [])], (pi [pr 16 [] (sp 10 8 [m8, m8] st ov), pc 3, pc 7])⟩
private noncomputable def s37l31 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (2, []), (30, []), (4, []), (4, []), (2, []), (12, [])], (pi [pc 5, pc 3])⟩
private noncomputable def s37l32 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (4, []), (4, []), (22, []), (4, []), (2, []), (12, [])], (ssp 9 8 [m8, m8] (pi []) (pi [pc 5]))⟩
private noncomputable def s37l33 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (4, []), (30, []), (22, []), (4, []), (2, []), (12, [])], (pi [pc 7, pc 3])⟩
private noncomputable def s37l34 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (4, []), (30, []), (4, []), (4, []), (2, []), (12, [])], (pi [pr 4 [] (sp 10 8 [m8, m8] st ov)])⟩

noncomputable def shard37Certs : BTree SecondLargestSubsetCert :=
  (bn 638596 s37l17 (bn 384644 s37l8 (bn 257668 s37l4 (bn 245380 s37l2 (bn 228996 s37l1 (bn 196228 s37l0 be be) be) (bn 253572 s37l3 be be)) (bn 360068 s37l6 (bn 327300 s37l5 be be) (bn 376452 s37l7 be be))) (bn 522884 s37l13 (bn 441988 s37l11 (bn 425604 s37l10 (bn 388740 s37l9 be be) be) (bn 450180 s37l12 be be)) (bn 589444 s37l15 (bn 523396 s37l14 be be) (bn 622212 s37l16 be be)))) (bn 981636 s37l26 (bn 818820 s37l22 (bn 704132 s37l20 (bn 687748 s37l19 (bn 646788 s37l18 be be) be) (bn 785028 s37l21 be be)) (bn 916100 s37l24 (bn 835204 s37l23 be be) (bn 980612 s37l25 be be))) (bn 1030788 s37l31 (bn 1027716 s37l29 (bn 1014404 s37l28 (bn 1013380 s37l27 be be) be) (bn 1029764 s37l30 be be)) (bn 1037956 s37l33 (bn 1035908 s37l32 be be) (bn 1038980 s37l34 be be)))))

theorem shard37_ok :
    checkSecondLargestShard 103 204 103 13 shard37State shard37Certs = true :=
  rfl

end UALBF.QPN.SecondLargest.SecondLargest71Cert
