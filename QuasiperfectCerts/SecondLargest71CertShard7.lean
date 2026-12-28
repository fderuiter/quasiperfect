import Quasiperfect.Kernel.SecondLargestCore
/-! Auto-generated pure-kernel second-largest prime factor shard `7` (`B = 71`, 36 leaves).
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

def shard7State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67],
    chosen := [19, 7, 3],
    has3 := true,
    has5 := false,
    v3Fixed4 := true,
    v7Fixed2 := false,
    count := 3,
    eNum := 399,
    eDen := 216,
    uNum := 16093,
    uDen := 8748,
    lNum := 103189899679293496758905161,
    lDen := 56096374552044532311768561,
    mask := 69,
    bit := 128 }

private noncomputable def s7l0 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (6, []), (2, []), (16, []), (4, []), (4, [])], (ssp 5 10 [(cy 7 29), m3] (pi [pr 6 [] ov, pc 3, pr 2 [] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 7, pc 3]) (pi [pc 13, pc 3, pr 6 [] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 17, pc 3]))⟩
private noncomputable def s7l1 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (6, []), (4, []), (16, []), (4, []), (4, [])], (pi [pc 3, pc 11, pr 8 [] (sp 6 10 [(cy 7 29), m3] st ov), pc 3, pc 7, pc 5])⟩
private noncomputable def s7l2 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (6, []), (2, []), (16, []), (4, []), (4, [])], (pi [pc 3, pc 13, pc 5, pc 3, pc 7, pr 6 [] (sp 6 10 [(cy 7 29), m3] st ov), pc 3, pc 5, pr 40 [] (sp 6 10 [(cy 7 29), m3] st ov), pc 3, pc 19])⟩
private noncomputable def s7l3 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (6, []), (4, []), (16, []), (4, []), (4, [])], (pi [pr 28 [] (sp 6 10 [(cy 7 29), m3] st ov), pc 3, pc 5])⟩
private noncomputable def s7l4 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (4, []), (2, []), (16, []), (4, []), (4, [])], (pi [pc 19, pc 7, pc 3, pr 6 [] (sp 6 10 [(cy 7 29), m3] st ov), pc 13, pc 3, pr 4 [] (sp 6 10 [(cy 7 29), m3] st ov), pc 5, pc 3, pr 10 [] (sp 6 10 [(cy 7 29), m3] st ov), pr 16 [] (sp 6 10 [(cy 7 29), m3] st (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov)), pc 3])⟩
private noncomputable def s7l5 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (6, []), (30, []), (16, []), (4, []), (4, [])], (ssp 5 10 [(cy 7 29), m3] (pi []) (pi []))⟩
private noncomputable def s7l6 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (6, []), (2, []), (16, []), (4, []), (4, [])], (pi [pc 3, pr 4 [] (sp 6 10 [(cy 7 29), m3] st ov), pc 5])⟩
private noncomputable def s7l7 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (6, []), (4, []), (16, []), (4, []), (4, [])], (pi [pc 3, pc 7])⟩
private noncomputable def s7l8 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (30, []), (16, []), (4, []), (4, [])], (pi [pr 10 [] (sp 6 10 [(cy 7 29), m3] st ov), pr 28 [] (sp 6 10 [(cy 7 29), m3] st ov)])⟩
private noncomputable def s7l9 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (2, []), (16, []), (4, []), (4, [])], (pi [pc 3, pc 7])⟩
private noncomputable def s7l10 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (4, []), (16, []), (4, []), (4, [])], (pi [pc 3])⟩
private noncomputable def s7l11 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (6, []), (16, []), (4, []), (4, [])], (pi [])⟩
private noncomputable def s7l12 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (4, []), (2, []), (16, []), (4, []), (4, [])], (ssp 5 10 [(cy 7 29), m3] (pi [pr 4 [] ov, pc 3, pr 2 [] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 5, pc 3]) (pi [pr 6 [] ov, pc 5, pc 3, pc 19, pc 11]))⟩
private noncomputable def s7l13 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (6, []), (30, []), (16, []), (4, []), (4, [])], (ssp 5 10 [(cy 7 29), m3] (pi []) (pi []))⟩
private noncomputable def s7l14 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (6, []), (2, []), (16, []), (4, []), (4, [])], (pi [pc 3, pc 13, pc 7, pc 3])⟩
private noncomputable def s7l15 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (6, []), (4, []), (16, []), (4, []), (4, [])], (pi [pc 13, pr 4 [] (sp 6 10 [(cy 7 29), m3] st ov)])⟩
private noncomputable def s7l16 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (4, []), (30, []), (16, []), (4, []), (4, [])], (ssp 5 10 [(cy 7 29), m3] (pi []) (pi [pr 6 [] ov]))⟩
private noncomputable def s7l17 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (4, []), (2, []), (16, []), (4, []), (4, [])], (pi [pc 3, pc 5, pr 28 [] (sp 6 10 [(cy 7 29), m3] st ov), pc 3])⟩
private noncomputable def s7l18 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (6, []), (30, []), (16, []), (4, []), (4, [])], (pi [pr 2 [] ov, pc 5, pc 3, pr 16 [] (sp 6 10 [(cy 7 29), m3] st ov), pc 17])⟩
private noncomputable def s7l19 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (6, []), (2, []), (16, []), (4, []), (4, [])], (pi [pc 3])⟩
private noncomputable def s7l20 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (6, []), (4, []), (16, []), (4, []), (4, [])], (pi [pc 5])⟩
private noncomputable def s7l21 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (30, []), (16, []), (4, []), (4, [])], (pi [pr 30 [] ov, pr 4 [] (sp 6 10 [(cy 7 29), m3] st ov)])⟩
private noncomputable def s7l22 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (2, []), (16, []), (4, []), (4, [])], (pi [pc 3])⟩
private noncomputable def s7l23 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (4, []), (16, []), (4, []), (4, [])], (pi [pr 10 [] (sp 6 10 [(cy 7 29), m3] st ov)])⟩
private noncomputable def s7l24 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (2, []), (30, []), (16, []), (4, []), (4, [])], (ssp 5 10 [(cy 7 29), m3] (ssp 2 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (ssp 0 24 [m8, m3, m8, (cy 13 79), m8, (cy 17 239), m8, m3, m8] (pi []) (pi [pc 61])) sov) sov)⟩
private noncomputable def s7l25 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (4, []), (30, []), (16, []), (4, []), (4, [])], (ssp 5 10 [(cy 7 29), m3] (pi [pc 11]) (pi []))⟩
private noncomputable def s7l26 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (4, []), (2, []), (16, []), (4, []), (4, [])], (pi [pc 7, pc 3, pr 4 [] (sp 6 10 [(cy 7 29), m3] st (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov))])⟩
private noncomputable def s7l27 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (6, []), (30, []), (16, []), (4, []), (4, [])], (pi [pc 3, pr 6 [] (sp 6 10 [(cy 7 29), m3] st ov), pc 11, pc 3])⟩
private noncomputable def s7l28 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (6, []), (2, []), (16, []), (4, []), (4, [])], (pi [pc 3])⟩
private noncomputable def s7l29 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (6, []), (4, []), (16, []), (4, []), (4, [])], (pi [pc 11])⟩
private noncomputable def s7l30 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (4, []), (16, []), (4, []), (4, [])], (ssp 5 10 [(cy 7 29), m3] (pi [pr 8 [] (sp 4 6 [] st ov)]) (pi [pc 13]))⟩
private noncomputable def s7l31 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (30, []), (16, []), (4, []), (4, [])], (pi [pr 4 [] (sp 6 10 [(cy 7 29), m3] st ov)])⟩
private noncomputable def s7l32 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (2, []), (16, []), (4, []), (4, [])], (pi [pc 11])⟩
private noncomputable def s7l33 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (4, []), (16, []), (4, []), (4, [])], (pi [pc 3])⟩
private noncomputable def s7l34 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (4, []), (16, []), (4, []), (4, [])], (pi [pc 5, pr 16 [] (sp 6 10 [(cy 7 29), m3] st ov), pc 3, pr 6 [] (sp 6 10 [(cy 7 29), m3] st ov), pr 4 [] (sp 6 10 [(cy 7 29), m3] st ov), pc 3, pr 36 [] (sp 6 10 [(cy 7 29), m3] st ov)])⟩
private noncomputable def s7l35 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (16, []), (4, []), (4, [])], (pi [pc 7])⟩

noncomputable def shard7Certs : BTree SecondLargestSubsetCert :=
  (bn 692501 s7l18 (bn 467221 s7l9 (bn 418069 s7l4 (bn 368917 s7l2 (bn 246037 s7l1 (bn 237845 s7l0 be be) be) (bn 377109 s7l3 be be)) (bn 442645 s7l7 (bn 434453 s7l6 (bn 430357 s7l5 be be) be) (bn 463125 s7l8 be be))) (bn 631061 s7l14 (bn 614677 s7l12 (bn 491797 s7l11 (bn 475413 s7l10 be be) be) (bn 626965 s7l13 be be)) (bn 676117 s7l16 (bn 639253 s7l15 be be) (bn 680213 s7l17 be be)))) (bn 823573 s7l27 (bn 737557 s7l23 (bn 725269 s7l21 (bn 704789 s7l20 (bn 696597 s7l19 be be) be) (bn 729365 s7l22 be be)) (bn 807189 s7l25 (bn 798997 s7l24 be be) (bn 811285 s7l26 be be))) (bn 860437 s7l32 (bn 854293 s7l30 (bn 835861 s7l29 (bn 827669 s7l28 be be) be) (bn 856341 s7l31 be be)) (bn 919829 s7l34 (bn 868629 s7l33 be be) (bn 921877 s7l35 be be)))))

theorem shard7_ok :
    checkSecondLargestShard 103 204 103 13 shard7State shard7Certs = true :=
  rfl

end UALBF.QPN.SecondLargest.SecondLargest71Cert
