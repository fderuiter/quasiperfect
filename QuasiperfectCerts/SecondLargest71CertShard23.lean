import Quasiperfect.Kernel.SecondLargestCore
/-! Auto-generated pure-kernel second-largest prime factor shard `23` (`B = 71`, 21 leaves).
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

def shard23State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67],
    chosen := [19, 7, 3],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 3,
    eNum := 399,
    eDen := 216,
    uNum := 399,
    uDen := 216,
    lNum := 679826145605332918758889231801,
    lDen := 368048313435964176497513528721,
    mask := 69,
    bit := 128 }

private noncomputable def s23l0 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (6, []), (4, []), (16, []), (4, []), (12, [])], (ssp 5 10 [(cy 7 29), m3] (pi []) (pi [pc 11]))⟩
private noncomputable def s23l1 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (2, []), (16, []), (4, []), (12, [])], (pi [pr 6 [] (sp 6 10 [(cy 7 29), m3] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov) ov), pr 4 [] (sp 6 10 [(cy 7 29), m3] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov) ov), pc 3, pr 36 [] (sp 6 10 [(cy 7 29), m3] st ov), pc 7, pc 3, pc 11, pc 5])⟩
private noncomputable def s23l2 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (4, []), (16, []), (4, []), (12, [])], (pi [pc 7, pc 3, pc 5, pr 28 [] (sp 6 10 [(cy 7 29), m3] st ov)])⟩
private noncomputable def s23l3 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (6, []), (16, []), (4, []), (12, [])], (pi [pc 11, pc 3])⟩
private noncomputable def s23l4 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (6, []), (4, []), (16, []), (4, []), (12, [])], (ssp 5 10 [(cy 7 29), m3] (pi [pc 47, pc 3]) (pi [pc 3, pr 2 [] (sp 7 24 [m8, (cy 17 1871), m8, (cy 3 13), m8] st ov), pc 29]))⟩
private noncomputable def s23l5 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (6, []), (2, []), (16, []), (4, []), (12, [])], (ssp 5 10 [(cy 7 29), m3] (pi [pr 6 [] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 3, pc 7, pc 5, pc 3, pr 2 [] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st (sp 7 24 [m8, (cy 17 1871), m8, (cy 3 13), m8] st ov))]) (pi [pc 13, pc 3, pc 5, pr 6 [] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 3, pr 2 [] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pr 4 [] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st (sp 7 24 [m8, (cy 17 1871), m8, (cy 3 13), m8] st ov))]))⟩
private noncomputable def s23l6 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (6, []), (4, []), (16, []), (4, []), (12, [])], (pi [pc 5, pc 7, pc 3, pr 16 [] (sp 6 10 [(cy 7 29), m3] st ov), pr 10 [] (sp 6 10 [(cy 7 29), m3] st ov), pc 3])⟩
private noncomputable def s23l7 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (30, []), (16, []), (4, []), (12, [])], (ssp 5 10 [(cy 7 29), m3] (pi [pc 3]) (pi []))⟩
private noncomputable def s23l8 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (2, []), (16, []), (4, []), (12, [])], (pi [pc 3, pc 5, pr 16 [] (sp 6 10 [(cy 7 29), m3] st ov)])⟩
private noncomputable def s23l9 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (4, []), (16, []), (4, []), (12, [])], (pi [pc 11])⟩
private noncomputable def s23l10 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (6, []), (16, []), (4, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s23l11 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (6, []), (2, []), (16, []), (4, []), (12, [])], (pi [pc 5, pc 3, pr 10 [] (sp 6 10 [(cy 7 29), m3] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov) ov), pr 16 [] (sp 6 10 [(cy 7 29), m3] st ov), pc 3, pc 5, pr 8 [] (sp 6 10 [(cy 7 29), m3] st ov), pc 3, pc 7, pc 11, pc 3, pr 4 [] (sp 6 10 [(cy 7 29), m3] st (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov)), pc 19])⟩
private noncomputable def s23l12 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (6, []), (4, []), (16, []), (4, []), (12, [])], (pi [pc 7, pc 3, pr 16 [] (sp 6 10 [(cy 7 29), m3] st ov), pr 6 [] (sp 6 10 [(cy 7 29), m3] st ov)])⟩
private noncomputable def s23l13 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (30, []), (16, []), (4, []), (12, [])], (pi [pc 3, pc 5, pc 23, pc 3, pc 11, pr 8 [] (sp 6 10 [(cy 7 29), m3] st ov), pc 3, pr 6 [] (sp 6 10 [(cy 7 29), m3] st ov), pc 7, pc 3, pr 28 [] (sp 6 10 [(cy 7 29), m3] st ov), pc 5, pc 3, pc 13])⟩
private noncomputable def s23l14 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (2, []), (16, []), (4, []), (12, [])], (pi [pc 3, pr 2 [] (sp 6 10 [(cy 7 29), m3] st ov), pr 8 [] (sp 6 10 [(cy 7 29), m3] st (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov))])⟩
private noncomputable def s23l15 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (4, []), (16, []), (4, []), (12, [])], (pi [pc 11])⟩
private noncomputable def s23l16 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (6, []), (16, []), (4, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s23l17 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (16, []), (4, []), (12, [])], (pi [pc 17, pc 3, pr 6 [] (sp 6 10 [(cy 7 29), m3] st ov)])⟩
private noncomputable def s23l18 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (2, []), (16, []), (4, []), (12, [])], (pi [pr 12 [] (sp 6 10 [(cy 7 29), m3] st ov)])⟩
private noncomputable def s23l19 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (4, []), (16, []), (4, []), (12, [])], (pi [pr 10 [] (sp 6 10 [(cy 7 29), m3] st ov)])⟩
private noncomputable def s23l20 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (6, []), (16, []), (4, []), (12, [])], (pi [pr 4 [] ov])⟩

noncomputable def shard23Certs : BTree SecondLargestSubsetCert :=
  (bn 753940 s23l10 (bn 696596 s23l5 (bn 475412 s23l2 (bn 467220 s23l1 (bn 442644 s23l0 be be) be) (bn 639252 s23l4 (bn 491796 s23l3 be be) be)) (bn 729364 s23l8 (bn 725268 s23l7 (bn 704788 s23l6 be be) be) (bn 737556 s23l9 be be))) (bn 885012 s23l16 (bn 856340 s23l13 (bn 835860 s23l12 (bn 827668 s23l11 be be) be) (bn 868628 s23l15 (bn 860436 s23l14 be be) be)) (bn 934164 s23l19 (bn 925972 s23l18 (bn 921876 s23l17 be be) be) (bn 950548 s23l20 be be))))

theorem shard23_ok :
    checkSecondLargestShard 103 204 103 13 shard23State shard23Certs = true :=
  rfl

end UALBF.QPN.SecondLargest.SecondLargest71Cert
