import Quasiperfect.Kernel.SecondLargestCore
/-! Auto-generated pure-kernel second-largest prime factor shard `26` (`B = 71`, 16 leaves).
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

def shard26State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67],
    chosen := [19, 13, 11, 3],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 4,
    eNum := 8151,
    eDen := 4320,
    uNum := 8151,
    uDen := 4320,
    lNum := 64147925367486208773453372258067980472052937415211,
    lDen := 33998186212748879095946867726200412611060643365929,
    mask := 89,
    bit := 128 }

private noncomputable def s26l0 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (6, []), (16, []), (6, []), (16, []), (12, [])], (pi [pc 3, pc 7])⟩
private noncomputable def s26l1 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (6, []), (16, []), (6, []), (16, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s26l2 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (4, []), (16, []), (6, []), (16, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s26l3 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (6, []), (16, []), (6, []), (16, []), (12, [])], (pi [pc 11])⟩
private noncomputable def s26l4 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (16, []), (6, []), (16, []), (12, [])], (pi [pr 4 [] ov])⟩
private noncomputable def s26l5 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (4, []), (16, []), (6, []), (16, []), (12, [])], (pi [pr 6 [] (sp 7 28 [m8, (cy 17 1871), m8, (cp 13), m8, (cp 11), m8] st ov)])⟩
private noncomputable def s26l6 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (6, []), (16, []), (6, []), (16, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s26l7 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (2, []), (16, []), (6, []), (16, []), (12, [])], (pi [pc 13, pr 12 [] (sp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 3, pc 5])⟩
private noncomputable def s26l8 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (4, []), (16, []), (6, []), (16, []), (12, [])], (pi [pc 5])⟩
private noncomputable def s26l9 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (6, []), (16, []), (6, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s26l10 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (16, []), (6, []), (16, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s26l11 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (2, []), (16, []), (6, []), (16, []), (12, [])], (pi [pc 7, pr 12 [] (sp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov)])⟩
private noncomputable def s26l12 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (4, []), (16, []), (6, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s26l13 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (6, []), (16, []), (6, []), (16, []), (12, [])], (pi [pr 16 [] ov])⟩
private noncomputable def s26l14 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (16, []), (6, []), (16, []), (12, [])], (pi [pr 16 [] ov])⟩
private noncomputable def s26l15 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (16, []), (6, []), (16, []), (12, [])], (pi [])⟩

noncomputable def shard26Certs : BTree SecondLargestSubsetCert :=
  (bn 672100 s26l8 (bn 459108 s26l4 (bn 409956 s26l2 (bn 360804 s26l1 (bn 229732 s26l0 be be) be) (bn 426340 s26l3 be be)) (bn 622948 s26l6 (bn 606564 s26l5 be be) (bn 663908 s26l7 be be))) (bn 803172 s26l12 (bn 721252 s26l10 (bn 688484 s26l9 be be) (bn 794980 s26l11 be be)) (bn 852324 s26l14 (bn 819556 s26l13 be be) (bn 917860 s26l15 be be))))

theorem shard26_ok :
    checkSecondLargestShard 103 204 103 13 shard26State shard26Certs = true :=
  rfl

end UALBF.QPN.SecondLargest.SecondLargest71Cert
