import Quasiperfect.Kernel.SecondLargestCore
/-! Auto-generated pure-kernel second-largest prime factor shard `6` (`B = 71`, 15 leaves).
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

def shard6State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67],
    chosen := [17, 7, 3],
    has3 := true,
    has5 := false,
    v3Fixed4 := true,
    v7Fixed2 := false,
    count := 3,
    eNum := 357,
    eDen := 192,
    uNum := 14399,
    uDen := 7776,
    lNum := 104048747,
    lDen := 56205009,
    mask := 37,
    bit := 128 }

private noncomputable def s6l0 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (4, []), (2, []), (4, []), (4, [])], (ssp 4 8 [m8, m8] (ssp 5 10 [(cy 7 29), m3] (pi []) (pi [pc 3])) (ssp 5 10 [(cy 7 29), m3] (pi [pc 7]) (pi [])))⟩
private noncomputable def s6l1 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (6, []), (2, []), (4, []), (4, [])], (pi [pc 3, pc 17, pc 5, pc 3, pc 7, pr 28 [] (sp 5 8 [m8, m8] st ov), pc 3, pc 5, pr 8 [] (sp 5 8 [m8, m8] st ov), pc 3, pc 11, pc 7, pc 3, pr 16 [] (sp 5 8 [m8, m8] st (sp 6 10 [(cy 7 29), m3] st ov)), pr 6 [] (sp 5 8 [m8, m8] st (sp 6 10 [(cy 7 29), m3] st ov)), pc 3])⟩
private noncomputable def s6l2 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (6, []), (4, []), (2, []), (4, []), (4, [])], (ssp 4 8 [m8, m8] (ssp 5 10 [(cy 7 29), m3] (pi [pc 7]) (pi [pc 3])) sov)⟩
private noncomputable def s6l3 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (2, []), (2, []), (4, []), (4, [])], (ssp 4 8 [m8, m8] (ssp 5 10 [(cy 7 29), m3] (pi [pc 17, pc 3, pr 16 [] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 19]) (pi [pr 4 [] ov, pc 3, pc 17, pr 6 [] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 3])) (ssp 5 10 [(cy 7 29), m3] (pi [pc 3, pc 5, pc 19, pc 3, pr 6 [] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov)]) (pi [pr 6 [] ov, pc 3, pr 2 [] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pr 4 [] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 3, pr 2 [] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov)])))⟩
private noncomputable def s6l4 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (4, []), (2, []), (4, []), (4, [])], (ssp 4 8 [m8, m8] (pi [pc 3, pr 16 [] (sp 6 10 [(cy 7 29), m3] st ov), pc 17, pc 3, pc 5]) (pi [pr 40 [] (sp 6 10 [(cy 7 29), m3] st ov), pc 3, pc 5, pc 7, pc 3, pr 16 [] (sp 6 10 [(cy 7 29), m3] st ov)]))⟩
private noncomputable def s6l5 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (6, []), (2, []), (4, []), (4, [])], (pi [pc 7, pc 3, pc 13, pr 4 [] (sp 5 8 [m8, m8] st ov), pc 3, pr 4 [] (sp 5 8 [m8, m8] st ov), pr 6 [] (sp 5 8 [m8, m8] st (sp 6 10 [(cy 7 29), m3] st ov))])⟩
private noncomputable def s6l6 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (6, []), (4, []), (2, []), (4, []), (4, [])], (ssp 4 8 [m8, m8] (ssp 5 10 [(cy 7 29), m3] (pi []) (pi [pc 3])) (ssp 5 10 [(cy 7 29), m3] (pi [pc 11]) (pi [])))⟩
private noncomputable def s6l7 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (2, []), (2, []), (4, []), (4, [])], (ssp 4 8 [m8, m8] (pi [pc 3, pr 4 [] (sp 6 10 [(cy 7 29), m3] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov) ov), pc 5, pc 3, pr 30 [] (sp 6 10 [(cy 7 29), m3] st ov), pc 7, pc 3, pc 5, pc 11, pc 3]) (pi [pr 6 [] ov, pc 13, pc 3, pr 4 [] (sp 6 10 [(cy 7 29), m3] st ov), pc 5, pc 3, pr 10 [] (sp 6 10 [(cy 7 29), m3] st ov), pr 16 [] (sp 6 10 [(cy 7 29), m3] st ov), pc 3, pc 5, pr 8 [] (sp 6 10 [(cy 7 29), m3] st (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov)), pc 3, pc 7]))⟩
private noncomputable def s6l8 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (4, []), (2, []), (4, []), (4, [])], (pi [pc 11, pc 3, pc 17, pc 5, pc 3, pc 7, pr 28 [] (sp 5 8 [m8, m8] st ov), pc 3, pc 5, pr 8 [] (sp 5 8 [m8, m8] st ov), pc 3, pc 11, pc 7, pc 3, pr 16 [] (sp 5 8 [m8, m8] st (sp 6 10 [(cy 7 29), m3] st ov))])⟩
private noncomputable def s6l9 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (6, []), (2, []), (4, []), (4, [])], (pi [pr 16 [] ov, pc 3, pr 30 [] (sp 5 8 [m8, m8] st ov), pr 4 [] (sp 5 8 [m8, m8] st ov), pc 3, pc 7])⟩
private noncomputable def s6l10 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (2, []), (4, []), (4, [])], (ssp 4 8 [m8, m8] (ssp 5 10 [(cy 7 29), m3] (pi [pr 4 [] ov]) (pi [])) (ssp 5 10 [(cy 7 29), m3] (pi [pr 4 [] ov]) (pi [pr 2 [] ov])))⟩
private noncomputable def s6l11 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (2, []), (2, []), (4, []), (4, [])], (pi [pc 11, pc 3, pr 16 [] (sp 5 8 [m8, m8] (sp 6 10 [(cy 7 29), m3] st ov) ov), pc 7, pc 3, pr 4 [] (sp 5 8 [m8, m8] st ov), pc 5, pc 3, pr 16 [] (sp 5 8 [m8, m8] st (sp 6 10 [(cy 7 29), m3] st ov)), pr 4 [] (sp 5 8 [m8, m8] st (sp 6 10 [(cy 7 29), m3] st ov))])⟩
private noncomputable def s6l12 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (4, []), (2, []), (4, []), (4, [])], (pi [pr 30 [] (sp 5 8 [m8, m8] (sp 6 10 [(cy 7 29), m3] st ov) ov), pr 4 [] (sp 5 8 [m8, m8] st ov), pc 3, pc 7, pc 5, pc 3])⟩
private noncomputable def s6l13 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (6, []), (2, []), (4, []), (4, [])], (pi [pc 3, pc 11, pc 5])⟩
private noncomputable def s6l14 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (2, []), (4, []), (4, [])], (pi [pc 3, pr 4 [] (sp 5 8 [m8, m8] st ov)])⟩

noncomputable def shard6Certs : BTree SecondLargestSubsetCert :=
  (bn 860309 s6l7 (bn 729237 s6l3 (bn 491669 s6l1 (bn 475285 s6l0 be be) (bn 704661 s6l2 be be)) (bn 753813 s6l5 (bn 737429 s6l4 be be) (bn 835733 s6l6 be be))) (bn 925845 s6l11 (bn 884885 s6l9 (bn 868501 s6l8 be be) (bn 921749 s6l10 be be)) (bn 950421 s6l13 (bn 934037 s6l12 be be) (bn 983189 s6l14 be be))))

theorem shard6_ok :
    checkSecondLargestShard 103 204 103 13 shard6State shard6Certs = true :=
  rfl

end UALBF.QPN.SecondLargest.SecondLargest71Cert
