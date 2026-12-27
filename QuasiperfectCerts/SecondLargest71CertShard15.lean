import Quasiperfect.Kernel.SecondLargestCore
/-! Auto-generated pure-kernel second-largest prime factor shard `15` (`B = 71`, 19 leaves).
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

def shard15State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67],
    chosen := [19, 3],
    has3 := true,
    has5 := false,
    v3Fixed4 := true,
    v7Fixed2 := false,
    count := 2,
    eNum := 57,
    eDen := 36,
    uNum := 2299,
    uDen := 1458,
    lNum := 36840378321775614694361,
    lDen := 23363754498977314582161,
    mask := 65,
    bit := 128 }

private noncomputable def s15l0 : SecondLargestSubsetCert := ⟨[(30, []), (6, []), (4, []), (2, []), (30, []), (4, []), (22, []), (4, []), (16, []), (4, [])], (pi [])⟩
private noncomputable def s15l1 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (6, []), (4, []), (30, []), (4, []), (22, []), (4, []), (16, []), (4, [])], (pi [pc 7, pc 5])⟩
private noncomputable def s15l2 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (6, []), (4, []), (2, []), (4, []), (22, []), (4, []), (16, []), (4, [])], (pi [pr 28 [] ov, pc 3])⟩
private noncomputable def s15l3 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (6, []), (4, []), (2, []), (30, []), (22, []), (4, []), (16, []), (4, [])], (pi [pc 7])⟩
private noncomputable def s15l4 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (6, []), (2, []), (30, []), (4, []), (22, []), (4, []), (16, []), (4, [])], (ssp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] (pi [pc 3]) (pi [pc 3]))⟩
private noncomputable def s15l5 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (6, []), (4, []), (30, []), (4, []), (22, []), (4, []), (16, []), (4, [])], (pi [pc 13])⟩
private noncomputable def s15l6 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (6, []), (4, []), (2, []), (4, []), (22, []), (4, []), (16, []), (4, [])], (pi [])⟩
private noncomputable def s15l7 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (6, []), (2, []), (30, []), (4, []), (22, []), (4, []), (16, []), (4, [])], (pi [pr 6 [] (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pc 3, pc 7, pc 5, pc 3, pr 2 [] (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 9 10 [(cp 29), (cp 19)] st ov))])⟩
private noncomputable def s15l8 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (6, []), (4, []), (30, []), (4, []), (22, []), (4, []), (16, []), (4, [])], (pi [pc 5])⟩
private noncomputable def s15l9 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (6, []), (4, []), (2, []), (4, []), (22, []), (4, []), (16, []), (4, [])], (pi [pr 30 [] ov])⟩
private noncomputable def s15l10 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (4, []), (2, []), (30, []), (4, []), (22, []), (4, []), (16, []), (4, [])], (pi [pr 2 [] (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pr 4 [] (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pc 3, pr 2 [] (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pc 7, pc 3])⟩
private noncomputable def s15l11 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (6, []), (2, []), (30, []), (4, []), (22, []), (4, []), (16, []), (4, [])], (pi [pr 6 [] (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)])⟩
private noncomputable def s15l12 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (6, []), (4, []), (30, []), (4, []), (22, []), (4, []), (16, []), (4, [])], (pi [])⟩
private noncomputable def s15l13 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (6, []), (4, []), (2, []), (4, []), (22, []), (4, []), (16, []), (4, [])], (pi [pc 11])⟩
private noncomputable def s15l14 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (2, []), (30, []), (4, []), (22, []), (4, []), (16, []), (4, [])], (pi [])⟩
private noncomputable def s15l15 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (4, []), (30, []), (4, []), (22, []), (4, []), (16, []), (4, [])], (pi [])⟩
private noncomputable def s15l16 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (4, []), (2, []), (4, []), (22, []), (4, []), (16, []), (4, [])], (pi [pc 3])⟩
private noncomputable def s15l17 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (30, []), (4, []), (22, []), (4, []), (16, []), (4, [])], (pi [])⟩
private noncomputable def s15l18 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (4, []), (2, []), (30, []), (4, []), (22, []), (16, []), (4, [])], (pi [pr 4 [] ov])⟩

noncomputable def shard15Certs : BTree SecondLargestSubsetCert :=
  (bn 913157 s15l9 (bn 769797 s15l4 (bn 519941 s15l2 (bn 515845 s15l1 (bn 130821 s15l0 be be) be) (bn 521989 s15l3 be be)) (bn 900869 s15l7 (bn 782085 s15l6 (bn 777989 s15l5 be be) be) (bn 909061 s15l8 be be))) (bn 999173 s15l14 (bn 974597 s15l12 (bn 966405 s15l11 (bn 950021 s15l10 be be) be) (bn 978693 s15l13 be be)) (bn 1023749 s15l17 (bn 1011461 s15l16 (bn 1007365 s15l15 be be) be) (bn 1047813 s15l18 be be))))

theorem shard15_ok :
    checkSecondLargestShard 103 204 103 13 shard15State shard15Certs = true :=
  rfl

end UALBF.QPN.SecondLargest.SecondLargest71Cert
