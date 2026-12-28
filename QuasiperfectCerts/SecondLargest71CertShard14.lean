import Quasiperfect.Kernel.SecondLargestCore
/-! Auto-generated pure-kernel second-largest prime factor shard `14` (`B = 71`, 25 leaves).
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

def shard14State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67],
    chosen := [17, 3],
    has3 := true,
    has5 := false,
    v3Fixed4 := true,
    v7Fixed2 := false,
    count := 2,
    eNum := 51,
    eDen := 32,
    uNum := 2057,
    uDen := 1296,
    lNum := 37147,
    lDen := 23409,
    mask := 33,
    bit := 128 }

private noncomputable def s14l0 : SecondLargestSubsetCert := ⟨[(30, []), (6, []), (4, []), (2, []), (30, []), (4, []), (22, []), (4, []), (2, []), (4, [])], (pi [pr 16 [] (sp 9 8 [m8, m8] (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov), pr 6 [] (sp 9 8 [m8, m8] st ov), pc 3, pr 2 [] (sp 9 8 [m8, m8] st ov), pc 5, pc 3, pr 4 [] (sp 9 8 [m8, m8] st ov), pc 19, pc 3, pc 5, pr 4 [] (sp 9 8 [m8, m8] st ov), pc 3, pc 7, pr 22 [] (sp 9 8 [m8, m8] st (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov))])⟩
private noncomputable def s14l1 : SecondLargestSubsetCert := ⟨[(12, []), (6, []), (4, []), (2, []), (30, []), (4, []), (22, []), (4, []), (2, []), (4, [])], (pi [pc 3, pc 11, pr 36 [] (sp 9 8 [m8, m8] st ov), pc 3, pc 5])⟩
private noncomputable def s14l2 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (4, []), (2, []), (30, []), (4, []), (22, []), (4, []), (2, []), (4, [])], (pi [pr 10 [] ov, pr 4 [] (sp 9 8 [m8, m8] st ov), pc 3])⟩
private noncomputable def s14l3 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (6, []), (2, []), (30, []), (4, []), (22, []), (4, []), (2, []), (4, [])], (pi [pr 4 [] ov, pr 6 [] (sp 9 8 [m8, m8] st ov)])⟩
private noncomputable def s14l4 : SecondLargestSubsetCert := ⟨[(6, []), (6, []), (4, []), (2, []), (30, []), (4, []), (22, []), (4, []), (2, []), (4, [])], (pi [pc 5, pc 11, pc 3, pr 12 [] (sp 9 8 [m8, m8] st ov), pr 16 [] (sp 9 8 [m8, m8] st (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov))])⟩
private noncomputable def s14l5 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (4, []), (2, []), (30, []), (4, []), (22, []), (4, []), (2, []), (4, [])], (pi [pr 4 [] ov, pc 3, pr 16 [] (sp 9 8 [m8, m8] st (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov))])⟩
private noncomputable def s14l6 : SecondLargestSubsetCert := ⟨[(6, []), (30, []), (6, []), (2, []), (30, []), (4, []), (22, []), (4, []), (2, []), (4, [])], (pi [pr 4 [] (sp 9 8 [m8, m8] st ov)])⟩
private noncomputable def s14l7 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (4, []), (2, []), (30, []), (4, []), (22, []), (4, []), (2, []), (4, [])], (pi [pr 4 [] (sp 9 8 [m8, m8] st ov)])⟩
private noncomputable def s14l8 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (6, []), (4, []), (2, []), (30, []), (22, []), (4, []), (2, []), (4, [])], (ssp 9 8 [m8, m8] (pi [pr 16 [] (sp 6 16 [m8, m8, (cp 487), (cp 23), m8, m8] st ov), pc 3]) (pi [pr 6 [] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pc 3]))⟩
private noncomputable def s14l9 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (6, []), (4, []), (2, []), (30, []), (4, []), (4, []), (2, []), (4, [])], (pi [pr 6 [] ov, pc 3, pr 16 [] (sp 10 8 [m8, m8] st ov), pc 5, pc 3, pr 2 [] (sp 10 8 [m8, m8] st ov), pr 8 [] (sp 10 8 [m8, m8] st ov)])⟩
private noncomputable def s14l10 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (4, []), (2, []), (30, []), (4, []), (22, []), (4, []), (2, []), (4, [])], (pi [pc 5, pc 3, pr 6 [] (sp 9 8 [m8, m8] st ov)])⟩
private noncomputable def s14l11 : SecondLargestSubsetCert := ⟨[(4, []), (30, []), (4, []), (2, []), (30, []), (4, []), (22, []), (4, []), (2, []), (4, [])], (pi [pr 4 [] ov, pr 6 [] (sp 9 8 [m8, m8] st ov)])⟩
private noncomputable def s14l12 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (6, []), (4, []), (2, []), (30, []), (22, []), (4, []), (2, []), (4, [])], (pi [pr 28 [] (sp 10 8 [m8, m8] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov), pc 3, pc 7, pc 17, pc 3, pr 6 [] (sp 10 8 [m8, m8] st ov), pc 5, pc 3, pc 13])⟩
private noncomputable def s14l13 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (6, []), (4, []), (2, []), (30, []), (4, []), (4, []), (2, []), (4, [])], (pi [pc 3, pr 16 [] (sp 10 8 [m8, m8] st ov), pc 5, pc 3])⟩
private noncomputable def s14l14 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (6, []), (4, []), (2, []), (30, []), (22, []), (4, []), (2, []), (4, [])], (pi [pc 3, pc 5, pc 13, pc 3, pr 12 [] (sp 10 8 [m8, m8] st ov), pc 11, pc 3, pr 16 [] (sp 10 8 [m8, m8] st (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov))])⟩
private noncomputable def s14l15 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (6, []), (4, []), (2, []), (30, []), (4, []), (4, []), (2, []), (4, [])], (pi [pr 16 [] (sp 10 8 [m8, m8] st ov), pc 3, pc 7])⟩
private noncomputable def s14l16 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (6, []), (4, []), (2, []), (4, []), (22, []), (4, []), (2, []), (4, [])], (ssp 9 8 [m8, m8] (ssp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] (pi [pr 2 [] (sp 9 10 [(cp 29), (cy 3 7)] st (sp 7 6 [] (sp 5 12 [m8, m3, m8] st ov) ov))]) (pi [pc 17])) (ssp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] (pi [pc 13]) (pi [pc 3])))⟩
private noncomputable def s14l17 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (6, []), (4, []), (2, []), (30, []), (22, []), (4, []), (2, []), (4, [])], (pi [pc 3, pr 2 [] (sp 10 8 [m8, m8] st ov), pc 13, pc 3])⟩
private noncomputable def s14l18 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (6, []), (4, []), (2, []), (30, []), (4, []), (4, []), (2, []), (4, [])], (pi [pc 11, pc 3])⟩
private noncomputable def s14l19 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (4, []), (30, []), (4, []), (22, []), (4, []), (2, []), (4, [])], (ssp 9 8 [m8, m8] (pi [pr 2 [] ov]) (pi [pc 7, pr 4 [] (sp 9 10 [(cp 29), (cy 3 7)] st ov), pc 3]))⟩
private noncomputable def s14l20 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (4, []), (2, []), (4, []), (22, []), (4, []), (2, []), (4, [])], (pi [pc 11, pc 3, pc 17, pc 5, pc 3, pc 7, pr 28 [] (sp 10 8 [m8, m8] st ov), pc 3, pc 5, pr 8 [] (sp 10 8 [m8, m8] st ov), pc 3, pc 11, pc 7])⟩
private noncomputable def s14l21 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (4, []), (2, []), (30, []), (22, []), (4, []), (2, []), (4, [])], (pi [pc 3, pc 7])⟩
private noncomputable def s14l22 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (30, []), (4, []), (22, []), (4, []), (2, []), (4, [])], (ssp 9 8 [m8, m8] (pi []) (pi []))⟩
private noncomputable def s14l23 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (2, []), (4, []), (22, []), (4, []), (2, []), (4, [])], (pi [pc 3, pr 30 [] (sp 10 8 [m8, m8] st ov), pr 4 [] (sp 10 8 [m8, m8] st ov), pc 3])⟩
private noncomputable def s14l24 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (4, []), (4, []), (22, []), (4, []), (2, []), (4, [])], (pi [pc 3, pc 7, pr 12 [] (sp 10 8 [m8, m8] st ov)])⟩

noncomputable def shard14Certs : BTree SecondLargestSubsetCert :=
  (bn 784005 s14l12 (bn 376453 s14l6 (bn 245381 s14l3 (bn 196229 s14l1 (bn 130693 s14l0 be be) (bn 228997 s14l2 be be)) (bn 360069 s14l5 (bn 327301 s14l4 be be) be)) (bn 522885 s14l9 (bn 521861 s14l8 (bn 425605 s14l7 be be) be) (bn 622213 s14l11 (bn 589445 s14l10 be be) be))) (bn 1007237 s14l19 (bn 978565 s14l16 (bn 915077 s14l14 (bn 785029 s14l13 be be) (bn 916101 s14l15 be be)) (bn 981637 s14l18 (bn 980613 s14l17 be be) be)) (bn 1023621 s14l22 (bn 1013381 s14l21 (bn 1011333 s14l20 be be) be) (bn 1035909 s14l24 (bn 1027717 s14l23 be be) be))))

theorem shard14_ok :
    checkSecondLargestShard 103 204 103 13 shard14State shard14Certs = true :=
  rfl

end UALBF.QPN.SecondLargest.SecondLargest71Cert
