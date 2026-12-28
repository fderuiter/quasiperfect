import Quasiperfect.Kernel.SecondLargestCore
/-! Auto-generated pure-kernel second-largest prime factor shard `38` (`B = 71`, 23 leaves).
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

def shard38State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67],
    chosen := [19, 3],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 2,
    eNum := 57,
    eDen := 36,
    uNum := 57,
    uDen := 36,
    lNum := 242708370441032816408029001,
    lDen := 153289593267790160973558321,
    mask := 65,
    bit := 128 }

private noncomputable def s38l0 : SecondLargestSubsetCert := ⟨[(30, []), (6, []), (4, []), (2, []), (30, []), (4, []), (22, []), (4, []), (16, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s38l1 : SecondLargestSubsetCert := ⟨[(12, []), (6, []), (4, []), (2, []), (30, []), (4, []), (22, []), (4, []), (16, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s38l2 : SecondLargestSubsetCert := ⟨[(12, []), (30, []), (4, []), (2, []), (30, []), (4, []), (22, []), (4, []), (16, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s38l3 : SecondLargestSubsetCert := ⟨[(6, []), (6, []), (4, []), (2, []), (30, []), (4, []), (22, []), (4, []), (16, []), (12, [])], (pi [pr 16 [] ov])⟩
private noncomputable def s38l4 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (6, []), (4, []), (2, []), (30, []), (22, []), (4, []), (16, []), (12, [])], (pi [pr 16 [] ov])⟩
private noncomputable def s38l5 : SecondLargestSubsetCert := ⟨[(6, []), (12, []), (30, []), (6, []), (4, []), (2, []), (30, []), (4, []), (4, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s38l6 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (4, []), (2, []), (30, []), (4, []), (22, []), (4, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s38l7 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (6, []), (4, []), (2, []), (4, []), (22, []), (4, []), (16, []), (12, [])], (ssp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] (pi [pc 29, pc 3, pc 5]) (pi [pc 7, pr 4 [] (sp 11 24 [m8, (cy 17 1871), m8, (cy 3 13), m8] (sp 9 10 [(cp 29), (cp 19)] st (sp 7 6 [] st ov)) ov), pc 3, pr 2 [] (sp 11 24 [m8, (cy 17 1871), m8, (cy 3 13), m8] st (sp 9 10 [(cp 29), (cp 19)] st ov))]))⟩
private noncomputable def s38l8 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (6, []), (4, []), (2, []), (30, []), (22, []), (4, []), (16, []), (12, [])], (pi [pr 16 [] ov])⟩
private noncomputable def s38l9 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (6, []), (4, []), (2, []), (30, []), (4, []), (4, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s38l10 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (6, []), (4, []), (2, []), (4, []), (22, []), (4, []), (16, []), (12, [])], (pi [pr 4 [] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 11 24 [m8, (cy 17 1871), m8, (cy 3 13), m8] st (sp 9 10 [(cp 29), (cp 19)] (sp 7 6 [] st (sp 5 12 [m8, m3, m8] st ov)) ov)) ov), pc 3, pc 5, pc 7, pc 3, pr 6 [] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pr 4 [] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pc 3, pc 11])⟩
private noncomputable def s38l11 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (6, []), (4, []), (2, []), (30, []), (22, []), (4, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s38l12 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (6, []), (4, []), (2, []), (30, []), (4, []), (4, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s38l13 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (6, []), (4, []), (30, []), (4, []), (22, []), (4, []), (16, []), (12, [])], (pi [pc 3, pr 2 [] (sp 11 24 [m8, (cy 17 1871), m8, (cy 3 13), m8] (sp 9 10 [(cp 29), (cp 19)] (sp 7 6 [] st (sp 5 12 [m8, m3, m8] st ov)) ov) ov), pc 5, pc 3, pr 2 [] (sp 11 24 [m8, (cy 17 1871), m8, (cy 3 13), m8] st ov), pc 11, pc 3, pc 5, pr 4 [] (sp 11 24 [m8, (cy 17 1871), m8, (cy 3 13), m8] st ov), pc 3, pc 7, pr 6 [] (sp 11 24 [m8, (cy 17 1871), m8, (cy 3 13), m8] st (sp 9 10 [(cp 29), (cp 19)] st ov)), pc 3])⟩
private noncomputable def s38l14 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (6, []), (4, []), (2, []), (4, []), (22, []), (4, []), (16, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s38l15 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (6, []), (4, []), (2, []), (30, []), (22, []), (4, []), (16, []), (12, [])], (pi [pc 11])⟩
private noncomputable def s38l16 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (2, []), (30, []), (4, []), (22, []), (4, []), (16, []), (12, [])], (pi [pc 3, pc 11, pr 8 [] (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pc 3])⟩
private noncomputable def s38l17 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (4, []), (30, []), (4, []), (22, []), (4, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s38l18 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (4, []), (2, []), (4, []), (22, []), (4, []), (16, []), (12, [])], (pi [pc 11])⟩
private noncomputable def s38l19 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (30, []), (4, []), (22, []), (4, []), (16, []), (12, [])], (pi [])⟩
private noncomputable def s38l20 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (2, []), (4, []), (22, []), (4, []), (16, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s38l21 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (4, []), (4, []), (22, []), (4, []), (16, []), (12, [])], (pi [pc 3])⟩
private noncomputable def s38l22 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (4, []), (2, []), (30, []), (4, []), (22, []), (16, []), (12, [])], (pi [pc 7, pc 3, pr 2 [] (sp 7 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 5, pc 3, pr 6 [] (sp 7 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov), pc 11, pc 3, pc 5, pr 6 [] (sp 7 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st (sp 12 24 [m8, (cy 17 1871), m8, (cy 3 13), m8] st ov))])⟩

noncomputable def shard38Certs : BTree SecondLargestSubsetCert :=
  (bn 915204 s38l11 (bn 523012 s38l5 (bn 229124 s38l2 (bn 196356 s38l1 (bn 130820 s38l0 be be) be) (bn 521988 s38l4 (bn 327428 s38l3 be be) be)) (bn 784132 s38l8 (bn 782084 s38l7 (bn 589572 s38l6 be be) be) (bn 913156 s38l10 (bn 785156 s38l9 be be) be))) (bn 1007364 s38l17 (bn 978692 s38l14 (bn 974596 s38l13 (bn 916228 s38l12 be be) be) (bn 999172 s38l16 (bn 980740 s38l15 be be) be)) (bn 1027844 s38l20 (bn 1023748 s38l19 (bn 1011460 s38l18 be be) be) (bn 1047812 s38l22 (bn 1036036 s38l21 be be) be))))

theorem shard38_ok :
    checkSecondLargestShard 103 204 103 13 shard38State shard38Certs = true :=
  rfl

end UALBF.QPN.SecondLargest.SecondLargest71Cert
