import Quasiperfect.Kernel.SecondLargestCore
/-! Auto-generated pure-kernel second-largest prime factor shard `22` (`B = 71`, 5 leaves).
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

def shard22State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67],
    chosen := [17, 7, 3],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 3,
    eNum := 357,
    eDen := 192,
    uNum := 357,
    uDen := 192,
    lNum := 685484324027,
    lDen := 368761064049,
    mask := 37,
    bit := 128 }

private noncomputable def s22l0 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (6, []), (2, []), (4, []), (12, [])], (ssp 4 8 [m8, m8] (ssp 5 10 [(cy 7 29), m3] (pi [pc 3, pr 6 [] (sp 7 24 [m8, (cy 17 1871), m8, (cy 3 13), m8] st ov)]) (pi [pr 6 [] ov, pc 7, pc 3])) (ssp 5 10 [(cy 7 29), m3] (pi [pc 43, pr 4 [] (sp 7 24 [m8, (cy 17 1871), m8, (cy 3 13), m8] st ov), pc 3, pc 5, pc 7]) (pi [pc 23, pc 3, pc 5, pc 13, pc 3, pc 19, pc 7])))⟩
private noncomputable def s22l1 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (6, []), (2, []), (4, []), (12, [])], (ssp 4 8 [m8, m8] (ssp 5 10 [(cy 7 29), m3] (pi [pr 2 [] ov]) (pi [pc 3])) (ssp 5 10 [(cy 7 29), m3] (pi [pc 7]) (pi [pc 19])))⟩
private noncomputable def s22l2 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (4, []), (2, []), (4, []), (12, [])], (ssp 4 8 [m8, m8] (ssp 5 10 [(cy 7 29), m3] (pi [pc 3]) (pi [pc 3])) (ssp 5 10 [(cy 7 29), m3] (pi [pr 4 [] ov]) (pi [pr 4 [] (sp 7 24 [m8, (cy 17 1871), m8, (cy 3 13), m8] st ov)])))⟩
private noncomputable def s22l3 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (6, []), (2, []), (4, []), (12, [])], (ssp 4 8 [m8, m8] (pi [pc 3, pc 5, pr 8 [] (sp 6 10 [(cy 7 29), m3] st ov), pc 3]) (pi [pc 3, pr 4 [] (sp 6 10 [(cy 7 29), m3] st ov), pc 19, pc 3, pc 5]))⟩
private noncomputable def s22l4 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (2, []), (4, []), (12, [])], (pi [pc 3, pc 5, pc 11, pc 3, pr 12 [] (sp 5 8 [m8, m8] st (sp 6 10 [(cy 7 29), m3] st ov))])⟩

noncomputable def shard22Certs : BTree SecondLargestSubsetCert :=
  (bn 934036 s22l2 (bn 884884 s22l1 (bn 753812 s22l0 be be) be) (bn 983188 s22l4 (bn 950420 s22l3 be be) be))

theorem shard22_ok :
    checkSecondLargestShard 103 204 103 13 shard22State shard22Certs = true :=
  rfl

end UALBF.QPN.SecondLargest.SecondLargest71Cert
