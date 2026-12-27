import Quasiperfect.Kernel.SecondLargestCore
/-! Auto-generated pure-kernel second-largest prime factor shard `66` (`B = 71`, 2 leaves).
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

def shard66State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67],
    chosen := [19, 17, 13, 11, 7],
    has3 := false,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 5,
    eNum := 323323,
    eDen := 207360,
    uNum := 323323,
    uDen := 207360,
    lNum := 69197125874169663753939253147505287995501065975257,
    lDen := 44390567218144830690532864607106862485725148726841,
    mask := 124,
    bit := 128 }

private noncomputable def s66l0 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (4, []), (2, []), (30, []), (22, []), (4, []), (16, []), (2, []), (6, []), (16, []), (4, [])], (pi [pc 3, pc 11, pr 36 [] (sp 12 10 [m8, m8, (cp 19)] st ov), pc 3, pc 5, pc 7, pc 3])⟩
private noncomputable def s66l1 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (4, []), (2, []), (30, []), (2, []), (4, []), (16, []), (2, []), (6, []), (16, []), (4, [])], (pi [pr 4 [] ov, pc 3, pc 11, pc 5])⟩

noncomputable def shard66Certs : BTree SecondLargestSubsetCert :=
  (bn 1047536 s66l1 (bn 1046512 s66l0 be be) be)

theorem shard66_ok :
    checkSecondLargestShard 103 204 103 13 shard66State shard66Certs = true :=
  rfl

end UALBF.QPN.SecondLargest.SecondLargest71Cert
