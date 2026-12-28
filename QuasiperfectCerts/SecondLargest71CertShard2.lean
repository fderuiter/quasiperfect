import Quasiperfect.Kernel.SecondLargestCore
/-! Auto-generated pure-kernel second-largest prime factor shard `2` (`B = 71`, 1 leaves).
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

def shard2State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67],
    chosen := [5, 3],
    has3 := true,
    has5 := true,
    v3Fixed4 := true,
    v7Fixed2 := false,
    count := 2,
    eNum := 15,
    eDen := 8,
    uNum := 605,
    uDen := 324,
    lNum := 2363251,
    lDen := 1265625,
    mask := 3,
    bit := 128 }

private noncomputable def s2l0 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (4, [])], (pi [pc 17, pr 4 [] (sp 5 16 [(cy 3 31), m8, m8, (cy 3 31)] st ov), pc 3, pc 7, pc 5, pc 3, pr 2 [] (sp 5 16 [(cy 3 31), m8, m8, (cy 3 31)] st ov)])⟩

noncomputable def shard2Certs : BTree SecondLargestSubsetCert :=
  (bn 983053 s2l0 be be)

theorem shard2_ok :
    checkSecondLargestShard 103 204 103 13 shard2State shard2Certs = true :=
  rfl

end UALBF.QPN.SecondLargest.SecondLargest71Cert
