import Quasiperfect.Kernel.SecondLargestCore
/-! Auto-generated pure-kernel second-largest prime factor shard `21` (`B = 71`, 0 leaves).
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

def shard21State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67],
    chosen := [19, 17, 7, 3],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 4,
    eNum := 6783,
    eDen := 3456,
    uNum := 6783,
    uDen := 3456,
    lNum := 208706626700837206058978994162907,
    lDen := 106365962582993647007781409800369,
    mask := 101,
    bit := 128 }

noncomputable def shard21Certs : BTree SecondLargestSubsetCert :=
  be

theorem shard21_ok :
    checkSecondLargestShard 103 204 103 13 shard21State shard21Certs = true :=
  rfl

end UALBF.QPN.SecondLargest.SecondLargest71Cert
