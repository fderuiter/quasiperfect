import Quasiperfect.Kernel.SecondLargestCore
/-! Auto-generated pure-kernel second-largest prime factor shard `65` (`B = 71`, 0 leaves).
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

def shard65State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67],
    chosen := [19, 17, 13, 5],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 4,
    eNum := 20995,
    eDen := 13824,
    uNum := 20995,
    uDen := 13824,
    lNum := 9546051648546713203140951877734371,
    lDen := 6286886180835698635275987804390625,
    mask := 114,
    bit := 128 }

noncomputable def shard65Certs : BTree SecondLargestSubsetCert :=
  be

theorem shard65_ok :
    checkSecondLargestShard 103 204 103 13 shard65State shard65Certs = true :=
  rfl

end UALBF.QPN.SecondLargest.SecondLargest71Cert
