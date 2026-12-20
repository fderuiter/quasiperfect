import Quasiperfect.Kernel.SecondLargestCore
/-! Auto-generated pure-kernel second-largest prime factor shard `42` (`B = 67`, 0 leaves).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl` (zero `sorry`, zero `native_decide`). -/

namespace UALBF.QPN.SecondLargest.SecondLargest67Cert

open UALBF.QPN.SmoothnessStraddle
open UALBF.QPN.SecondLargest

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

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

def shard42State : ShardState :=
  { restPrimes := [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61],
    chosen := [17, 13, 11, 7],
    has3 := false,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := true,
    count := 4,
    eNum := 17017,
    eDen := 11520,
    uNum := 138567,
    uDen := 94080,
    lNum := 4624993130504182534424396289,
    lDen := 3140776256856966783596630089,
    mask := 60,
    bit := 64 }

noncomputable def shard42Certs : BTree SecondLargestSubsetCert :=
  be

theorem shard42_ok :
    checkSecondLargestShard 97 192 97 18 shard42State shard42Certs = true :=
  rfl

end UALBF.QPN.SecondLargest.SecondLargest67Cert
