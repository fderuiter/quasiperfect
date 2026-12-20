import Quasiperfect.Kernel.SecondLargestCore
/-! Auto-generated pure-kernel second-largest prime factor shard `8` (`B = 67`, 4 leaves).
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

def shard8State : ShardState :=
  { restPrimes := [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61],
    chosen := [3],
    has3 := true,
    has5 := false,
    v3Fixed4 := true,
    v7Fixed2 := false,
    count := 1,
    eNum := 3,
    eDen := 2,
    uNum := 121,
    uDen := 81,
    lNum := 121,
    lDen := 81,
    mask := 1,
    bit := 64 }

noncomputable def shard8Certs : BTree SecondLargestSubsetCert :=
  (bn 519941
    ⟨[(6, []), (12, []), (30, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (6, [(pm 5)]), (22, []), (4, []), (16, []), (4, [])], (pi [(pr 48 [(cp 59), m8, m3, m8, (cy 37 149), m8, (cy 41 1559), m8, m3, m8] ov), (pc 3)])⟩
    (bn 515845
      ⟨[(6, []), (12, []), (30, []), (10, [(cp 43), (cp 61)]), (4, []), (30, []), (6, [(pm 5)]), (22, []), (4, []), (16, []), (4, [])], (pi [(pc 7), (pc 5)])⟩
      (bn 130821
        ⟨[(30, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (6, [(pm 5)]), (22, []), (4, []), (16, []), (4, [])], (pi [])⟩
        be
        be)
      be)
    (bn 521989
      ⟨[(6, []), (12, []), (30, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (30, []), (22, []), (4, []), (16, []), (4, [])], (pi [(pc 7)])⟩
      be
      be))

theorem shard8_ok :
    checkSecondLargestShard 97 192 97 18 shard8State shard8Certs = true :=
  rfl

end UALBF.QPN.SecondLargest.SecondLargest67Cert
