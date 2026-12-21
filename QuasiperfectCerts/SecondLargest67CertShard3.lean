import Quasiperfect.Kernel.SecondLargestCore
/-! Auto-generated pure-kernel second-largest prime factor shard `3` (`B = 67`, 2 leaves).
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

def shard3State : ShardState :=
  { restPrimes := [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61],
    chosen := [17, 7, 3],
    has3 := true,
    has5 := false,
    v3Fixed4 := true,
    v7Fixed2 := false,
    count := 3,
    eNum := 357,
    eDen := 192,
    uNum := 14399,
    uDen := 7776,
    lNum := 104048747,
    lDen := 56205009,
    mask := 37,
    bit := 64 }

noncomputable def shard3Certs : BTree SecondLargestSubsetCert :=
  (bn 491669
    ⟨[(6, []), (12, []), (30, []), (6, []), (2, []), (4, []), (4, [])], (pi [(pc 3), (pc 17), (pc 5), (pc 3), (pc 7), (pr 48 [(cp 59), m8, m3, m8, (cy 37 149), m8, (cy 41 1559), m8, m3, m8] (sp 5 8 [m8, m8] st ov)), (pc 3), (pc 5), (pr 16 [m3, (cy 11 463), m8, m8] (sp 5 8 [m8, m8] st ov)), (pc 3), (pc 11), (pc 7), (pc 3), (pr 16 [] (sp 5 8 [m8, m8] st (sp 6 10 [(pm 29), m3] st ov))), (pr 6 [] (sp 5 8 [m8, m8] st (sp 6 10 [(pm 29), m3] st ov))), (pc 3)])⟩
    (bn 475285
      ⟨[(6, []), (12, []), (30, []), (4, []), (2, []), (4, []), (4, [])], (ssp 4 8 [m8, m8] (ssp 5 10 [(pm 29), m3] (pi []) (pi [(pc 3)])) (ssp 5 10 [(pm 29), m3] (pi [(pc 7)]) (pi [])))⟩
      be
      be)
    be)

theorem shard3_ok :
    checkSecondLargestShard 97 192 97 18 shard3State shard3Certs = true :=
  rfl

end UALBF.QPN.SecondLargest.SecondLargest67Cert
