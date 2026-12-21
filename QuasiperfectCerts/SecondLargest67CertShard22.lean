import Quasiperfect.Kernel.SecondLargestCore
/-! Auto-generated pure-kernel second-largest prime factor shard `22` (`B = 67`, 7 leaves).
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

def shard22State : ShardState :=
  { restPrimes := [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61],
    chosen := [3],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 1,
    eNum := 3,
    eDen := 2,
    uNum := 3,
    uDen := 2,
    lNum := 797161,
    lDen := 531441,
    mask := 1,
    bit := 64 }

noncomputable def shard22Certs : BTree SecondLargestSubsetCert :=
  (bn 327428
    ⟨[(6, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (30, []), (6, [(pm 5)]), (22, []), (4, []), (16, []), (12, [])], (pi [(pr 16 [] ov)])⟩
    (bn 196356
      ⟨[(12, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (6, [(pm 5)]), (22, []), (4, []), (16, []), (12, [])], (pi [(pc 3)])⟩
      (bn 130820
        ⟨[(30, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (6, [(pm 5)]), (22, []), (4, []), (16, []), (12, [])], (pi [(pc 3)])⟩
        be
        be)
      (bn 229124
        ⟨[(12, []), (30, []), (4, []), (2, []), (30, []), (6, [(pm 5)]), (22, []), (4, []), (16, []), (12, [])], (pi [(pc 3)])⟩
        be
        be))
    (bn 521988
      ⟨[(6, []), (12, []), (30, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (30, []), (22, []), (4, []), (16, []), (12, [])], (pi [(pr 16 [] ov)])⟩
      (bn 360196
        ⟨[(6, []), (30, []), (4, []), (2, []), (30, []), (6, [(pm 5)]), (22, []), (4, []), (16, []), (12, [])], (pi [(pc 3)])⟩
        be
        be)
      (bn 523012
        ⟨[(6, []), (12, []), (30, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (30, []), (6, [(pm 5)]), (4, []), (16, []), (12, [])], (pi [])⟩
        be
        be)))

theorem shard22_ok :
    checkSecondLargestShard 97 192 97 18 shard22State shard22Certs = true :=
  rfl

end UALBF.QPN.SecondLargest.SecondLargest67Cert
