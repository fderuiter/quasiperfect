import Quasiperfect.Kernel.SecondLargestCore
/-! Auto-generated pure-kernel second-largest prime factor shard `12` (`B = 53`, 2 leaves).
    Zero Mathlib imports; verified strictly by Lean 4 kernel `rfl` (zero `sorry`, zero `native_decide`). -/

namespace UALBF.QPN.SecondLargest.SecondLargest53Cert

open UALBF.QPN.SmoothnessStraddle
open UALBF.QPN.SecondLargest

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

private abbrev m8 := ExpWitness.mod8
private abbrev m3 := ExpWitness.mod3
private abbrev cp := ExpWitness.coprime
private abbrev pm := ExpWitness.primeMod8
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

def shard12State : ShardState :=
  { restPrimes := [13, 17, 19, 23, 29, 31, 37, 41, 43, 47],
    chosen := [11, 5],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 2,
    eNum := 55,
    eDen := 40,
    uNum := 55,
    uDen := 40,
    lNum := 987188591361970662187,
    lDen := 717964529118315015625,
    mask := 10,
    bit := 16 }

noncomputable def shard12Certs : BTree SecondLargestSubsetCert :=
  (bn 64488
    ⟨[(10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (2, []), (4, []), (16, []), (2, []), (6, []), (16, []), (6, [])], (pi [(pc 3), (pr 16 [] (sp 8 10 [m8, m8, (cp 19)] (sp 5 6 [(cp 11)] st (sp 11 16 [(cp 31), m8, m8, (cp 31)] st (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov))) ov)), (pc 5), (pc 3), (pr 24 [(cp 11), m8, (pm 7), m8, (pm 79), m8, (pm 103), m8, (pm 7), m8] (sp 8 10 [m8, m8, (cp 19)] st (sp 5 6 [(cp 11)] st (sp 11 16 [(cp 31), m8, m8, (cp 31)] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)))))])⟩
    (bn 63464
      ⟨[(10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (22, []), (4, []), (16, []), (2, []), (6, []), (16, []), (6, [])], (pi [(pc 3), (pc 7), (pc 17), (pc 3), (pr 24 [(cp 43), (cp 37), m8, m8, (pm 31), (pm 647), m8, m8, (pm 277)] (sp 8 10 [m8, m8, (cp 19)] st ov)), (pc 5), (pc 3), (pc 13), (pc 7), (pc 3)])⟩
      be
      be)
    be)

theorem shard12_ok : checkSecondLargestShard 97 192 97 14 shard12State shard12Certs = true :=
  rfl

end UALBF.QPN.SecondLargest.SecondLargest53Cert
