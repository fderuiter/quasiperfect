import Quasiperfect.Kernel.SecondLargestCore
/-! Auto-generated pure-kernel second-largest prime factor shard `9` (`B = 53`, 2 leaves).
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

def shard9State : ShardState :=
  { restPrimes := [13, 17, 19, 23, 29, 31, 37, 41, 43, 47],
    chosen := [7, 5],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := true,
    count := 2,
    eNum := 35,
    eDen := 24,
    uNum := 285,
    uDen := 196,
    lNum := 1113267,
    lDen := 765625,
    mask := 6,
    bit := 16 }

noncomputable def shard9Certs : BTree SecondLargestSubsetCert :=
  (bn 64218
    ⟨[(10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (2, []), (4, []), (2, []), (6, []), (2, []), (6, [])], (pi [(pr 12 [] (sp 7 8 [m8, m8] (sp 5 6 [(cp 5)] (sp 10 16 [(cp 31), m8, m8, (cp 31)] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov) ov) ov)), (pc 11), (pc 3), (pr 16 [] (sp 7 8 [m8, m8] st ov)), (pc 7), (pc 3), (pr 4 [] (sp 7 8 [m8, m8] st ov)), (pc 5), (pc 3)])⟩
    (bn 63194
      ⟨[(10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (22, []), (4, []), (2, []), (6, []), (2, []), (6, [])], (ssp 6 8 [m8, m8] (pi [(pr 18 [] ov), (pc 3), (pc 5), (pr 18 [] (sp 10 16 [(pm 31), m8, m8, (pm 31)] st (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov))), (pc 3), (pc 13)]) (pi [(pc 5), (pc 3), (pc 13), (pr 12 [] (sp 10 16 [(pm 31), m8, m8, (pm 31)] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov))), (pc 3), (pc 5), (pc 17)]))⟩
      be
      be)
    be)

theorem shard9_ok : checkSecondLargestShard 97 192 97 14 shard9State shard9Certs = true :=
  rfl

end UALBF.QPN.SecondLargest.SecondLargest53Cert
