import Quasiperfect.Kernel.SecondLargestCore
/-! Auto-generated pure-kernel second-largest prime factor shard `25` (`B = 71`, 3 leaves).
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

def shard25State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67],
    chosen := [17, 13, 11, 3],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 4,
    eNum := 7293,
    eDen := 3840,
    uNum := 7293,
    uDen := 3840,
    lNum := 64681827173786748303934845090097,
    lDen := 34064026014700475192681156961801,
    mask := 57,
    bit := 128 }

private noncomputable def s25l0 : SecondLargestSubsetCert := ⟨[(4, []), (12, []), (30, []), (2, []), (6, []), (16, []), (12, [])], (ssp 3 8 [m8, m8] (pi [pr 6 [] ov]) (pi [pr 4 [] (sp 7 36 [m8, (cy 17 1871), m8, (cp 13), m8, (cp 11), m8, (cp 59), m8, (cp 13), m8] st ov)]))⟩
private noncomputable def s25l1 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (30, []), (2, []), (6, []), (16, []), (12, [])], (ssp 3 8 [m8, m8] (pi [pr 6 [] ov]) (pi []))⟩
private noncomputable def s25l2 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (2, []), (6, []), (16, []), (12, [])], (pi [pc 3, pr 2 [] (sp 4 8 [m8, m8] st ov), pr 16 [] (sp 4 8 [m8, m8] st ov), pc 3, pr 6 [] (sp 4 8 [m8, m8] st ov), pc 11, pc 3, pc 17, pc 5, pc 3, pc 7])⟩

noncomputable def shard25Certs : BTree SecondLargestSubsetCert :=
  (bn 852196 s25l1 (bn 721124 s25l0 be be) (bn 917732 s25l2 be be))

theorem shard25_ok :
    checkSecondLargestShard 103 204 103 13 shard25State shard25Certs = true :=
  rfl

end UALBF.QPN.SecondLargest.SecondLargest71Cert
