import Quasiperfect.Kernel.SecondLargestCore
/-! Auto-generated pure-kernel second-largest prime factor shard `45` (`B = 71`, 5 leaves).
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

def shard45State : ShardState :=
  { restPrimes := [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67],
    chosen := [17, 7, 5],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := true,
    count := 3,
    eNum := 595,
    eDen := 384,
    uNum := 4845,
    uDen := 3136,
    lNum := 341772969,
    lDen := 221265625,
    mask := 38,
    bit := 128 }

private noncomputable def s45l0 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (6, []), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (2, []), (2, []), (6, [])], (ssp 10 8 [m8, m8] (ssp 7 6 [(cp 5)] (ssp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] (ssp 12 16 [(cp 31), m8, m8, (cp 31)] (pi [pc 7]) (pi [pc 23])) (ssp 12 16 [(cp 31), m8, m8, (cp 31)] (pi [pc 3]) (pi [pc 13, pc 37]))) (ssp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] (ssp 12 16 [(cp 31), m8, m8, (cp 31)] (pi [pc 3, pc 5]) (pi [pc 3, pc 7])) (ssp 12 16 [(cp 31), m8, m8, (cp 31)] (pi [pc 3, pr 4 [] (sp 10 10 [(cp 29), (cp 7)] st ov)]) (pi [pc 17, pc 3])))) (ssp 7 6 [(cp 5)] (ssp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] (ssp 12 16 [(cp 31), m8, m8, (cp 31)] (pi [pc 67, pr 2 [] (sp 10 10 [(cp 29), (cp 7)] st ov), pc 3, pr 6 [] (sp 10 10 [(cp 29), (cp 7)] st ov), pc 7, pc 3, pc 41, pc 5, pc 3, pc 13, pc 17, pc 3]) (pi [pc 3, pr 6 [] (sp 10 10 [(cp 29), (cp 7)] st ov), pc 5, pc 3, pr 4 [] (sp 10 10 [(cp 29), (cp 7)] st ov), pc 53, pc 3, pc 5, pr 4 [] (sp 10 10 [(cp 29), (cp 7)] st ov), pc 3, pc 43, pr 2 [] (sp 10 10 [(cp 29), (cp 7)] st ov), pc 3, pc 13, pc 23, pc 3])) (ssp 12 16 [(cp 31), m8, m8, (cp 31)] (ssp 9 10 [(cp 29), (cp 7)] (pi [pc 3, pc 7]) (pi [pc 3, pr 2 [] (sp 5 12 [m8, (cy 3 631), m8] st ov)])) (ssp 9 10 [(cp 29), (cp 7)] (pi [pc 7, pr 4 [] (sp 5 12 [m8, (cy 3 631), m8] st (sp 1 24 [m8, (cp 31), m8, (cy 13 79), m8, (cy 17 239), m8, (cp 43), m8] st ov))]) (pi [pc 5, pc 3])))) (ssp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] (ssp 12 16 [(cp 31), m8, m8, (cp 31)] (ssp 9 10 [(cp 29), (cp 7)] (pi [pc 3, pc 7]) (pi [pr 2 [] (sp 5 12 [m8, (cy 3 631), m8] (sp 1 24 [m8, (cp 31), m8, (cy 13 79), m8, (cy 17 239), m8, (cp 43), m8] st ov) ov), pc 7])) (ssp 9 10 [(cp 29), (cp 7)] (pi [pc 19, pc 71, pc 3]) (pi [pc 139, pc 3, pr 4 [] (sp 5 12 [m8, (cy 3 631), m8] st ov)]))) (ssp 12 16 [(cp 31), m8, m8, (cp 31)] (ssp 9 10 [(cp 29), (cp 7)] (pi [pr 2 [] (sp 5 12 [m8, (cy 3 631), m8] (sp 1 24 [m8, (cp 31), m8, (cy 13 79), m8, (cy 17 239), m8, (cp 43), m8] (sp 8 12 [(pm 3637), (cp 23)] (sp 11 10 [] st ov) ov) ov) ov), pc 5, pc 3]) (pi [pc 3, pc 61, pr 6 [] (sp 5 12 [m8, (cy 3 631), m8] st ov), pc 3])) (ssp 9 10 [(cp 29), (cp 7)] (pi [pc 3, pr 2 [] (sp 5 12 [m8, (cy 3 631), m8] st ov), pc 5, pc 3, pc 7, pc 11]) (pi [pr 2 [] ov, pc 5, pc 3, pc 23, pr 2 [] (sp 5 12 [m8, (cy 3 631), m8] st ov), pc 3, pc 5]))))))⟩
private noncomputable def s45l1 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (2, []), (2, []), (6, [])], (ssp 10 8 [m8, m8] (pi [pc 5, pr 4 [] (sp 8 6 [(cp 5)] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov)) ov), pc 3, pc 7]) (pi [pc 3, pc 5, pr 30 [] (sp 8 6 [(cp 5)] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov)) ov), pc 3, pr 10 [] (sp 8 6 [(cp 5)] st (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)), pc 13]))⟩
private noncomputable def s45l2 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (2, []), (30, []), (2, []), (22, []), (4, []), (2, []), (2, []), (6, [])], (pi [pr 36 [] (sp 11 8 [m8, m8] (sp 8 6 [(cp 5)] (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 13 16 [(cp 31), m8, m8, (cp 31)] st ov)) ov) ov), pc 3, pc 5, pc 7, pc 3, pc 13])⟩
private noncomputable def s45l3 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (4, []), (30, []), (2, []), (22, []), (4, []), (2, []), (2, []), (6, [])], (pi [pc 13, pc 3, pr 16 [] (sp 11 8 [m8, m8] st ov), pc 5])⟩
private noncomputable def s45l4 : SecondLargestSubsetCert := ⟨[(4, []), (6, []), (12, []), (30, []), (6, []), (4, []), (2, []), (2, []), (22, []), (4, []), (2, []), (2, []), (6, [])], (pi [pc 3, pc 7])⟩

noncomputable def shard45Certs : BTree SecondLargestSubsetCert :=
  (bn 1031834 s45l2 (bn 1015450 s45l1 (bn 982682 s45l0 be be) be) (bn 1044122 s45l4 (bn 1040026 s45l3 be be) be))

theorem shard45_ok :
    checkSecondLargestShard 103 204 103 13 shard45State shard45Certs = true :=
  rfl

end UALBF.QPN.SecondLargest.SecondLargest71Cert
