import Quasiperfect.Kernel.SecondLargestCore
/-! Auto-generated pure-kernel second-largest prime factor shard `28` (`B = 67`, 5 leaves).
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

def shard28State : ShardState :=
  { restPrimes := [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61],
    chosen := [13, 7, 5],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := true,
    count := 3,
    eNum := 455,
    eDen := 288,
    uNum := 3705,
    uDen := 2352,
    lNum := 5821321013481,
    lDen := 3695525640625,
    mask := 22,
    bit := 64 }

noncomputable def shard28Certs : BTree SecondLargestSubsetCert :=
  (bn 515674
    ⟨[(6, []), (12, []), (30, []), (10, [(cp 43), (cp 61)]), (4, []), (30, []), (2, []), (22, []), (4, []), (6, []), (2, []), (6, [])], (pi [(pc 7), (pr 6 [(cp 7), (cp 5)] (sp 7 6 [(cp 5)] (sp 12 16 [(cp 31), m8, m8, (cp 31)] st ov) ov)), (pc 3), (pc 5), (pr 30 [(cp 7), (cp 13), m8, m8, (cp 61), (cy 17 239), m8, m8, (cy 23 277), (cy 5 191), m8, m8] (sp 7 6 [(cp 5)] st ov)), (pc 3), (pr 2 [] (sp 7 6 [(cp 5)] st ov)), (pc 7), (pc 3), (pc 13), (pr 16 [(cp 31), m8, m8, (cp 31), (cy 11 6733), m8, m8] (sp 7 6 [(cp 5)] st (sp 12 16 [(cp 31), m8, m8, (cp 31)] st ov))), (pc 3), (pr 6 [] (sp 7 6 [(cp 5)] st (sp 12 16 [(cp 31), m8, m8, (cp 31)] st ov))), (pc 5)])⟩
    (bn 507482
      ⟨[(6, []), (12, []), (30, []), (6, []), (2, []), (30, []), (2, []), (22, []), (4, []), (6, []), (2, []), (6, [])], (ssp 6 6 [(cp 5)] (ssp 11 16 [(cp 31), m8, m8, (cp 31)] (ssp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] (pi [(pr 6 [] ov), (pc 47), (pc 3)]) (pi [(pc 11), (pc 5), (pc 3)])) (ssp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] (pi [(pc 3), (pc 41), (pr 6 [] (sp 9 10 [(cp 29), (cp 7)] st ov))]) (pi [(pc 7), (pr 16 [(cp 5), m8, (cp 7), m8, (cp 53), m8] (sp 9 10 [(cp 29), (cp 7)] st ov)), (pc 3), (pc 5)]))) (ssp 11 16 [(cp 31), m8, m8, (cp 31)] (ssp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] (pi [(pc 7), (pc 23), (pc 3), (pc 29)]) (pi [(pr 10 [(pm 151), m8, m8, (pm 151)] (sp 9 10 [(cp 29), (cp 7)] (sp 10 40 [(cp 61), m8, m8, (cp 61), (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), (cp 61), m8, m8, (cp 61)] st ov) ov)), (pc 3), (pc 7), (pc 5), (pc 3)])) (ssp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] (pi [(pr 4 [] (sp 9 10 [(cp 29), (cp 7)] (sp 10 40 [(cp 61), m8, m8, (cp 61), (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), (cp 61), m8, m8, (cp 61)] st ov) ov)), (pc 5), (pc 3), (pc 7), (pc 11)]) (pi [(pc 11), (pc 3), (pc 7), (pc 47), (pc 3), (pr 16 [(cp 29), (cp 37), m8, m8, (cp 31)] (sp 9 10 [(cp 29), (cp 7)] st ov))]))))⟩
      (bn 130650
        ⟨[(30, []), (10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (6, []), (2, []), (6, [])], (pi [(pr 2 [] ov)])⟩
        be
        be)
      be)
    (bn 521818
      ⟨[(6, []), (12, []), (30, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (30, []), (22, []), (4, []), (6, []), (2, []), (6, [])], (pi [(pr 4 [] (sp 12 16 [(pm 31), m8, m8, (cy 3 31)] st (sp 6 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)))])⟩
      (bn 519770
        ⟨[(6, []), (12, []), (30, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (2, []), (22, []), (4, []), (6, []), (2, []), (6, [])], (pi [(pc 13), (pc 3)])⟩
        be
        be)
      be))

theorem shard28_ok :
    checkSecondLargestShard 97 192 97 18 shard28State shard28Certs = true :=
  rfl

end UALBF.QPN.SecondLargest.SecondLargest67Cert
