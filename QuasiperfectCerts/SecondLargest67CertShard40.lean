import Quasiperfect.Kernel.SecondLargestCore
/-! Auto-generated pure-kernel second-largest prime factor shard `40` (`B = 67`, 4 leaves).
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

def shard40State : ShardState :=
  { restPrimes := [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61],
    chosen := [13, 11, 5],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 3,
    eNum := 715,
    eDen := 480,
    uNum := 715,
    uDen := 480,
    lNum := 5162051593341173157314297041,
    lDen := 3465477650829044982253890625,
    mask := 26,
    bit := 64 }

noncomputable def shard40Certs : BTree SecondLargestSubsetCert :=
  (bn 515944
    ⟨[(6, []), (12, []), (30, []), (10, [(cp 43), (cp 61)]), (4, []), (30, []), (2, []), (22, []), (4, []), (16, []), (6, []), (16, []), (6, [])], (pi [(pc 3), (pr 30 [(cp 43), (pm 7), m8, m8, (cp 61), (cy 17 103), m8, m8, (cy 23 1381), (cp 11), m8, m8] (sp 7 6 [(cp 11)] st ov))])⟩
    (bn 507752
      ⟨[(6, []), (12, []), (30, []), (6, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (6, []), (16, []), (6, [])], (pi [(pr 40 [] (sp 7 6 [(cp 11)] (sp 13 16 [(cp 31), m8, m8, (cp 31)] (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov) ov)), (pc 17), (pc 3), (pc 7), (pr 12 [] (sp 7 6 [(cp 11)] st (sp 13 16 [(cp 31), m8, m8, (cp 31)] (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov))), (pc 3), (pr 4 [] (sp 7 6 [(cp 11)] st (sp 13 16 [(cp 31), m8, m8, (cp 31)] st (sp 5 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)))), (pc 5)])⟩
      (bn 491368
        ⟨[(6, []), (12, []), (30, []), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (6, []), (16, []), (6, [])], (ssp 6 6 [(cp 11)] (ssp 12 16 [(cp 31), m8, m8, (cp 31)] (ssp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] (ssp 8 12 [(cp 29), (cp 19), (cp 11)] (ssp 10 40 [(cp 61), m8, m8, (cp 61), (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), (cp 61), m8, m8, (cp 61)] (pi [(pc 3), (pc 11), (pc 13), (pc 3), (pc 5), (pc 37), (pc 3), (pc 7), (pc 181), (pc 3), (pc 53), (pr 32 [(cp 11), m8, (cp 37), m8, (cy 13 17317), m8, (cy 17 103), m8, (cy 7 7), m8, (cp 11), m8, (cp 59), m8] (sp 4 12 [m8, (cp 19), m8] st ov))]) (pi [(pc 83), (pc 3), (pc 7), (pc 5), (pc 3), (pc 31), (pr 16 [(pm 7), (cp 19), m8, m8, (cp 31)] (sp 4 12 [m8, (cp 19), m8] st ov)), (pc 3), (pc 5), (pc 7), (pc 3)])) (ssp 10 40 [(cp 61), m8, m8, (cp 61), (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), (cp 61), m8, m8, (cp 61)] (pi [(pc 3), (pr 6 [(cp 61), (cp 11)] (sp 4 12 [m8, (cp 19), m8] st ov)), (pc 5), (pc 3), (pr 22 [(pm 7), (cp 19), m8, m8, (cp 31), (cy 17 1021), m8, m8] (sp 4 12 [m8, (cp 19), m8] st ov)), (pc 67), (pc 3), (pc 5), (pc 61), (pc 3), (pc 13)]) (pi [(pr 2 [] (sp 4 12 [m8, (cp 19), m8] st ov)), (pc 3), (pc 7), (pc 47), (pc 3), (pr 16 [(cp 31), m8, (cp 13), m8, (cp 53), m8] (sp 4 12 [m8, (cp 19), m8] st ov)), (pc 5), (pc 3), (pc 19), (pc 7), (pc 3)]))) (ssp 8 12 [(cp 29), (cp 19), (cp 11)] (ssp 10 40 [(cp 61), m8, m8, (cp 61), (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), (cp 61), m8, m8, (cp 61)] (ssp 3 12 [m8, (cp 19), m8] (pi [(pc 3)]) (pi [])) (ssp 3 12 [m8, (cp 19), m8] (pi [(pc 5)]) (pi []))) (ssp 10 40 [(cp 61), m8, m8, (cp 61), (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), (cp 61), m8, m8, (cp 61)] (ssp 3 12 [m8, (cp 19), m8] (pi [(pc 3)]) (pi [])) (ssp 3 12 [m8, (cp 19), m8] (pi [(pc 11)]) (pi [(pc 11)]))))) (ssp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] (ssp 8 12 [(cp 29), (cp 19), (cp 11)] (ssp 10 40 [(cp 61), m8, m8, (cp 61), (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), (cp 61), m8, m8, (cp 61)] (ssp 3 12 [m8, (cp 19), m8] (pi [(pc 5)]) (pi [(pc 7)])) (ssp 3 12 [m8, (cp 19), m8] (pi [(pr 4 [] (sp 13 22 [m8, m8] st ov))]) (pi [(pc 313)]))) (ssp 10 40 [(cp 61), m8, m8, (cp 61), (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), (cp 61), m8, m8, (cp 61)] (ssp 3 12 [m8, (cp 19), m8] (pi [(pc 199)]) (pi [(pc 3)])) (ssp 3 12 [m8, (cp 19), m8] (pi []) (pi [(pc 3)])))) sov)) sov)⟩
        be
        be)
      be)
    (bn 520040
      ⟨[(6, []), (12, []), (30, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (2, []), (22, []), (4, []), (16, []), (6, []), (16, []), (6, [])], (pi [(pc 13), (pc 3)])⟩
      be
      be))

theorem shard40_ok :
    checkSecondLargestShard 97 192 97 18 shard40State shard40Certs = true :=
  rfl

end UALBF.QPN.SecondLargest.SecondLargest67Cert
