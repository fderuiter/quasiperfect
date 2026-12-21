import Quasiperfect.Kernel.SecondLargestCore
/-! Auto-generated pure-kernel second-largest prime factor shard `31` (`B = 67`, 6 leaves).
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

def shard31State : ShardState :=
  { restPrimes := [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61],
    chosen := [17, 13, 11, 7, 5],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 5,
    eNum := 85085,
    eDen := 46080,
    uNum := 85085,
    uDen := 46080,
    lNum := 4438884299475228186186665225635187,
    lDen := 2404656821656115193691169911890625,
    mask := 62,
    bit := 64 }

noncomputable def shard31Certs : BTree SecondLargestSubsetCert :=
  (bn 467192
    ⟨[(6, []), (12, []), (30, []), (2, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (ssp 4 8 [m8, m8] (pi [(pc 3), (pr 4 [] (sp 8 10 [(pm 29), (pm 37)] (sp 9 16 [(pm 31), m8, m8, (cp 11)] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov) ov) ov)), (pc 19), (pc 3), (pc 5), (pr 6 [(cp 11)] (sp 8 10 [(pm 29), (pm 37)] st (sp 9 16 [(pm 31), m8, m8, (cp 11)] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov) (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov))))]) (pi [(pc 5), (pc 3), (pr 16 [] (sp 8 10 [(pm 29), (pm 37)] (sp 9 16 [(pm 31), m8, m8, (cp 11)] st (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov)) ov)), (pc 17), (pc 3), (pc 5), (pr 30 [] (sp 8 10 [(pm 29), (pm 37)] st (sp 9 16 [(pm 31), m8, m8, (cp 11)] st (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov))))]))⟩
    (bn 442616
      ⟨[(6, []), (12, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (ssp 4 8 [m8, m8] (pi [(pc 11), (pr 2 [] (sp 8 10 [(pm 29), (pm 37)] (sp 9 16 [(pm 31), m8, m8, (cp 11)] st ov) ov)), (pc 3), (pr 6 [] (sp 8 10 [(pm 29), (pm 37)] (sp 9 16 [(pm 31), m8, m8, (cp 11)] st ov) ov)), (pc 7), (pc 3), (pr 28 [] (sp 8 10 [(pm 29), (pm 37)] st ov)), (pc 5), (pc 3), (pc 13), (pr 12 [] (sp 8 10 [(pm 29), (pm 37)] st ov)), (pc 3), (pc 5), (pc 17), (pc 3), (pr 16 [] (sp 8 10 [(pm 29), (pm 37)] st (sp 9 16 [(pm 31), m8, m8, (cp 11)] st ov))), (pc 19), (pc 3)]) (ssp 7 10 [(pm 29), (pm 37)] (pi [(pc 3), (pc 19), (pc 11), (pc 3), (pc 5)]) (pi [(pc 5), (pc 19), (pc 3), (pr 22 [(cp 43), (cp 7), m8, m8, (cp 7), (cy 17 103), m8, m8] (sp 9 16 [(pm 31), m8, m8, (cp 11)] st ov)), (pr 6 [(cp 43), (cp 11)] (sp 9 16 [(pm 31), m8, m8, (cp 11)] st ov))])))⟩
      (bn 434424
        ⟨[(6, []), (12, []), (6, []), (2, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (ssp 4 8 [m8, m8] (ssp 7 10 [(pm 29), (pm 37)] (ssp 8 16 [(pm 31), m8, m8, (cp 11)] (ssp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (pi [(pc 3)]) (pi [])) (ssp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (pi []) (pi [(pc 3)]))) (ssp 8 16 [(pm 31), m8, m8, (cp 11)] (ssp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (pi []) (pi [])) (ssp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (pi [(pr 12 [(cp 5), m8, (cp 7), m8] (sp 6 40 [(cp 61), m8, m8, (cp 61), (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), (cp 61), m8, m8, (cp 61)] st ov))]) (pi [(pc 7)])))) (ssp 7 10 [(pm 29), (pm 37)] (ssp 8 16 [(pm 31), m8, m8, (cp 11)] (ssp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (pi []) (pi [(pc 7)])) (ssp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (pi [(pr 16 [(cp 7), (cp 11), (pm 29), (cp 7), (cy 11 23), (cp 13), (cp 11)] ov)]) (pi [(pc 7)]))) (ssp 8 16 [(pm 31), m8, m8, (cp 11)] (ssp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (pi [(pc 7), (pc 37)]) (pi [(pc 31), (pc 13)])) (ssp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (pi [(pc 3), (pc 37)]) (pi [(pc 3), (pc 5), (pc 7)])))))⟩
        be
        be)
      (bn 463096
        ⟨[(6, []), (12, []), (30, []), (30, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (ssp 4 8 [m8, m8] (ssp 7 10 [(pm 29), (cp 37)] (ssp 8 16 [(pm 31), m8, m8, (cp 11)] (pi [(pr 16 [(pm 29), (cp 13), m8, m8, (cp 13)] (sp 6 40 [(cp 61), m8, m8, (cp 61), (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), (cp 61), m8, m8, (cp 61)] st ov))]) (pi [(pc 7), (pc 3)])) (ssp 8 16 [(pm 31), m8, m8, (cp 11)] (ssp 5 40 [(cp 61), m8, m8, (cp 61), (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), (cp 61), m8, m8, (cp 61)] (pi [(pc 5)]) (pi [(pc 109)])) (ssp 5 40 [(cp 61), m8, m8, (cp 61), (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), (cp 61), m8, m8, (cp 61)] (pi [(pc 3), (pr 22 [(cp 7), (pm 71), (pm 197), (cp 7), (cy 11 4951), (cy 13 9413), (cp 7), (cy 17 6733), (cy 19 29717), (cp 7)] (sp 8 12 [] st ov)), (pc 251), (pc 3), (pc 5)]) (pi [(pc 19), (pc 3), (pc 5), (pc 7)])))) sov)⟩
        be
        be))
    (bn 491768
      ⟨[(6, []), (12, []), (30, []), (6, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (pi [(pr 2 [] ov), (pc 13), (pc 3), (pr 16 [] (sp 5 8 [m8, m8] st ov)), (pc 5)])⟩
      (bn 475384
        ⟨[(6, []), (12, []), (30, []), (4, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (pi [(pc 11), (pc 3), (pr 16 [] (sp 5 8 [m8, m8] (sp 8 10 [(pm 29), (pm 37)] st ov) ov)), (pc 7), (pc 3), (pr 4 [] (sp 5 8 [m8, m8] st ov)), (pc 5), (pc 3), (pr 16 [] (sp 5 8 [m8, m8] st (sp 8 10 [(pm 29), (pm 37)] st ov))), (pr 2 [] (sp 5 8 [m8, m8] st (sp 8 10 [(pm 29), (pm 37)] st ov)))])⟩
        be
        be)
      be))

theorem shard31_ok :
    checkSecondLargestShard 97 192 97 18 shard31State shard31Certs = true :=
  rfl

end UALBF.QPN.SecondLargest.SecondLargest67Cert
