import Quasiperfect.Kernel.SecondLargestCore
/-! Auto-generated pure-kernel second-largest prime factor shard `11` (`B = 53`, 15 leaves).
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

def shard11State : ShardState :=
  { restPrimes := [13, 17, 19, 23, 29, 31, 37, 41, 43, 47],
    chosen := [7, 5],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 2,
    eNum := 35,
    eDen := 24,
    uNum := 35,
    uDen := 24,
    lNum := 54706331,
    lDen := 37515625,
    mask := 6,
    bit := 16 }

noncomputable def shard11Certs : BTree SecondLargestSubsetCert :=
  (bn 46040
    ⟨[(6, []), (2, []), (30, []), (4, []), (16, []), (2, []), (6, []), (4, []), (6, [])], (ssp 5 10 [m8, m8, (cp 19)] (pi [(pc 13), (pc 7), (pc 3), (pc 5)]) (pi [(pr 6 [] ov), (pc 11), (pc 3), (pc 17), (pc 5)]))⟩
    (bn 28120
      ⟨[(4, []), (2, []), (2, []), (22, []), (16, []), (2, []), (6, []), (4, []), (6, [])], (pi [(pc 11), (pc 3), (pr 12 [] (sp 6 10 [m8, m8, (cp 19)] (sp 8 10 [(cp 29), (cp 19)] st (sp 3 6 [(cp 5)] st ov)) ov)), (pr 16 [] (sp 6 10 [m8, m8, (cp 19)] st ov)), (pc 3), (pr 30 [] (sp 6 10 [m8, m8, (cp 19)] st (sp 8 10 [(cp 29), (cp 19)] (sp 3 6 [(cp 5)] st (sp 9 16 [(cp 31), m8, m8, (cp 31)] (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov)) ov))), (pr 2 [] (sp 6 10 [m8, m8, (cp 19)] st (sp 8 10 [(cp 29), (cp 19)] st (sp 3 6 [(cp 5)] st (sp 9 16 [(cp 31), m8, m8, (cp 31)] (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov)))))])⟩
      (bn 15832
        ⟨[(2, []), (30, []), (2, []), (22, []), (16, []), (2, []), (6, []), (4, []), (6, [])], (ssp 5 10 [m8, m8, (cp 19)] (ssp 7 10 [(cp 29), (cp 37)] (ssp 2 6 [(cp 5)] (pi [(pc 3), (pr 28 [] (sp 9 16 [(cp 31), m8, m8, (cp 31)] (sp 1 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov)), (pc 5), (pc 3), (pc 13), (pr 12 [] (sp 9 16 [(cp 31), m8, m8, (cp 31)] st (sp 1 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov))), (pc 3)]) (pi [(pc 17), (pc 3), (pr 16 [] (sp 9 16 [(cp 31), m8, m8, (cp 31)] (sp 1 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov)), (pc 19), (pc 3), (pc 7), (pr 16 [] (sp 9 16 [(cp 31), m8, m8, (cp 31)] st (sp 1 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)))])) (ssp 2 6 [(cp 5)] (pi [(pr 16 [] ov), (pc 3), (pc 23), (pc 5), (pc 3), (pr 4 [] (sp 9 16 [(cp 31), m8, m8, (cp 31)] st (sp 1 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov))), (pc 7), (pc 3)]) (pi [(pr 2 [] (sp 9 16 [(cp 31), m8, m8, (cp 31)] (sp 1 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov)), (pc 3), (pc 17), (pr 6 [] (sp 9 16 [(cp 31), m8, m8, (cp 31)] (sp 1 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov)), (pc 3), (pc 11), (pr 12 [(pm 1861), m8, (cp 19), m8] (sp 9 16 [(cp 31), m8, m8, (cp 31)] st (sp 1 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov))), (pc 3)]))) (ssp 7 10 [(cp 29), (cp 37)] (ssp 2 6 [(cp 5)] (pi [(pc 7), (pc 13), (pc 3), (pr 6 [] (sp 9 16 [(cp 31), m8, m8, (cp 31)] (sp 1 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov)), (pc 17), (pc 3), (pc 11), (pc 5), (pc 3)]) (pi [(pr 24 [(cp 5), m8, (cp 37), m8, (pm 53), m8, (pm 613), m8, (cp 31), m8] ov), (pc 3), (pc 5), (pc 19), (pc 3), (pr 6 [] (sp 9 16 [(cp 31), m8, m8, (cp 31)] (sp 1 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) (sp 1 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov))), (pr 6 [(cp 7), (pm 271)] (sp 9 16 [(cp 31), m8, m8, (cp 31)] st (sp 1 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov))), (pc 3), (pr 8 [(pm 61), m8] (sp 9 16 [(cp 31), m8, m8, (cp 31)] st (sp 1 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov))), (pr 16 [(pm 71), (pm 109), m8, m8, (pm 461)] (sp 9 16 [(cp 829), m8, m8, (cp 31)] st (sp 1 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)))])) (ssp 2 6 [(cp 5)] (pi [(pr 16 [(pm 71), (pm 109), m8, m8, (pm 461)] ov), (pc 3), (pc 7), (pc 5), (pc 3), (pr 2 [] (sp 9 16 [(cp 31), m8, m8, (cp 31)] (sp 1 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) (sp 1 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov))), (pc 29), (pc 3), (pc 5), (pc 7)]) (pi [(pr 16 [(pm 2647), (cp 19), m8, m8, (cp 31)] ov), (pc 3), (pr 2 [] (sp 9 16 [(cp 31), m8, m8, (cp 31)] (sp 1 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov)), (pr 16 [(pm 181), m8, (cp 19), m8, (cp 13), m8] (sp 9 16 [(cp 31), m8, m8, (cp 31)] (sp 1 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov)), (pc 3), (pr 6 [(cp 7), (pm 61)] (sp 9 16 [(cp 31), m8, m8, (cp 31)] (sp 1 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) (sp 1 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov))), (pc 5), (pc 3), (pc 11), (pc 13), (pc 3)]))))⟩
        (bn 4056
          ⟨[(2, []), (22, []), (4, []), (16, []), (2, []), (6, []), (4, []), (6, [])], (pi [(pc 3), (pr 10 [] (sp 5 10 [m8, m8, (cp 19)] st (sp 7 10 [(cp 29), (cp 19)] (sp 1 6 [(cp 5)] (sp 8 16 [(cp 31), m8, m8, (cp 31)] st ov) ov) ov)))])⟩
          be
          be)
        (bn 24024
          ⟨[(4, []), (30, []), (2, []), (22, []), (16, []), (2, []), (6, []), (4, []), (6, [])], (ssp 5 10 [m8, m8, (cp 19)] (pi [(pr 2 [] (sp 8 10 [(cp 29), (cp 37)] (sp 3 6 [(cp 5)] (sp 9 16 [(cp 31), m8, m8, (cp 31)] st ov) ov) ov)), (pc 5), (pc 3), (pr 16 [] (sp 8 10 [(cp 29), (cp 37)] (sp 3 6 [(cp 5)] st (sp 9 16 [(cp 31), m8, m8, (cp 31)] st ov)) ov)), (pc 17), (pc 3), (pc 5), (pr 30 [] (sp 8 10 [(cp 29), (cp 37)] st (sp 3 6 [(cp 5)] st (sp 9 16 [(cp 31), m8, m8, (cp 31)] st ov))))]) (pi [(pc 5), (pc 3), (pr 12 [] (sp 8 10 [(cp 29), (cp 37)] (sp 3 6 [(cp 5)] st ov) ov)), (pr 40 [] (sp 8 10 [(cp 29), (cp 37)] (sp 3 6 [(cp 5)] st (sp 9 16 [(cp 31), m8, m8, (cp 31)] st ov)) ov)), (pc 3), (pc 5), (pc 7), (pc 3), (pr 16 [] (sp 8 10 [(cp 29), (cp 37)] st (sp 3 6 [(cp 5)] st ov))), (pr 10 [] (sp 8 10 [(cp 29), (cp 37)] st (sp 3 6 [(cp 5)] st (sp 9 16 [(cp 31), m8, m8, (cp 31)] st ov))))]))⟩
          be
          be))
      (bn 40408
        ⟨[(6, []), (30, []), (2, []), (22, []), (16, []), (2, []), (6, []), (4, []), (6, [])], (pi [(pc 5), (pc 7), (pc 3), (pc 13), (pr 2 [] (sp 6 10 [m8, m8, (cp 19)] st ov)), (pc 3), (pr 4 [] (sp 6 10 [m8, m8, (cp 19)] st (sp 8 10 [(cp 29), (cp 37)] (sp 3 6 [(cp 5)] st ov) ov))), (pr 6 [] (sp 6 10 [m8, m8, (cp 19)] st (sp 8 10 [(cp 29), (cp 37)] st (sp 3 6 [(cp 5)] (sp 9 16 [(cp 31), m8, m8, (cp 31)] st ov) ov)))), (pc 3)])⟩
        (bn 29656
          ⟨[(4, []), (2, []), (30, []), (4, []), (16, []), (2, []), (6, []), (4, []), (6, [])], (ssp 5 10 [m8, m8, (cp 19)] (ssp 7 10 [(pm 29), (cp 37)] (pi [(pc 7), (pr 6 [(cp 7), (cp 5)] (sp 9 16 [(cp 19), m8, m8, (pm 31)] (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov)), (pc 3), (pc 5), (pr 24 [(cp 7), (cp 19), m8, m8, (cp 13), (pm 239), m8, m8, (pm 277)] (sp 9 16 [(cp 19), m8, m8, (pm 31)] (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov))), (pc 3), (pr 2 [] (sp 9 16 [(cp 19), m8, m8, (pm 31)] st (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov))), (pc 7), (pc 3)]) (pi [(pc 5), (pr 4 [] (sp 9 16 [(cp 19), m8, m8, (pm 31)] (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov)), (pc 3), (pc 7), (pc 13), (pc 3), (pr 6 [] (sp 9 16 [(cp 19), m8, m8, (pm 31)] st (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov))), (pc 17), (pc 3)])) (ssp 7 10 [(pm 29), (cp 37)] (pi [(pc 3), (pr 4 [(cp 13)] (sp 9 16 [(cp 19), m8, m8, (pm 31)] (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov)), (pc 7), (pc 3), (pc 19), (pc 5), (pc 3), (pc 29), (pc 17), (pc 3), (pc 5)]) (ssp 8 16 [(cp 19), m8, m8, (pm 31)] (pi [(pc 3), (pc 5), (pr 2 [] (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)), (pc 3), (pr 6 [] (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)), (pc 23), (pc 3)]) (pi [(pc 3), (pr 24 [(pm 181), m8, (cp 19), m8, (pm 53), m8, (pm 647), m8, (cp 7), m8] (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)), (pc 13), (pc 3), (pr 10 [(pm 181), m8, m8, (pm 181)] (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)), (pc 5), (pc 3)]))))⟩
          be
          be)
        (bn 44504
          ⟨[(6, []), (2, []), (2, []), (22, []), (16, []), (2, []), (6, []), (4, []), (6, [])], (pi [(pr 10 [] (sp 6 10 [m8, m8, (cp 19)] (sp 8 10 [(cp 29), (cp 19)] (sp 3 6 [(cp 5)] st (sp 9 16 [(cp 31), m8, m8, (cp 31)] (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov)) ov) ov)), (pr 12 [(cp 41), m8, (cp 19), m8] (sp 6 10 [m8, m8, (cp 19)] st ov)), (pc 3)])⟩
          be
          be)))
    (bn 63320
      ⟨[(10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (22, []), (4, []), (16, []), (6, []), (4, []), (6, [])], (pi [(pc 3), (pr 30 [] (sp 9 10 [(cp 29), (cp 37)] st (sp 10 16 [(cp 19), m8, m8, (pm 31)] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov)))])⟩
      (bn 54232
        ⟨[(10, [(cp 43), (cp 37)]), (4, []), (30, []), (4, []), (16, []), (2, []), (6, []), (4, []), (6, [])], (pi [(pr 2 [] (sp 6 10 [m8, m8, (cp 19)] (sp 8 10 [(pm 29), (cp 37)] (sp 9 16 [(cp 19), m8, m8, (pm 31)] st ov) ov) ov)), (pc 3), (pr 4 [] (sp 6 10 [m8, m8, (cp 19)] st ov)), (pr 6 [] (sp 6 10 [m8, m8, (cp 19)] st ov)), (pc 3), (pr 16 [] (sp 6 10 [m8, m8, (cp 19)] st (sp 8 10 [(pm 29), (cp 37)] (sp 9 16 [(cp 19), m8, m8, (pm 31)] st ov) ov))), (pc 5)])⟩
        (bn 52696
          ⟨[(10, [(cp 43), (cp 19)]), (4, []), (2, []), (22, []), (16, []), (2, []), (6, []), (4, []), (6, [])], (pi [(pc 7), (pc 11)])⟩
          be
          be)
        (bn 58328
          ⟨[(10, [(cp 43), (cp 19)]), (4, []), (2, []), (4, []), (16, []), (2, []), (6, []), (4, []), (6, [])], (pi [(pr 12 [(cp 41), m8, (cp 19), m8] (sp 6 10 [m8, m8, (cp 19)] (sp 8 10 [(pm 29), (cp 19)] (sp 9 16 [(cp 19), m8, m8, (pm 31)] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov) ov) ov)), (pc 3), (pc 11)])⟩
          be
          be))
      (bn 64344
        ⟨[(10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (2, []), (4, []), (16, []), (6, []), (4, []), (6, [])], (pi [(pc 7), (pc 3)])⟩
        (bn 64216
          ⟨[(10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (2, []), (4, []), (2, []), (6, []), (4, []), (6, [])], (ssp 6 8 [m8, m8] (ssp 8 10 [(pm 29), (cp 37)] (ssp 4 6 [(cp 5)] (pi [(pr 16 [(pm 29), (cp 37), m8, m8, (cp 41)] ov), (pc 3), (pr 2 [] (sp 10 16 [(cp 31), m8, m8, (cp 31)] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov)), (pr 4 [] (sp 10 16 [(cp 31), m8, m8, (cp 31)] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov)), (pc 3), (pr 4 [(cp 13)] (sp 10 16 [(cp 31), m8, m8, (cp 31)] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov)), (pc 7), (pc 3), (pc 19), (pc 5), (pc 3), (pc 29)]) (pi [(pc 5), (pr 16 [(cp 31), m8, (cp 7), m8, (pm 79), m8] (sp 10 16 [(cp 31), m8, m8, (cp 31)] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov)), (pc 3), (pr 2 [] (sp 10 16 [(cp 31), m8, m8, (cp 31)] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov)), (pc 11), (pc 3), (pc 7), (pr 4 [(cp 13)] (sp 10 16 [(cp 31), m8, m8, (cp 31)] st (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov))), (pc 3), (pc 13), (pc 5), (pc 3)])) (ssp 4 6 [(cp 5)] (pi [(pc 3), (pr 16 [(pm 157), m8, m8, (pm 157), (cp 23), m8, m8] (sp 10 16 [(cp 31), m8, m8, (cp 31)] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov)), (pc 7), (pc 3), (pc 5), (pr 2 [] (sp 10 16 [(cp 31), m8, m8, (cp 31)] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov)), (pc 3), (pr 6 [] (sp 10 16 [(cp 31), m8, m8, (cp 31)] st (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov))), (pc 23), (pc 3), (pr 24 [(pm 181), m8, (cp 7), m8, (pm 53), m8, (pm 647), m8, (cp 7), m8] (sp 10 16 [(cp 31), m8, m8, (cp 31)] st (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov))), (pc 13)]) (ssp 9 16 [(cp 31), m8, m8, (cp 31)] (pi [(pc 5), (pc 3), (pc 7), (pc 31), (pc 3), (pc 5), (pr 2 [] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)), (pc 3)]) (pi [(pr 2 [] ov), (pc 3), (pr 12 [(cp 5), m8, (cp 37), m8] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)), (pc 7), (pc 3), (pr 10 [(cp 7), m8, m8, (cp 7)] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)), (pc 11), (pc 3)])))) (ssp 8 10 [(pm 29), (cp 37)] (ssp 4 6 [(cp 5)] (ssp 9 16 [(cp 31), m8, m8, (cp 31)] (pi [(pr 16 [(pm 29), (cp 37), m8, m8, (cp 13)] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)), (pc 3), (pc 29), (pc 5), (pc 3), (pc 13), (pc 23), (pc 3), (pc 5)]) (pi [(pc 3), (pc 5), (pr 6 [(cp 7), (cp 31)] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)), (pc 3), (pr 24 [(cp 5), m8, (pm 2791), m8, (pm 79), m8, (pm 103), m8, (cp 43), m8] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)), (pr 8 [(cp 7)] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)), (pc 3), (pr 2 [] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)), (pc 7)])) (ssp 9 16 [(cp 31), m8, m8, (cp 31)] (pi [(pr 24 [(pm 29), (pm 967), m8, m8, (pm 967), (pm 103), m8, m8, (cp 47)] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)), (pc 11), (pc 3), (pc 5), (pr 6 [] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)), (pc 3), (pc 19), (pr 24 [(cp 41), m8, (pm 127), m8, (pm 53), m8, (cp 17), m8, (pm 127), m8] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)), (pc 3)]) (pi [(pc 3), (pc 7), (pr 16 [(cp 7), m8, m8, (cp 7), (cp 23), m8, m8] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)), (pc 3), (pc 11), (pc 5), (pc 3), (pc 17), (pc 7), (pc 3)]))) (ssp 4 6 [(cp 5)] (ssp 9 16 [(cp 31), m8, m8, (cp 31)] (pi [(pc 7), (pc 3), (pc 5), (pc 31), (pc 3), (pr 2 [] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)), (pr 18 [(cp 13), m8, m8, (cp 13), (cp 23), m8, m8, (pm 919)] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)), (pc 3), (pc 13), (pc 19)]) (pi [(pc 13), (pc 19), (pc 3), (pr 12 [(cp 31), m8, (cp 37), m8] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)), (pc 5), (pc 3), (pc 7), (pr 16 [(cp 5), m8, (cp 7), m8, (cp 13), m8] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)), (pc 3), (pc 5), (pc 11)])) (ssp 9 16 [(cp 31), m8, m8, (cp 31)] (pi [(pr 4 [] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)), (pc 29), (pc 3), (pr 2 [] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)), (pc 5), (pc 3), (pc 11), (pr 10 [(cp 7), m8, m8, (cp 7)] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)), (pc 3), (pc 5), (pc 17)]) (pi [(pc 5), (pc 17), (pc 3), (pc 7), (pr 16 [(pm 29), (cp 7), m8, m8, (cp 31)] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)), (pc 3), (pr 2 [] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)), (pc 23), (pc 3), (pr 2 [] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)), (pc 5)])))))⟩
          be
          be)
        (bn 64728
          ⟨[(10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (2, []), (22, []), (2, []), (6, []), (4, []), (6, [])], (pi [(pr 2 [] (sp 7 8 [m8, m8] st ov))])⟩
          be
          be))))

theorem shard11_ok : checkSecondLargestShard 97 192 97 14 shard11State shard11Certs = true :=
  rfl

end UALBF.QPN.SecondLargest.SecondLargest53Cert
