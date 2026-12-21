import Quasiperfect.Kernel.SecondLargestCore
/-! Auto-generated pure-kernel second-largest prime factor shard `7` (`B = 53`, 31 leaves).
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

def shard7State : ShardState :=
  { restPrimes := [13, 17, 19, 23, 29, 31, 37, 41, 43, 47],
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
    bit := 16 }

noncomputable def shard7Certs : BTree SecondLargestSubsetCert :=
  (bn 36292
    ⟨[(6, []), (6, [(pm 5)]), (22, []), (16, []), (2, []), (6, []), (12, [])], (pi [(pc 3), (pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov)), (pr 6 [(pm 5)] (sp 5 10 [m8, m8, (cp 19)] st ov)), (pc 3), (pc 5), (pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov)), (pc 3), (pr 10 [] (sp 5 10 [m8, m8, (cp 19)] st ov))])⟩
    (bn 21956
      ⟨[(4, []), (30, []), (22, []), (16, []), (2, []), (6, []), (12, [])], (pi [(pc 3), (pc 11)])⟩
      (bn 13764
        ⟨[(2, []), (30, []), (22, []), (16, []), (2, []), (6, []), (12, [])], (pi [(pr 2 [] ov), (pc 13), (pc 3), (pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov))])⟩
        (bn 11716
          ⟨[(2, []), (6, [(pm 5)]), (22, []), (16, []), (2, []), (6, []), (12, [])], (ssp 4 10 [m8, m8, (cp 19)] (ssp 0 16 [m8, m8, (pm 487), (pm 23), m8, m8] (pi [(pc 3)]) (pi [(pc 3)])) (ssp 0 16 [m8, m8, (pm 487), (pm 23), m8, m8] (pi [(pc 3), (pc 31), (pc 5)]) (pi [(pr 16 [(pm 5), (pm 127), m3, (pm 23), (pm 79), m3] ov), (pc 3), (pc 5)])))⟩
          (bn 7876
            ⟨[(30, []), (6, [(pm 5)]), (22, []), (4, []), (2, []), (6, []), (12, [])], (pi [(pc 3), (pr 10 [] (sp 5 8 [m8, m8] st ov))])⟩
            be
            be)
          (bn 11972
            ⟨[(2, []), (6, [(pm 5)]), (22, []), (4, []), (2, []), (6, []), (12, [])], (pi [(pc 3)])⟩
            be
            be))
        (bn 16260
          ⟨[(2, []), (30, []), (6, [(pm 5)]), (22, []), (4, []), (16, []), (2, []), (12, [])], (pi [(pc 5), (pc 3)])⟩
          (bn 14788
            ⟨[(2, []), (30, []), (6, [(pm 5)]), (16, []), (2, []), (6, []), (12, [])], (pi [(pc 11), (pc 3)])⟩
            be
            be)
          (bn 19908
            ⟨[(4, []), (6, [(pm 5)]), (22, []), (16, []), (2, []), (6, []), (12, [])], (ssp 4 10 [m8, m8, (cp 19)] (pi [(pc 5)]) (pi [(pc 3)]))⟩
            be
            be)))
      (bn 26052
        ⟨[(4, []), (2, []), (22, []), (16, []), (2, []), (6, []), (12, [])], (pi [(pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov))])⟩
        (bn 24452
          ⟨[(4, []), (30, []), (6, [(pm 5)]), (22, []), (4, []), (16, []), (2, []), (12, [])], (pi [(pr 30 [] ov), (pr 4 [] (sp 7 10 [m8, m8, (cp 19)] st ov))])⟩
          (bn 22980
            ⟨[(4, []), (30, []), (6, [(pm 5)]), (16, []), (2, []), (6, []), (12, [])], (pi [(pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov))])⟩
            be
            be)
          (bn 25540
            ⟨[(4, []), (2, []), (4, []), (16, []), (2, []), (6, []), (12, [])], (ssp 4 10 [m8, m8, (cp 19)] (ssp 1 16 [m8, m8, (pm 487), (cp 23), m8, m8] (pi [(pc 5), (pc 3)]) (pi [(pc 3), (pr 4 [] (sp 7 24 [m8, (pm 1871), m8, (cp 13), m8] st ov))])) (ssp 1 16 [m8, m8, (pm 487), (cp 23), m8, m8] (pi [(pc 23), (pc 5), (pc 3), (pc 7), (pc 59)]) (pi [(pc 3), (pr 16 [(cp 41), m8, (cp 19), m8, (pm 1093), m8] (sp 7 24 [m8, (pm 1871), m8, (cp 13), m8] (sp 3 10 [(pm 29), (cp 19)] st ov) ov)), (pc 7), (pc 3), (pc 5), (pc 19)])))⟩
            be
            be))
        (bn 31940
          ⟨[(4, []), (2, []), (30, []), (6, [(pm 5)]), (22, []), (2, []), (6, []), (12, [])], (pi [(pr 16 [] (sp 6 8 [m8, m8] (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov)), (pr 6 [(pm 5)] (sp 6 8 [m8, m8] st ov)), (pc 3), (pc 5), (pr 16 [] (sp 6 8 [m8, m8] st ov)), (pc 3), (pr 10 [] (sp 6 8 [m8, m8] st ov)), (pr 28 [] (sp 6 8 [m8, m8] st ov)), (pc 3)])⟩
          (bn 31556
            ⟨[(4, []), (2, []), (30, []), (6, [(pm 5)]), (4, []), (16, []), (6, []), (12, [])], (ssp 1 16 [m8, m8, (pm 487), (cp 23), m8, m8] (pi [(pc 3)]) (pi [(pc 17)]))⟩
            be
            be)
          (bn 32068
            ⟨[(4, []), (2, []), (30, []), (6, [(pm 5)]), (22, []), (16, []), (6, []), (12, [])], (pi [(pc 3)])⟩
            be
            be))))
    (bn 56132
      ⟨[(10, [(cp 43), (cp 37)]), (4, []), (30, []), (6, [(pm 5)]), (4, []), (16, []), (6, []), (12, [])], (pi [(pr 16 [] ov)])⟩
      (bn 47940
        ⟨[(6, []), (2, []), (30, []), (6, [(pm 5)]), (4, []), (16, []), (6, []), (12, [])], (pi [(pc 5)])⟩
        (bn 41924
          ⟨[(6, []), (2, []), (4, []), (16, []), (2, []), (6, []), (12, [])], (ssp 4 10 [m8, m8, (cp 19)] (pi [(pr 30 [] ov), (pc 3)]) (pi [(pr 10 [] (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 7 24 [m8, (pm 1871), m8, (cp 13), m8] (sp 3 10 [(pm 29), (cp 19)] st ov) ov) ov)), (pc 3)]))⟩
          (bn 38340
            ⟨[(6, []), (30, []), (22, []), (16, []), (2, []), (6, []), (12, [])], (pi [(pr 6 [] ov), (pc 3)])⟩
            be
            be)
          (bn 46916
            ⟨[(6, []), (2, []), (30, []), (22, []), (4, []), (16, []), (6, []), (12, [])], (ssp 1 16 [m8, m8, (pm 487), (cp 23), m8, m8] (pi [(pr 4 [] ov), (pc 3), (pr 4 [] (sp 8 24 [m8, (pm 1871), m8, (cp 13), m8] st (sp 5 10 [(cp 29), (cp 19)] st ov)))]) (pi [(pc 5), (pc 7), (pc 3)]))⟩
            be
            be))
        (bn 50116
          ⟨[(10, [(cp 43), (cp 19)]), (4, []), (4, []), (16, []), (2, []), (6, []), (12, [])], (pi [(pc 3), (pc 5), (pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov)), (pc 3), (pr 10 [] (sp 5 10 [m8, m8, (cp 19)] st ov)), (pr 28 [] (sp 5 10 [m8, m8, (cp 19)] st ov)), (pc 3), (pc 7), (pc 17)])⟩
          (bn 48324
            ⟨[(6, []), (2, []), (30, []), (6, [(pm 5)]), (22, []), (2, []), (6, []), (12, [])], (pi [(pc 5), (pc 3), (pr 4 [] (sp 6 8 [m8, m8] st ov)), (pr 16 [] (sp 6 8 [m8, m8] st (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)))])⟩
            be
            be)
          (bn 55108
            ⟨[(10, [(cp 43), (cp 37)]), (4, []), (30, []), (22, []), (4, []), (16, []), (6, []), (12, [])], (pi [(pc 3)])⟩
            be
            be)))
      (bn 60228
        ⟨[(10, [(cp 43), (cp 19)]), (4, []), (2, []), (6, [(pm 5)]), (4, []), (16, []), (6, []), (12, [])], (pi [(pr 6 [] ov)])⟩
        (bn 59204
          ⟨[(10, [(cp 43), (cp 19)]), (4, []), (2, []), (22, []), (4, []), (16, []), (6, []), (12, [])], (pi [(pr 16 [] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov))])⟩
          (bn 56516
            ⟨[(10, [(cp 43), (cp 37)]), (4, []), (30, []), (6, [(pm 5)]), (22, []), (2, []), (6, []), (12, [])], (pi [(pc 5), (pc 3), (pr 6 [] (sp 6 8 [m8, m8] st ov))])⟩
            be
            be)
          (bn 60100
            ⟨[(10, [(cp 43), (pm 37)]), (4, []), (2, []), (6, [(pm 5)]), (4, []), (2, []), (6, []), (12, [])], (ssp 5 8 [m8, m8] (ssp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] (pi [(pc 3), (pc 13), (pc 37), (pc 3), (pc 5), (pc 11)]) (pi [(pc 3), (pc 29), (pc 37), (pc 3), (pc 11), (pc 7), (pc 3)])) (ssp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] (ssp 7 24 [m8, (pm 1871), m8, (cp 13), m8] (ssp 4 10 [(pm 29), (pm 7)] (pi [(pc 3), (pc 11), (pc 37), (pc 3)]) (pi [(pc 17), (pc 11), (pc 3), (pc 5)])) (ssp 4 10 [(pm 29), (pm 7)] (pi [(pc 3), (pc 7), (pc 23), (pc 3)]) (pi [(pc 37), (pc 3), (pc 5), (pr 18 [m3, (cp 23), m8, m8, (cp 17)] (sp 7 36 [m3, m8, m8, m3, (pm 103), m8, m8, (pm 1381), (pm 701), m8, m8, (pm 311), m3, m8] st (sp 2 12 [m8, m3, m8] st ov)))]))) (ssp 7 24 [m8, (pm 1871), m8, (cp 13), m8] (ssp 4 10 [(pm 29), (pm 7)] (pi [(pc 13), (pc 3), (pc 43), (pc 5), (pc 3), (pr 16 [(cp 43), m8, m8, (cp 43), (pm 199), m8, m8] (sp 7 36 [m3, m8, m8, m3, (pm 103), m8, m8, (pm 1381), (pm 701), m8, m8, (pm 311), m3, m8] st (sp 2 12 [m8, m3, m8] st ov)))]) (pi [(pc 7), (pc 3), (pr 10 [(pm 7), m8, m8, (pm 7)] (sp 7 36 [m3, m8, m8, m3, (pm 103), m8, m8, (pm 1381), (pm 701), m8, m8, (pm 311), m3, m8] st ov)), (pr 12 [(cp 31), m8, m3, m8] (sp 7 36 [m3, m8, m8, m3, (pm 103), m8, m8, (pm 1381), (pm 701), m8, m8, (pm 311), m3, m8] st ov)), (pc 3), (pc 113)])) (ssp 4 10 [(pm 29), (pm 7)] (pi [(pr 6 [] ov), (pc 3), (pr 2 [] (sp 7 36 [m3, m8, m8, m3, (pm 103), m8, m8, (pm 1381), (pm 701), m8, m8, (pm 311), m3, m8] st ov)), (pc 31), (pc 3), (pr 12 [(cp 13), (cp 31), (pm 29), (cp 13), (cp 23)] (sp 7 36 [m3, m8, m8, m3, (pm 103), m8, m8, (pm 1381), (pm 701), m8, m8, (pm 311), m3, m8] st (sp 2 12 [m8, m3, m8] st ov)))]) (pi [(pc 3), (pc 7), (pc 151), (pc 3), (pc 5), (pr 4 [] (sp 7 36 [m3, m8, m8, m3, (pm 103), m8, m8, (pm 1381), (pm 701), m8, m8, (pm 311), m3, m8] st (sp 2 12 [m8, m3, m8] st ov))), (pc 3)])))))⟩
            be
            be))
        (bn 62148
          ⟨[(10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (4, []), (2, []), (6, []), (12, [])], (pi [(pc 3), (pr 4 [] (sp 6 8 [m8, m8] st ov)), (pr 16 [] (sp 6 8 [m8, m8] st ov)), (pc 3)])⟩
          (bn 60612
            ⟨[(10, [(cp 43), (pm 37)]), (4, []), (2, []), (6, [(pm 5)]), (22, []), (2, []), (6, []), (12, [])], (pi [(pc 3)])⟩
            be
            be)
          (bn 64900
            ⟨[(10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (6, [(pm 5)]), (22, []), (16, []), (2, []), (12, [])], (pi [(pc 3), (pc 5)])⟩
            be
            be)))))

theorem shard7_ok : checkSecondLargestShard 97 192 97 14 shard7State shard7Certs = true :=
  rfl

end UALBF.QPN.SecondLargest.SecondLargest53Cert
