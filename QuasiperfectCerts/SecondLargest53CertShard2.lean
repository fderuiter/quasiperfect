import Quasiperfect.Kernel.SecondLargestCore
/-! Auto-generated pure-kernel second-largest prime factor shard `2` (`B = 53`, 30 leaves).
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

def shard2State : ShardState :=
  { restPrimes := [13, 17, 19, 23, 29, 31, 37, 41, 43, 47],
    chosen := [3],
    has3 := true,
    has5 := false,
    v3Fixed4 := true,
    v7Fixed2 := false,
    count := 1,
    eNum := 3,
    eDen := 2,
    uNum := 121,
    uDen := 81,
    lNum := 121,
    lDen := 81,
    mask := 1,
    bit := 16 }

noncomputable def shard2Certs : BTree SecondLargestSubsetCert :=
  (bn 47941
    ⟨[(6, []), (2, []), (30, []), (6, [(pm 5)]), (4, []), (16, []), (6, []), (4, [])], (pi [])⟩
    (bn 30533
      ⟨[(4, []), (2, []), (30, []), (22, []), (4, []), (16, []), (6, []), (4, [])], (pi [(pc 3), (pc 5)])⟩
      (bn 13765
        ⟨[(2, []), (30, []), (22, []), (16, []), (2, []), (6, []), (4, [])], (pi [(pc 3), (pr 30 [] (sp 5 10 [m8, m8, (cp 19)] st ov))])⟩
        (bn 11717
          ⟨[(2, []), (6, [(pm 5)]), (22, []), (16, []), (2, []), (6, []), (4, [])], (pi [(pc 3), (pc 5), (pc 7), (pc 3), (pc 13)])⟩
          (bn 7621
            ⟨[(30, []), (6, [(pm 5)]), (22, []), (16, []), (2, []), (6, []), (4, [])], (ssp 4 10 [m8, m8, (cp 19)] (pi [(pc 3)]) (pi []))⟩
            be
            be)
          (bn 13253
            ⟨[(2, []), (30, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (ssp 4 10 [m8, m8, (cp 19)] (ssp 0 16 [m8, m8, (pm 487), (cp 23), m8, m8] (pi [(pc 3)]) (pi [(pr 6 [(pm 7), (pm 151)] ov)])) (ssp 0 16 [m8, m8, (pm 487), (cp 23), m8, m8] (pi [(pc 19)]) (pi [])))⟩
            be
            be))
        (bn 21445
          ⟨[(4, []), (30, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (ssp 4 10 [m8, m8, (cp 19)] (pi []) (pi []))⟩
          (bn 19909
            ⟨[(4, []), (6, [(pm 5)]), (22, []), (16, []), (2, []), (6, []), (4, [])], (pi [(pc 3), (pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov)), (pc 5), (pc 3)])⟩
            be
            be)
          (bn 25541
            ⟨[(4, []), (2, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (pi [(pc 7), (pc 3), (pc 13), (pr 16 [(cp 41), (pm 29), m3, (cp 23), (pm 79), m3] (sp 5 10 [m8, m8, (cp 19)] st ov)), (pc 3), (pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov))])⟩
            be
            be)))
      (bn 37829
        ⟨[(6, []), (30, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (pi [(pc 3), (pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov)), (pc 7), (pc 3), (pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov)), (pc 5), (pc 3), (pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov))])⟩
        (bn 31941
          ⟨[(4, []), (2, []), (30, []), (6, [(pm 5)]), (22, []), (2, []), (6, []), (4, [])], (pi [(pr 4 [] ov), (pc 3), (pr 16 [] (sp 6 8 [m8, m8] st ov))])⟩
          (bn 31557
            ⟨[(4, []), (2, []), (30, []), (6, [(pm 5)]), (4, []), (16, []), (6, []), (4, [])], (pi [(pc 3)])⟩
            be
            be)
          (bn 36293
            ⟨[(6, []), (6, [(pm 5)]), (22, []), (16, []), (2, []), (6, []), (4, [])], (pi [(pr 4 [] ov), (pc 3)])⟩
            be
            be))
        (bn 46917
          ⟨[(6, []), (2, []), (30, []), (22, []), (4, []), (16, []), (6, []), (4, [])], (pi [(pc 3)])⟩
          (bn 41925
            ⟨[(6, []), (2, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (pi [(pr 6 [] ov), (pc 3), (pc 5)])⟩
            be
            be)
          (bn 47813
            ⟨[(6, []), (2, []), (30, []), (6, [(pm 5)]), (4, []), (2, []), (6, []), (4, [])], (ssp 5 8 [m8, m8] (ssp 1 16 [m8, m8, (pm 487), (cp 23), m8, m8] (pi [(pr 24 [(pm 7), m3, m8, m8, m3, (pm 103), m8, m8, (cp 47)] ov)]) (pi [(pc 3)])) (ssp 1 16 [m8, m8, (pm 487), (cp 23), m8, m8] (pi [(pr 12 [(pm 941), m8, m3, m8] ov), (pc 3)]) (pi [(pr 4 [] (sp 5 10 [(pm 29), (pm 7)] st ov))])))⟩
            be
            be))))
    (bn 59205
      ⟨[(10, [(cp 43), (cp 19)]), (4, []), (2, []), (22, []), (4, []), (16, []), (6, []), (4, [])], (pi [(pc 7)])⟩
      (bn 55109
        ⟨[(10, [(cp 43), (cp 37)]), (4, []), (30, []), (22, []), (4, []), (16, []), (6, []), (4, [])], (pi [(pc 5)])⟩
        (bn 50117
          ⟨[(10, [(cp 43), (cp 19)]), (4, []), (4, []), (16, []), (2, []), (6, []), (4, [])], (pi [(pc 3), (pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov))])⟩
          (bn 48325
            ⟨[(6, []), (2, []), (30, []), (6, [(pm 5)]), (22, []), (2, []), (6, []), (4, [])], (pi [(pr 30 [] ov), (pr 4 [] (sp 6 8 [m8, m8] st ov))])⟩
            be
            be)
          (bn 53061
            ⟨[(10, [(cp 43), (cp 19)]), (4, []), (6, [(pm 5)]), (22, []), (4, []), (16, []), (6, []), (4, [])], (pi [(pc 3), (pc 5)])⟩
            be
            be))
        (bn 56133
          ⟨[(10, [(cp 43), (cp 37)]), (4, []), (30, []), (6, [(pm 5)]), (4, []), (16, []), (6, []), (4, [])], (pi [(pc 5)])⟩
          (bn 56005
            ⟨[(10, [(cp 43), (cp 37)]), (4, []), (30, []), (6, [(pm 5)]), (4, []), (2, []), (6, []), (4, [])], (ssp 5 8 [m8, m8] (pi [(pr 18 [] ov)]) (pi []))⟩
            be
            be)
          (bn 59077
            ⟨[(10, [(cp 43), (pm 37)]), (4, []), (2, []), (22, []), (4, []), (2, []), (6, []), (4, [])], (ssp 5 8 [m8, m8] (pi [(pc 13), (pc 3)]) (pi [(pc 13), (pc 5)]))⟩
            be
            be)))
      (bn 63365
        ⟨[(10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (22, []), (4, []), (16, []), (2, []), (4, [])], (ssp 7 10 [m8, m8, (cp 19)] (ssp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] (pi [(pc 17)]) (pi [(pc 7)])) (ssp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] (pi [(pc 3)]) (pi [(pc 3)])))⟩
        (bn 61893
          ⟨[(10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (16, []), (2, []), (6, []), (4, [])], (ssp 5 10 [m8, m8, (cp 19)] (ssp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] (pi [(pc 7)]) (pi [(pc 3)])) sov)⟩
          (bn 60101
            ⟨[(10, [(cp 43), (pm 37)]), (4, []), (2, []), (6, [(pm 5)]), (4, []), (2, []), (6, []), (4, [])], (pi [(pr 6 [] (sp 6 8 [m8, m8] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov)), (pc 3), (pr 16 [] (sp 6 8 [m8, m8] st ov)), (pc 5), (pc 3), (pr 2 [] (sp 6 8 [m8, m8] st ov))])⟩
            be
            be)
          (bn 62149
            ⟨[(10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (4, []), (2, []), (6, []), (4, [])], (pi [(pr 4 [] (sp 6 8 [m8, m8] st ov)), (pc 3)])⟩
            be
            be))
        (bn 65093
          ⟨[(10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (6, [(pm 5)]), (22, []), (4, []), (6, []), (4, [])], (pi [(pr 10 [] (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov))])⟩
          (bn 64389
            ⟨[(10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (6, [(pm 5)]), (4, []), (16, []), (2, []), (4, [])], (ssp 7 10 [m8, m8, (cp 19)] (pi [(pc 3)]) (pi [(pc 3)]))⟩
            be
            be)
          be))))

theorem shard2_ok : checkSecondLargestShard 97 192 97 14 shard2State shard2Certs = true :=
  rfl

end UALBF.QPN.SecondLargest.SecondLargest53Cert
