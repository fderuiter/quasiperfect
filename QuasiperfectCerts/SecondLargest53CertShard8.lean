import Quasiperfect.Kernel.SecondLargestCore
/-! Auto-generated pure-kernel second-largest prime factor shard `8` (`B = 53`, 24 leaves).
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

def shard8State : ShardState :=
  { restPrimes := [13, 17, 19, 23, 29, 31, 37, 41, 43, 47],
    chosen := [11, 7, 5],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := true,
    count := 3,
    eNum := 385,
    eDen := 240,
    uNum := 3135,
    uDen := 1960,
    lNum := 56269749707632327744659,
    lDen := 35180261926797435765625,
    mask := 14,
    bit := 16 }

noncomputable def shard8Certs : BTree SecondLargestSubsetCert :=
  (bn 43258
    ⟨[(6, []), (2, []), (2, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (pi [(pc 13), (pc 3), (pr 12 [] (sp 4 8 [m8, m8] st ov)), (pc 11), (pc 3), (pr 16 [] (sp 4 8 [m8, m8] st ov)), (pc 7), (pc 3), (pr 4 [] (sp 4 8 [m8, m8] st (sp 3 6 [(cp 11)] st (sp 8 16 [(cp 31), m8, m8, (cp 31)] st (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)))))])⟩
    (bn 30394
      ⟨[(4, []), (2, []), (30, []), (22, []), (4, []), (2, []), (16, []), (2, []), (6, [])], (pi [(pr 2 [] ov), (pc 3)])⟩
      (bn 26874
        ⟨[(4, []), (2, []), (2, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (ssp 3 8 [m8, m8] (pi [(pc 3), (pr 40 [] (sp 3 6 [(cp 11)] (sp 8 16 [(cp 31), m8, m8, (cp 31)] (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov) ov)), (pc 17), (pc 3), (pc 7), (pr 12 [] (sp 3 6 [(cp 11)] st (sp 8 16 [(cp 31), m8, m8, (cp 31)] (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov))), (pc 3), (pr 4 [] (sp 3 6 [(cp 11)] st (sp 8 16 [(cp 31), m8, m8, (cp 31)] st (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov))))]) (pi [(pc 3), (pc 5), (pr 40 [] (sp 3 6 [(cp 11)] (sp 8 16 [(cp 31), m8, m8, (cp 31)] (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)) ov)), (pc 3), (pc 19), (pc 7), (pc 3), (pr 16 [(cp 43), (cp 7), m8, m8, (cp 7)] (sp 3 6 [(cp 11)] st (sp 8 16 [(cp 31), m8, m8, (cp 31)] (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov))), (pc 13), (pc 3)]))⟩
        (bn 11898
          ⟨[(2, []), (2, []), (22, []), (4, []), (6, []), (16, []), (2, []), (6, [])], (pi [(pc 5)])⟩
          (bn 7802
            ⟨[(30, []), (2, []), (22, []), (4, []), (6, []), (16, []), (2, []), (6, [])], (pi [(pr 16 [] (sp 2 6 [(cp 11)] (sp 8 16 [(cp 31), m8, m8, (cp 31)] st ov) ov)), (pr 2 [] (sp 2 6 [(cp 11)] st (sp 8 16 [(cp 31), m8, m8, (cp 31)] st ov)))])⟩
            be
            be)
          (bn 20090
            ⟨[(4, []), (2, []), (22, []), (4, []), (6, []), (16, []), (2, []), (6, [])], (pi [])⟩
            be
            be))
        (bn 28922
          ⟨[(4, []), (2, []), (30, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (pi [(pc 3), (pr 10 [] (sp 4 8 [m8, m8] st ov)), (pr 12 [(cp 41), m8, (cp 13), m8] (sp 4 8 [m8, m8] st ov))])⟩
          (bn 28346
            ⟨[(4, []), (2, []), (2, []), (22, []), (4, []), (2, []), (16, []), (2, []), (6, [])], (ssp 5 8 [m8, m8] (pi [(pc 3), (pc 5), (pr 30 [] (sp 3 6 [(cp 11)] (sp 9 16 [(cp 31), m8, m8, (cp 31)] st (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)) ov)), (pc 3), (pr 10 [] (sp 3 6 [(cp 11)] st (sp 9 16 [(cp 31), m8, m8, (cp 31)] st (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov))))]) (pi [(pc 7), (pc 3), (pr 16 [] (sp 3 6 [(cp 11)] (sp 9 16 [(cp 31), m8, m8, (cp 31)] st (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)) ov)), (pr 10 [] (sp 3 6 [(cp 11)] st ov)), (pc 3), (pc 19)]))⟩
            be
            be)
          be))
      (bn 39162
        ⟨[(6, []), (30, []), (2, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (ssp 3 8 [m8, m8] (ssp 2 6 [(cp 11)] (pi [(pc 3), (pr 2 [] (sp 8 16 [(cp 31), m8, m8, (cp 31)] st ov)), (pc 5), (pc 3)]) (pi [(pr 2 [] (sp 8 16 [(cp 31), m8, m8, (cp 31)] st ov)), (pc 7), (pc 3), (pc 13)])) (ssp 2 6 [(cp 11)] (pi [(pc 3), (pc 5), (pr 16 [(pm 29), (cp 37), m8, m8, (cp 37)] (sp 8 16 [(cp 31), m8, m8, (cp 31)] st ov)), (pc 3), (pr 2 [] (sp 8 16 [(cp 31), m8, m8, (cp 31)] st ov))]) (pi [(pc 29), (pc 17), (pc 3), (pc 5), (pr 16 [(cp 31), m8, (cp 7), m8, (pm 79), m8] (sp 8 16 [(cp 31), m8, m8, (cp 31)] st ov)), (pc 3)])))⟩
        (bn 36474
          ⟨[(6, []), (2, []), (22, []), (4, []), (6, []), (16, []), (2, []), (6, [])], (pi [])⟩
          (bn 31418
            ⟨[(4, []), (2, []), (30, []), (2, []), (4, []), (2, []), (16, []), (2, []), (6, [])], (pi [(pc 3)])⟩
            be
            be)
          be)
        (bn 42234
          ⟨[(6, []), (2, []), (22, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (ssp 3 8 [m8, m8] (pi [(pr 2 [] (sp 8 16 [(pm 31), m8, m8, (cp 11)] (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov)), (pc 3), (pc 7), (pc 11), (pc 3)]) (pi [(pr 16 [] ov), (pc 5), (pc 3), (pr 12 [] (sp 8 16 [(pm 31), m8, m8, (cp 11)] (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov))), (pr 16 [] (sp 8 16 [(pm 31), m8, m8, (cp 11)] st (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov))), (pc 3)]))⟩
          (bn 40634
            ⟨[(6, []), (30, []), (2, []), (22, []), (4, []), (2, []), (16, []), (2, []), (6, [])], (ssp 5 8 [m8, m8] (pi [(pr 6 [] ov), (pc 3), (pc 5), (pr 40 [] (sp 3 6 [(cp 11)] st ov)), (pc 3), (pc 19), (pc 7), (pc 3)]) (pi [(pr 18 [] ov), (pc 3), (pc 13), (pr 30 [] (sp 3 6 [(cp 11)] st ov)), (pc 3), (pr 2 [] (sp 3 6 [(cp 11)] st ov)), (pr 28 [] (sp 3 6 [(cp 11)] st ov)), (pc 3), (pc 7), (pc 5)]))⟩
            be
            be)
          be)))
    (bn 51450
      ⟨[(10, [(cp 43), (pm 37)]), (4, []), (2, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (pi [(pr 16 [] (sp 4 8 [m8, m8] (sp 3 6 [(cp 11)] st ov) ov)), (pc 3), (pr 30 [] (sp 4 8 [m8, m8] st ov)), (pr 2 [] (sp 4 8 [m8, m8] st ov)), (pc 3)])⟩
      (bn 46778
        ⟨[(6, []), (2, []), (30, []), (22, []), (4, []), (2, []), (16, []), (2, []), (6, [])], (pi [(pr 30 [] ov), (pr 2 [] (sp 6 8 [m8, m8] st ov))])⟩
        (bn 45306
          ⟨[(6, []), (2, []), (30, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (pi [(pr 4 [] (sp 4 8 [m8, m8] st ov)), (pr 6 [] (sp 4 8 [m8, m8] st (sp 8 16 [(pm 31), m8, m8, (cp 11)] (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov)))])⟩
          (bn 44730
            ⟨[(6, []), (2, []), (2, []), (22, []), (4, []), (2, []), (16, []), (2, []), (6, [])], (pi [(pc 3), (pc 13), (pr 2 [] (sp 6 8 [m8, m8] st ov)), (pc 3), (pr 4 [] (sp 6 8 [m8, m8] st ov)), (pr 6 [] (sp 6 8 [m8, m8] st ov)), (pc 3)])⟩
            be
            be)
          be)
        (bn 50426
          ⟨[(10, [(cp 43), (pm 37)]), (4, []), (22, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (ssp 3 8 [m8, m8] (pi [(pr 16 [] ov)]) (pi [(pr 22 [] ov), (pc 3)]))⟩
          (bn 48250
            ⟨[(6, []), (2, []), (30, []), (2, []), (22, []), (6, []), (16, []), (2, []), (6, [])], (pi [(pc 3), (pr 4 [] (sp 4 6 [(cp 11)] (sp 9 16 [(cp 31), m8, m8, (cp 31)] (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov) ov)), (pc 5), (pc 3), (pr 30 [] (sp 4 6 [(cp 11)] st (sp 9 16 [(cp 31), m8, m8, (cp 31)] (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov))), (pc 7), (pc 3), (pc 5)])⟩
            be
            be)
          be))
      (bn 56442
        ⟨[(10, [(cp 43), (cp 37)]), (4, []), (30, []), (2, []), (22, []), (6, []), (16, []), (2, []), (6, [])], (pi [(pc 11), (pc 3)])⟩
        (bn 53498
          ⟨[(10, [(cp 43), (cp 37)]), (4, []), (30, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (pi [(pr 2 [] (sp 4 8 [m8, m8] st (sp 8 16 [(pm 31), m8, m8, (cp 11)] st ov)))])⟩
          (bn 52922
            ⟨[(10, [(cp 43), (pm 37)]), (4, []), (2, []), (22, []), (4, []), (2, []), (16, []), (2, []), (6, [])], (pi [(pc 5), (pc 3), (pr 24 [(cp 11), m8, (cp 7), m8, (pm 79), m8, (pm 103), m8, (cp 7), m8] (sp 6 8 [m8, m8] st ov)), (pr 16 [] (sp 6 8 [m8, m8] st ov)), (pc 3)])⟩
            be
            be)
          be)
        (bn 62074
          ⟨[(10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (4, []), (6, []), (16, []), (2, []), (6, [])], (pi [(pc 3), (pc 7), (pr 6 [] (sp 9 16 [(pm 31), m8, m8, (cp 11)] st (sp 3 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov))), (pc 3)])⟩
          (bn 60538
            ⟨[(10, [(cp 43), (pm 37)]), (4, []), (2, []), (2, []), (22, []), (6, []), (16, []), (2, []), (6, [])], (pi [(pc 3)])⟩
            be
            be)
          be))))

theorem shard8_ok : checkSecondLargestShard 97 192 97 14 shard8State shard8Certs = true :=
  rfl

end UALBF.QPN.SecondLargest.SecondLargest53Cert
