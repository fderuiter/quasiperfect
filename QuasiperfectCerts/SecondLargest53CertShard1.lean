import Quasiperfect.Kernel.SecondLargestCore
/-! Auto-generated pure-kernel second-largest prime factor shard `1` (`B = 53`, 25 leaves).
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

def shard1State : ShardState :=
  { restPrimes := [13, 17, 19, 23, 29, 31, 37, 41, 43, 47],
    chosen := [7, 3],
    has3 := true,
    has5 := false,
    v3Fixed4 := true,
    v7Fixed2 := false,
    count := 2,
    eNum := 21,
    eDen := 12,
    uNum := 847,
    uDen := 486,
    lNum := 338921,
    lDen := 194481,
    mask := 5,
    bit := 16 }

noncomputable def shard1Certs : BTree SecondLargestSubsetCert :=
  (bn 38421
    ⟨[(6, []), (30, []), (22, []), (4, []), (4, []), (4, [])], (pi [(pr 6 [] (sp 5 10 [(cp 29), m3] st ov))])⟩
    (bn 25877
      ⟨[(4, []), (2, []), (22, []), (16, []), (4, []), (4, [])], (ssp 4 10 [(cp 29), m3] (ssp 1 16 [m8, m8, (pm 487), (pm 23), m8, m8] (pi []) (pi [(pc 3)])) (ssp 1 16 [m8, m8, (pm 487), (pm 23), m8, m8] (pi [(pc 23)]) (pi [(pc 3)])))⟩
      (bn 19989
        ⟨[(4, []), (6, [(pm 5)]), (22, []), (4, []), (4, []), (4, [])], (pi [(pr 6 [] (sp 5 10 [(cp 29), m3] st ov)), (pc 3), (pc 5), (pr 40 [] (sp 5 10 [(cp 29), m3] st ov)), (pc 3), (pc 19), (pc 7), (pc 3), (pr 16 [(cp 43), (cp 7), m8, m8, (cp 7)] (sp 5 10 [(cp 29), m3] st ov))])⟩
        (bn 13845
          ⟨[(2, []), (30, []), (22, []), (4, []), (4, []), (4, [])], (pi [(pc 3)])⟩
          (bn 11797
            ⟨[(2, []), (6, [(pm 5)]), (22, []), (4, []), (4, []), (4, [])], (ssp 4 10 [(cp 29), m3] (ssp 0 16 [m8, m8, (pm 487), (cp 23), m8, m8] (pi [(pc 7)]) (pi [(pr 12 [(cp 41), m8, (cp 31), m8] ov)])) (ssp 0 16 [m8, m8, (pm 487), (cp 23), m8, m8] (pi [(pr 24 [(pm 397), m8, m8, (pm 109), (cp 23), m8, m8, (pm 103), (pm 191), m8, m8] (sp 4 10 [(cp 29), (cp 7)] st ov))]) (pi [])))⟩
            be
            be)
          (bn 14869
            ⟨[(2, []), (30, []), (6, [(pm 5)]), (4, []), (4, []), (4, [])], (pi [(pc 7)])⟩
            be
            be))
        (bn 23061
          ⟨[(4, []), (30, []), (6, [(pm 5)]), (4, []), (4, []), (4, [])], (pi [(pc 3)])⟩
          (bn 22037
            ⟨[(4, []), (30, []), (22, []), (4, []), (4, []), (4, [])], (pi [(pr 4 [] (sp 5 10 [(cp 29), m3] st ov))])⟩
            be
            be)
          be))
      (bn 28821
        ⟨[(4, []), (2, []), (30, []), (2, []), (4, []), (4, [])], (ssp 3 8 [m8, m8] (ssp 4 10 [(pm 29), m3] (pi [(pr 2 [] ov), (pc 5), (pc 3)]) (pi [(pc 3), (pr 2 [] (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)), (pr 28 [] (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov))])) (ssp 4 10 [(pm 29), m3] (pi [(pc 3), (pr 6 [] (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)), (pc 7), (pc 3)]) (pi [(pc 19), (pc 3), (pc 7), (pr 16 [] (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov))])))⟩
        (bn 26901
          ⟨[(4, []), (2, []), (6, [(pm 5)]), (16, []), (4, []), (4, [])], (pi [(pr 12 [(cp 41), m8, m3, m8] (sp 5 10 [(pm 29), m3] (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov)), (pc 3), (pr 2 [] (sp 5 10 [(pm 29), m3] st ov)), (pc 5), (pc 3)])⟩
          (bn 26133
            ⟨[(4, []), (2, []), (22, []), (4, []), (4, []), (4, [])], (pi [(pr 30 [] (sp 5 10 [(cp 29), m3] (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov))])⟩
            be
            be)
          be)
        (bn 36373
          ⟨[(6, []), (6, [(pm 5)]), (22, []), (4, []), (4, []), (4, [])], (pi [(pc 7), (pc 3)])⟩
          (bn 28949
            ⟨[(4, []), (2, []), (30, []), (16, []), (4, []), (4, [])], (pi [(pc 5)])⟩
            be
            be)
          be)))
    (bn 51477
      ⟨[(10, [(cp 43), (cp 19)]), (4, []), (6, [(pm 5)]), (16, []), (4, []), (4, [])], (pi [(pr 16 [] (sp 5 10 [(pm 29), m3] st ov))])⟩
      (bn 45205
        ⟨[(6, []), (2, []), (30, []), (2, []), (4, []), (4, [])], (pi [(pr 6 [(pm 5)] (sp 4 8 [m8, m8] (sp 5 10 [(pm 29), m3] (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov) ov)), (pc 3), (pc 5), (pr 16 [] (sp 4 8 [m8, m8] st ov)), (pc 3), (pr 10 [] (sp 4 8 [m8, m8] st ov)), (pr 28 [] (sp 4 8 [m8, m8] st ov)), (pc 3), (pc 7), (pc 17), (pc 3)])⟩
        (bn 42261
          ⟨[(6, []), (2, []), (22, []), (16, []), (4, []), (4, [])], (pi [(pc 3), (pc 5), (pc 7), (pc 3), (pr 16 [] (sp 5 10 [(cp 29), m3] st ov)), (pr 10 [] (sp 5 10 [(cp 29), m3] st (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov))), (pc 3)])⟩
          (bn 39189
            ⟨[(6, []), (30, []), (6, [(pm 5)]), (16, []), (4, []), (4, [])], (pi [(pc 3), (pc 5), (pc 11), (pc 3), (pr 10 [] (sp 5 10 [(pm 29), m3] st ov)), (pr 4 [] (sp 5 10 [(pm 29), m3] st ov)), (pc 3), (pc 17)])⟩
            be
            be)
          (bn 43285
            ⟨[(6, []), (2, []), (6, [(pm 5)]), (16, []), (4, []), (4, [])], (pi [(pc 5), (pc 7)])⟩
            be
            be))
        (bn 50453
          ⟨[(10, [(cp 43), (cp 19)]), (4, []), (22, []), (16, []), (4, []), (4, [])], (pi [(pc 3), (pc 7), (pc 17)])⟩
          (bn 45333
            ⟨[(6, []), (2, []), (30, []), (16, []), (4, []), (4, [])], (pi [(pc 3)])⟩
            be
            be)
          be))
      (bn 60437
        ⟨[(10, [(cp 43), (pm 37)]), (4, []), (2, []), (6, [(pm 5)]), (22, []), (4, []), (4, [])], (ssp 5 10 [(cp 29), m3] (ssp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] (pi [(pc 3)]) (pi [(pr 10 [m3] ov)])) (ssp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] (pi [(pr 8 [(cp 29)] ov), (pr 10 [(cp 31), (cp 43), m3] (sp 2 12 [m8, m3, m8] st ov))]) (pi [(pc 7), (pc 3)])))⟩
        (bn 57493
          ⟨[(10, [(cp 43), (pm 37)]), (4, []), (2, []), (2, []), (4, []), (4, [])], (pi [(pc 7), (pc 3), (pr 10 [] (sp 4 8 [m8, m8] st (sp 5 10 [(pm 29), m3] st ov)))])⟩
          (bn 53397
            ⟨[(10, [(cp 43), (cp 37)]), (4, []), (30, []), (2, []), (4, []), (4, [])], (pi [(pc 3), (pc 11), (pr 36 [] (sp 4 8 [m8, m8] st ov)), (pc 3), (pc 5), (pc 7)])⟩
            be
            be)
          be)
        (bn 63509
          ⟨[(10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (6, [(pm 5)]), (4, []), (4, [])], (pi [(pc 3)])⟩
          (bn 62485
            ⟨[(10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (22, []), (4, []), (4, [])], (pi [(pc 3)])⟩
            be
            be)
          be))))

theorem shard1_ok : checkSecondLargestShard 97 192 97 14 shard1State shard1Certs = true :=
  rfl

end UALBF.QPN.SecondLargest.SecondLargest53Cert
