import Quasiperfect.Kernel.SecondLargestCore
/-! Auto-generated pure-kernel second-largest prime factor shard `5` (`B = 53`, 21 leaves).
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

def shard5State : ShardState :=
  { restPrimes := [13, 17, 19, 23, 29, 31, 37, 41, 43, 47],
    chosen := [7, 3],
    has3 := true,
    has5 := false,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 2,
    eNum := 21,
    eDen := 12,
    uNum := 21,
    uDen := 12,
    lNum := 2232847961,
    lDen := 1275989841,
    mask := 5,
    bit := 16 }

noncomputable def shard5Certs : BTree SecondLargestSubsetCert :=
  (bn 43284
    ⟨[(6, []), (2, []), (6, [(pm 5)]), (16, []), (4, []), (12, [])], (ssp 4 10 [(pm 29), m3] (ssp 1 16 [m8, m8, (pm 487), (pm 23), m8, m8] (pi [(pc 17)]) (pi [(pr 4 [] ov), (pc 3)])) (ssp 1 16 [m8, m8, (pm 487), (pm 23), m8, m8] (pi [(pr 4 [(cp 7)] (sp 6 24 [m8, (pm 1871), m8, (pm 13), m8] st ov)), (pc 13)]) (pi [(pc 11), (pc 3)])))⟩
    (bn 27156
      ⟨[(4, []), (2, []), (6, [(pm 5)]), (4, []), (4, []), (12, [])], (pi [(pc 3)])⟩
      (bn 22036
        ⟨[(4, []), (30, []), (22, []), (4, []), (4, []), (12, [])], (pi [(pc 3), (pc 17), (pc 5), (pc 3)])⟩
        (bn 14868
          ⟨[(2, []), (30, []), (6, [(pm 5)]), (4, []), (4, []), (12, [])], (pi [(pc 5), (pc 3)])⟩
          (bn 13844
            ⟨[(2, []), (30, []), (22, []), (4, []), (4, []), (12, [])], (pi [(pc 3), (pr 30 [] (sp 5 10 [(cp 29), m3] (sp 1 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov)), (pc 7), (pc 3), (pc 5), (pc 11), (pc 3), (pr 10 [] (sp 5 10 [(cp 29), m3] st ov)), (pr 4 [] (sp 5 10 [(cp 29), m3] st ov)), (pc 3), (pc 17)])⟩
            be
            be)
          be)
        (bn 26132
          ⟨[(4, []), (2, []), (22, []), (4, []), (4, []), (12, [])], (pi [(pc 3), (pr 16 [] (sp 5 10 [(cp 29), m3] st ov))])⟩
          (bn 23060
            ⟨[(4, []), (30, []), (6, [(pm 5)]), (4, []), (4, []), (12, [])], (pi [(pc 5), (pc 11)])⟩
            be
            be)
          be))
      (bn 39444
        ⟨[(6, []), (30, []), (6, [(pm 5)]), (4, []), (4, []), (12, [])], (pi [(pc 3)])⟩
        (bn 38420
          ⟨[(6, []), (30, []), (22, []), (4, []), (4, []), (12, [])], (pi [(pc 3), (pr 30 [] (sp 5 10 [(cp 29), m3] st ov))])⟩
          (bn 28948
            ⟨[(4, []), (2, []), (30, []), (16, []), (4, []), (12, [])], (pi [(pc 3), (pr 16 [] (sp 5 10 [(pm 29), m3] st ov)), (pc 7)])⟩
            be
            be)
          be)
        (bn 42516
          ⟨[(6, []), (2, []), (22, []), (4, []), (4, []), (12, [])], (pi [(pr 4 [] ov)])⟩
          be
          be)))
    (bn 53524
      ⟨[(10, [(cp 43), (cp 37)]), (4, []), (30, []), (16, []), (4, []), (12, [])], (pi [(pc 3)])⟩
      (bn 50708
        ⟨[(10, [(cp 43), (pm 37)]), (4, []), (22, []), (4, []), (4, []), (12, [])], (pi [(pc 3)])⟩
        (bn 45332
          ⟨[(6, []), (2, []), (30, []), (16, []), (4, []), (12, [])], (pi [(pc 13)])⟩
          (bn 43540
            ⟨[(6, []), (2, []), (6, [(pm 5)]), (4, []), (4, []), (12, [])], (pi [(pc 3)])⟩
            be
            be)
          be)
        (bn 53396
          ⟨[(10, [(cp 43), (cp 37)]), (4, []), (30, []), (2, []), (4, []), (12, [])], (ssp 3 8 [m8, m8] (ssp 4 10 [(pm 29), m3] (pi [(pr 18 [(pm 13), m8, m8, (pm 13), (pm 23), m8, m8, (cp 17)] ov)]) (pi [(pr 16 [(cp 7), m8, m8, (cp 7), (pm 23), m8, m8] ov)])) (ssp 4 10 [(pm 29), m3] (pi [(pc 7), (pc 5)]) (pi [(pc 3), (pc 11)])))⟩
          (bn 51476
            ⟨[(10, [(cp 43), (cp 19)]), (4, []), (6, [(pm 5)]), (16, []), (4, []), (12, [])], (pi [(pc 19), (pc 3), (pr 2 [] (sp 5 10 [(pm 29), m3] st ov)), (pc 5), (pc 3), (pr 6 [] (sp 5 10 [(pm 29), m3] st ov)), (pr 18 [] (sp 5 10 [(pm 29), m3] st ov)), (pc 3), (pc 5), (pr 18 [] (sp 5 10 [(pm 29), m3] st ov)), (pc 3), (pc 13)])⟩
            be
            be)
          be))
      (bn 62484
        ⟨[(10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (22, []), (4, []), (12, [])], (ssp 5 10 [(cp 29), m3] (pi [(pc 7), (pc 3), (pc 5), (pr 4 [] (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)), (pc 3)]) (pi [(pc 5), (pr 24 [(cp 7), m3, m8, m8, m3, (pm 239), m8, m8, (pm 277)] (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)), (pc 3), (pr 2 [] (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov))]))⟩
        (bn 57620
          ⟨[(10, [(cp 43), (cp 19)]), (4, []), (2, []), (16, []), (4, []), (12, [])], (pi [(pr 4 [] (sp 5 10 [(pm 29), m3] st ov))])⟩
          (bn 57492
            ⟨[(10, [(cp 43), (pm 37)]), (4, []), (2, []), (2, []), (4, []), (12, [])], (ssp 3 8 [m8, m8] (pi [(pc 17), (pc 3), (pr 24 [(cp 43), (pm 37), m8, m8, (pm 31), (pm 647), m8, m8, (pm 277)] (sp 5 10 [(pm 29), m3] st ov)), (pc 5)]) (pi [(pr 28 [] ov), (pc 3), (pr 2 [] (sp 5 10 [(pm 29), m3] st ov)), (pr 16 [] (sp 5 10 [(pm 29), m3] st ov)), (pc 3)]))⟩
            be
            be)
          be)
        (bn 63508
          ⟨[(10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (6, [(pm 5)]), (4, []), (12, [])], (pi [(pr 6 [(pm 5)] ov), (pc 3), (pc 5), (pr 16 [] (sp 6 10 [(pm 29), m3] st (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)))])⟩
          be
          be))))

theorem shard5_ok : checkSecondLargestShard 97 192 97 14 shard5State shard5Certs = true :=
  rfl

end UALBF.QPN.SecondLargest.SecondLargest53Cert
