import Quasiperfect.Kernel.SecondLargestCore
/-! Auto-generated pure-kernel second-largest prime factor shard `10` (`B = 53`, 54 leaves).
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

def shard10State : ShardState :=
  { restPrimes := [13, 17, 19, 23, 29, 31, 37, 41, 43, 47],
    chosen := [11, 7, 5],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := false,
    count := 3,
    eNum := 385,
    eDen := 240,
    uNum := 385,
    uDen := 240,
    lNum := 2765115244404879824785787,
    lDen := 1723832834413074352515625,
    mask := 14,
    bit := 16 }

noncomputable def shard10Certs : BTree SecondLargestSubsetCert :=
  (bn 40760
    ⟨[(6, []), (30, []), (2, []), (22, []), (4, []), (16, []), (16, []), (4, []), (6, [])], (pi [(pc 11), (pc 3), (pr 12 [] (sp 8 10 [(cp 29), (cp 37)] st (sp 3 6 [(cp 11)] st (sp 9 16 [(cp 31), m8, m8, (cp 31)] st ov))))])⟩
    (bn 22136
      ⟨[(4, []), (30, []), (22, []), (4, []), (6, []), (16, []), (4, []), (6, [])], (pi [(pc 3)])⟩
      (bn 13944
        ⟨[(2, []), (30, []), (22, []), (4, []), (6, []), (16, []), (4, []), (6, [])], (pi [(pr 10 [] (sp 7 10 [(cp 29), (cp 37)] st (sp 8 16 [(pm 31), m8, m8, (cp 11)] (sp 1 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov)))])⟩
        (bn 11192
          ⟨[(2, []), (2, []), (4, []), (16, []), (2, []), (16, []), (4, []), (6, [])], (pi [(pc 3), (pr 4 [(cp 19)] (sp 5 10 [m8, m8, (cp 19)] (sp 7 10 [(pm 29), (cp 19)] (sp 2 6 [(cp 11)] st (sp 8 16 [(cp 31), m8, m8, (cp 31)] (sp 1 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) (sp 1 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov))) ov) ov)), (pr 2 [] (sp 5 10 [m8, m8, (cp 19)] (sp 7 10 [(pm 29), (cp 19)] st (sp 2 6 [(cp 11)] (sp 8 16 [(cp 31), m8, m8, (cp 31)] st (sp 1 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)) ov)) ov)), (pc 3), (pc 5), (pc 13), (pc 3), (pr 12 [] (sp 5 10 [m8, m8, (cp 19)] st (sp 7 10 [(pm 29), (cp 19)] (sp 2 6 [(cp 11)] st (sp 8 16 [(cp 31), m8, m8, (cp 31)] (sp 1 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov)) ov))), (pc 11), (pc 3)])⟩
          (bn 7800
            ⟨[(30, []), (2, []), (22, []), (4, []), (6, []), (16, []), (4, []), (6, [])], (ssp 6 10 [(cp 29), (cp 37)] (ssp 1 6 [(cp 11)] (pi [(pc 5), (pc 31), (pc 3), (pr 2 [] (sp 8 16 [(cp 31), m8, m8, (cp 31)] st ov)), (pr 18 [(cp 13), m8, m8, (cp 13), (cp 23), m8, m8, (pm 919)] (sp 8 16 [(cp 31), m8, m8, (cp 31)] st ov)), (pc 3), (pc 13), (pc 19), (pc 3)]) (pi [(pc 3), (pr 2 [] (sp 8 16 [(cp 31), m8, m8, (cp 31)] st ov)), (pc 5), (pc 3), (pc 11), (pr 10 [(cp 7), m8, m8, (cp 7)] (sp 8 16 [(cp 31), m8, m8, (cp 31)] st ov)), (pc 3), (pc 5), (pc 17)])) (ssp 1 6 [(cp 11)] (pi [(pc 3), (pr 6 [] (sp 8 16 [(cp 31), m8, m8, (cp 31)] st ov)), (pr 6 [(cp 37), (cp 5)] (sp 8 16 [(cp 31), m8, m8, (cp 31)] st ov)), (pc 3), (pc 5), (pr 16 [(pm 71), (cp 37), m8, m8, (cp 31)] (sp 8 16 [(cp 31), m8, m8, (cp 31)] st ov)), (pc 3), (pc 17), (pc 11), (pc 3), (pc 29)]) (pi [(pc 3), (pr 12 [(pm 71), m8, (cp 13), m8] (sp 8 16 [(cp 31), m8, m8, (cp 31)] st ov)), (pc 5), (pc 3), (pr 10 [(pm 127), m8, m8, (pm 127)] (sp 8 16 [(cp 31), m8, m8, (cp 31)] st ov)), (pr 12 [(cp 11), m8, (cp 37), m8] (sp 8 16 [(cp 31), m8, m8, (cp 31)] st ov)), (pc 3), (pc 5), (pr 18 [(cp 7), m8, m8, (cp 7), (cp 23), m8, m8, (pm 103)] (sp 8 16 [(cp 31), m8, m8, (cp 31)] st ov)), (pc 3), (pr 16 [(cp 29), (pm 997), m8, m8, (cp 11)] (sp 8 16 [(cp 31), m8, m8, (cp 31)] st ov))])))⟩
            (bn 7096
              ⟨[(30, []), (2, []), (4, []), (16, []), (2, []), (16, []), (4, []), (6, [])], (ssp 4 10 [m8, m8, (cp 19)] (ssp 6 10 [(pm 29), (cp 37)] (pi [(pr 12 [] (sp 2 6 [(cp 11)] (sp 8 16 [(cp 31), m8, m8, (cp 31)] st ov) ov)), (pr 16 [] (sp 2 6 [(cp 11)] (sp 8 16 [(cp 31), m8, m8, (cp 31)] st ov) ov)), (pc 3), (pc 5), (pc 23), (pc 3), (pc 11), (pr 2 [] (sp 2 6 [(cp 11)] st ov)), (pc 3), (pr 6 [] (sp 2 6 [(cp 11)] st (sp 8 16 [(cp 31), m8, m8, (cp 31)] st ov))), (pc 7)]) (pi [(pc 5), (pc 3), (pc 13), (pr 12 [] (sp 2 6 [(cp 11)] (sp 8 16 [(cp 31), m8, m8, (cp 31)] st ov) ov)), (pc 3), (pc 5), (pc 17), (pc 3), (pr 16 [] (sp 2 6 [(cp 11)] st ov)), (pc 19), (pc 3), (pc 7)])) (ssp 6 10 [(pm 29), (cp 37)] (ssp 1 6 [(cp 11)] (pi [(pr 2 [] (sp 8 16 [(cp 31), m8, m8, (cp 31)] st ov)), (pc 7), (pc 3), (pc 13)]) (pi [(pc 11), (pc 3), (pc 5), (pr 4 [] (sp 8 16 [(cp 31), m8, m8, (cp 31)] st ov))])) (ssp 1 6 [(cp 11)] (pi [(pr 6 [] (sp 8 16 [(cp 31), m8, m8, (cp 31)] st ov)), (pc 17), (pc 3), (pc 11)]) (pi [(pc 19), (pc 3), (pr 6 [] (sp 8 16 [(cp 31), m8, m8, (cp 31)] st ov)), (pr 6 [(cp 7), (cp 11)] (sp 8 16 [(cp 31), m8, m8, (cp 31)] st ov)), (pc 3)]))))⟩
              be
              be)
            (bn 10168
              ⟨[(2, []), (22, []), (4, []), (16, []), (2, []), (16, []), (4, []), (6, [])], (ssp 4 10 [m8, m8, (cp 19)] (ssp 6 10 [(cp 29), (cp 19)] (pi [(pc 3), (pc 17), (pc 23), (pc 3)]) (pi [(pc 3), (pc 5), (pr 40 [] (sp 8 16 [(cp 19), m8, m8, (cp 11)] st (sp 1 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov))), (pc 3)])) (ssp 6 10 [(cp 29), (cp 19)] (pi [(pr 12 [(cp 11), m8, (cp 19), m8] ov), (pc 19), (pc 3), (pr 2 [] (sp 8 16 [(cp 19), m8, m8, (cp 11)] (sp 1 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) (sp 1 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov))), (pc 5), (pc 3)]) (pi [(pc 3), (pc 13), (pr 30 [] (sp 8 16 [(cp 19), m8, m8, (cp 11)] (sp 1 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov)), (pc 3), (pr 2 [] (sp 8 16 [(cp 19), m8, m8, (cp 11)] st (sp 1 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov))), (pr 28 [] (sp 8 16 [(cp 19), m8, m8, (cp 11)] st (sp 1 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)))])))⟩
              be
              be))
          (bn 13240
            ⟨[(2, []), (30, []), (4, []), (16, []), (2, []), (16, []), (4, []), (6, [])], (pi [(pc 3), (pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st (sp 7 10 [(pm 29), (cp 37)] (sp 8 16 [(cp 19), m8, m8, (cp 11)] (sp 1 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov) ov)))])⟩
            (bn 11896
              ⟨[(2, []), (2, []), (22, []), (4, []), (6, []), (16, []), (4, []), (6, [])], (pi [(pc 3), (pr 10 [] (sp 7 10 [(cp 29), (pm 37)] (sp 2 6 [(cp 11)] st ov) ov)), (pr 28 [] (sp 7 10 [(cp 29), (pm 37)] (sp 2 6 [(cp 11)] st (sp 8 16 [(cp 31), m8, m8, (cp 31)] st (sp 1 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov))) ov)), (pc 3), (pc 7)])⟩
              be
              be)
            be))
        (bn 19384
          ⟨[(4, []), (2, []), (4, []), (16, []), (2, []), (16, []), (4, []), (6, [])], (pi [(pc 11), (pc 3), (pr 12 [] (sp 5 10 [m8, m8, (cp 19)] st ov)), (pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov)), (pc 3), (pr 30 [] (sp 5 10 [m8, m8, (cp 19)] st (sp 7 10 [(pm 29), (cp 19)] st (sp 2 6 [(cp 11)] st (sp 8 16 [(cp 31), m8, m8, (cp 31)] st ov)))))])⟩
          (bn 16184
            ⟨[(2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (16, []), (4, []), (6, [])], (ssp 7 10 [(cp 29), (cp 37)] (pi [(pr 6 [] (sp 3 6 [(cp 11)] (sp 9 16 [(cp 31), m8, m8, (cp 31)] (sp 1 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 5 12 [(cp 29), (cp 19), (cp 11)] st ov) ov) ov) ov)), (pr 4 [(cp 19)] (sp 3 6 [(cp 11)] (sp 9 16 [(cp 31), m8, m8, (cp 31)] (sp 1 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov) ov)), (pc 3), (pr 36 [] (sp 3 6 [(cp 11)] st ov)), (pc 7), (pc 3), (pc 11)]) (pi [(pc 11), (pc 5), (pc 3), (pr 2 [] (sp 3 6 [(cp 11)] (sp 9 16 [(cp 31), m8, m8, (cp 31)] st (sp 1 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)) ov)), (pc 13), (pc 3), (pc 5), (pr 16 [] (sp 3 6 [(cp 11)] st (sp 9 16 [(cp 31), m8, m8, (cp 31)] st (sp 1 16 [m8, m8, (cp 487), (cp 23), m8, m8] st ov))))]))⟩
            (bn 14712
              ⟨[(2, []), (30, []), (2, []), (16, []), (6, []), (16, []), (4, []), (6, [])], (ssp 6 10 [(pm 29), (cp 37)] (pi [(pr 6 [] (sp 3 6 [(cp 11)] (sp 8 16 [(cp 31), m8, m8, (cp 31)] (sp 1 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov) ov)), (pr 18 [] (sp 3 6 [(cp 11)] (sp 8 16 [(cp 31), m8, m8, (cp 31)] (sp 1 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov) ov)), (pc 3), (pc 5), (pr 18 [] (sp 3 6 [(cp 11)] (sp 8 16 [(cp 31), m8, m8, (cp 31)] st (sp 1 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)) ov)), (pc 3), (pc 13), (pr 30 [] (sp 3 6 [(cp 11)] st (sp 8 16 [(cp 31), m8, m8, (cp 31)] (sp 1 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov))), (pc 3), (pr 2 [] (sp 3 6 [(cp 11)] st (sp 8 16 [(cp 31), m8, m8, (cp 31)] st (sp 1 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)))), (pr 28 [] (sp 3 6 [(cp 11)] st (sp 8 16 [(cp 31), m8, m8, (cp 31)] st (sp 1 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)))), (pc 3)]) (ssp 2 6 [(cp 11)] (pi [(pc 3), (pc 7), (pc 5), (pc 3), (pc 17), (pr 2 [] (sp 8 16 [(cp 31), m8, m8, (cp 31)] st (sp 1 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)))]) (pi [(pc 3), (pc 5), (pc 7), (pc 3), (pr 18 [] (sp 8 16 [(cp 31), m8, m8, (cp 31)] st (sp 1 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov))), (pr 12 [(cp 11), m8, (cp 19), m8] (sp 8 16 [(cp 31), m8, m8, (cp 31)] st (sp 1 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov))), (pc 3)])))⟩
              be
              be)
            (bn 18360
              ⟨[(4, []), (22, []), (4, []), (16, []), (2, []), (16, []), (4, []), (6, [])], (ssp 4 10 [m8, m8, (cp 19)] (pi [(pc 7), (pr 28 [] (sp 7 10 [(cp 29), (cp 19)] st ov)), (pc 3), (pc 5)]) (pi [(pc 3), (pr 16 [(cp 19), m8, m8, (cp 19), (cp 23), m8, m8] (sp 7 10 [(cp 29), (cp 19)] (sp 8 16 [(cp 19), m8, m8, (cp 11)] st (sp 3 12 [(cp 29), (cp 19), (cp 11)] st ov)) ov)), (pc 5), (pc 3), (pr 4 [] (sp 7 10 [(cp 29), (cp 19)] st (sp 8 16 [(cp 19), m8, m8, (cp 11)] st ov)))]))⟩
              be
              be))
          (bn 21880
            ⟨[(4, []), (30, []), (22, []), (16, []), (6, []), (16, []), (4, []), (6, [])], (ssp 6 10 [(cp 29), (cp 37)] (ssp 7 16 [(cp 19), m8, m8, (cp 11)] (pi [(pc 5)]) (pi [(pc 3)])) (ssp 7 16 [(cp 19), m8, m8, (cp 11)] (pi []) (pi [(pc 3)])))⟩
            (bn 20088
              ⟨[(4, []), (2, []), (22, []), (4, []), (6, []), (16, []), (4, []), (6, [])], (pi [(pr 36 [] ov), (pc 3), (pc 5)])⟩
              be
              be)
            be)))
      (bn 30392
        ⟨[(4, []), (2, []), (30, []), (22, []), (4, []), (2, []), (16, []), (4, []), (6, [])], (pi [(pr 2 [] (sp 6 8 [m8, m8] (sp 8 10 [(cp 29), (cp 37)] (sp 9 16 [(pm 31), m8, m8, (cp 11)] (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov) ov) ov)), (pc 3), (pc 7), (pc 5), (pc 3), (pc 11)])⟩
        (bn 27000
          ⟨[(4, []), (2, []), (2, []), (16, []), (6, []), (16, []), (4, []), (6, [])], (pi [(pr 16 [] (sp 7 10 [(pm 29), (cp 19)] (sp 3 6 [(cp 11)] (sp 8 16 [(cp 31), m8, m8, (cp 181)] (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov) ov) ov)), (pc 3), (pc 5)])⟩
          (bn 24376
            ⟨[(4, []), (30, []), (2, []), (22, []), (4, []), (16, []), (16, []), (4, []), (6, [])], (pi [(pc 7), (pc 3), (pc 5), (pr 28 [] (sp 8 10 [(cp 29), (cp 37)] st ov)), (pc 3), (pr 16 [(cp 19), (cp 11), (pm 197), (cp 19), (cp 23), (pm 53), (cp 19)] (sp 8 10 [(cp 29), (cp 37)] st (sp 3 6 [(cp 11)] st (sp 9 16 [(cp 31), m8, m8, (cp 31)] st ov))))])⟩
            (bn 22904
              ⟨[(4, []), (30, []), (2, []), (16, []), (6, []), (16, []), (4, []), (6, [])], (pi [(pc 5), (pc 3), (pr 4 [] (sp 7 10 [(pm 29), (cp 37)] (sp 3 6 [(cp 11)] st ov) ov)), (pc 19), (pc 3), (pc 5), (pr 6 [(cp 11)] (sp 7 10 [(pm 29), (cp 37)] st (sp 3 6 [(cp 11)] st ov))), (pc 3)])⟩
              be
              be)
            (bn 25976
              ⟨[(4, []), (2, []), (22, []), (16, []), (6, []), (16, []), (4, []), (6, [])], (pi [(pr 16 [] (sp 7 10 [(cp 29), (cp 19)] (sp 8 16 [(cp 19), m8, m8, (cp 11)] (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov) ov)), (pc 3), (pr 24 [(cp 43), (cp 7), m8, m8, (cp 11), (pm 103), m8, m8, (pm 1381)] (sp 7 10 [(cp 29), (cp 19)] st ov)), (pc 11), (pc 3)])⟩
              be
              be))
          (bn 28920
            ⟨[(4, []), (2, []), (30, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (pi [(pc 13), (pr 2 [] (sp 4 8 [m8, m8] (sp 7 10 [(pm 29), (cp 37)] st ov) ov)), (pc 3), (pr 4 [] (sp 4 8 [m8, m8] st ov)), (pr 6 [] (sp 4 8 [m8, m8] st ov)), (pc 3), (pr 16 [] (sp 4 8 [m8, m8] st (sp 7 10 [(pm 29), (cp 37)] st ov))), (pc 5)])⟩
            (bn 28472
              ⟨[(4, []), (2, []), (2, []), (22, []), (4, []), (16, []), (16, []), (4, []), (6, [])], (pi [(pr 2 [] (sp 8 10 [(cp 29), (cp 19)] (sp 3 6 [(cp 11)] st (sp 9 16 [(cp 31), m8, m8, (cp 31)] (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov)) ov)), (pc 13)])⟩
              be
              be)
            be))
        (bn 36472
          ⟨[(6, []), (2, []), (22, []), (4, []), (6, []), (16, []), (4, []), (6, [])], (pi [(pr 6 [] (sp 7 10 [(cp 29), (pm 37)] (sp 2 6 [(cp 11)] st ov) ov))])⟩
          (bn 34744
            ⟨[(6, []), (22, []), (4, []), (16, []), (2, []), (16, []), (4, []), (6, [])], (pi [(pr 30 [] ov), (pr 2 [] (sp 5 10 [m8, m8, (cp 19)] (sp 7 10 [(cp 29), (cp 19)] st ov) ov)), (pc 3), (pc 7), (pc 5), (pc 3)])⟩
            (bn 31416
              ⟨[(4, []), (2, []), (30, []), (2, []), (4, []), (2, []), (16, []), (4, []), (6, [])], (pi [(pr 10 [] (sp 6 8 [m8, m8] (sp 8 10 [(pm 29), (cp 37)] (sp 4 6 [(cp 11)] st (sp 9 16 [(cp 31), m8, m8, (cp 31)] st (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov))) ov) ov)), (pr 12 [(cp 41), m8, (pm 13), m8] (sp 6 8 [m8, m8] st ov)), (pc 3)])⟩
              be
              be)
            (bn 35768
              ⟨[(6, []), (2, []), (4, []), (16, []), (2, []), (16, []), (4, []), (6, [])], (pi [(pc 3), (pr 10 [] (sp 5 10 [m8, m8, (cp 19)] (sp 7 10 [(pm 29), (cp 19)] st (sp 2 6 [(cp 11)] st ov)) ov)), (pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov)), (pc 3)])⟩
              be
              be))
          (bn 39288
            ⟨[(6, []), (30, []), (2, []), (16, []), (6, []), (16, []), (4, []), (6, [])], (pi [(pc 3), (pc 11), (pr 36 [] (sp 7 10 [(pm 29), (cp 37)] st (sp 3 6 [(cp 11)] st (sp 8 16 [(cp 31), m8, m8, (cp 31)] st ov))))])⟩
            (bn 38264
              ⟨[(6, []), (30, []), (22, []), (16, []), (6, []), (16, []), (4, []), (6, [])], (pi [(pc 3), (pr 10 [] (sp 7 10 [(cp 29), (cp 37)] (sp 8 16 [(cp 19), m8, m8, (cp 11)] st ov) ov)), (pc 13), (pc 3), (pc 11), (pr 2 [] (sp 7 10 [(cp 29), (cp 37)] st (sp 8 22 [(cp 19), m8, m8, (cp 11), (cp 409), m8, m8] st ov)))])⟩
              be
              be)
            be))))
    (bn 53048
      ⟨[(10, [(cp 43), (cp 19)]), (4, []), (2, []), (22, []), (4, []), (16, []), (16, []), (4, []), (6, [])], (pi [(pr 6 [] ov)])⟩
      (bn 46776
        ⟨[(6, []), (2, []), (30, []), (22, []), (4, []), (2, []), (16, []), (4, []), (6, [])], (pi [(pc 3), (pc 11), (pc 5), (pc 3)])⟩
        (bn 44728
          ⟨[(6, []), (2, []), (2, []), (22, []), (4, []), (2, []), (16, []), (4, []), (6, [])], (ssp 5 8 [m8, m8] (ssp 7 10 [(cp 29), (pm 37)] (pi [(pc 3), (pr 12 [(cp 11), m8, (pm 631), m8] (sp 3 6 [(cp 11)] (sp 9 16 [(cp 31), m8, m8, (cp 31)] (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov) ov)), (pc 19), (pc 3), (pr 2 [] (sp 3 6 [(cp 11)] (sp 9 16 [(cp 31), m8, m8, (cp 31)] st (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)) ov)), (pc 5), (pc 3), (pr 6 [] (sp 3 6 [(cp 11)] st (sp 9 16 [(cp 31), m8, m8, (cp 31)] (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov))), (pr 18 [] (sp 3 6 [(cp 11)] st (sp 9 16 [(cp 31), m8, m8, (cp 31)] (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov))), (pc 3), (pc 5)]) (pi [(pr 18 [] (sp 3 6 [(cp 11)] (sp 9 16 [(cp 31), m8, m8, (cp 31)] (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov) ov)), (pc 3), (pc 13), (pr 30 [] (sp 3 6 [(cp 11)] (sp 9 16 [(cp 31), m8, m8, (cp 31)] st (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)) ov)), (pc 3), (pr 2 [] (sp 3 6 [(cp 11)] st ov)), (pr 28 [] (sp 3 6 [(cp 11)] st (sp 9 16 [(cp 31), m8, m8, (cp 31)] (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov))), (pc 3), (pc 7), (pc 5), (pc 3), (pc 17)])) (ssp 7 10 [(cp 29), (pm 37)] (ssp 2 6 [(cp 11)] (pi [(pc 5), (pc 23), (pc 3), (pc 11), (pr 2 [] (sp 9 16 [(cp 31), m8, m8, (cp 31)] st (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov))), (pc 3)]) (pi [(pc 7), (pc 3), (pr 28 [] (sp 9 16 [(cp 31), m8, m8, (cp 31)] (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov)), (pc 5), (pc 3), (pc 13), (pr 12 [] (sp 9 16 [(cp 31), m8, m8, (cp 31)] st (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)))])) (ssp 2 6 [(cp 11)] (pi [(pr 12 [] ov), (pc 3), (pc 5), (pc 17), (pc 3), (pr 16 [] (sp 9 16 [(cp 31), m8, m8, (cp 31)] st (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov))), (pc 19)]) (pi [(pc 7), (pr 16 [] (sp 9 16 [(cp 31), m8, m8, (cp 31)] (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov)), (pc 3), (pc 23), (pc 5), (pc 3), (pr 16 [(cp 11), (cp 29), (pm 37), (cp 23), (pm 79), (cp 11)] (sp 9 16 [(cp 31), m8, m8, (cp 31)] st (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov))), (pc 7)]))))⟩
          (bn 43256
            ⟨[(6, []), (2, []), (2, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (ssp 3 8 [m8, m8] (ssp 6 10 [(pm 29), (pm 37)] (ssp 2 6 [(cp 11)] (pi [(pr 8 [(pm 61), m8] (sp 8 16 [(cp 31), m8, m8, (cp 31)] (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov)), (pr 16 [(pm 71), (pm 109), m8, m8, (cp 11)] (sp 8 16 [(cp 829), m8, m8, (cp 31)] (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov)), (pc 3), (pc 7), (pc 5), (pc 3), (pr 2 [] (sp 8 16 [(cp 31), m8, m8, (cp 31)] st (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov))), (pc 29), (pc 3), (pc 5)]) (pi [(pc 3), (pc 23), (pr 16 [(pm 2647), (pm 541), m8, m8, (cp 31)] (sp 8 16 [(cp 31), m8, m8, (cp 31)] (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov)), (pc 3), (pr 2 [] (sp 8 16 [(cp 31), m8, m8, (cp 31)] (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov)), (pr 8 [(pm 181), m8] (sp 8 16 [(cp 31), m8, m8, (cp 31)] (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov)), (pc 3), (pr 6 [(cp 7), (cp 11)] (sp 8 16 [(cp 31), m8, m8, (cp 31)] st (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov))), (pc 5), (pc 3), (pc 11)])) (ssp 2 6 [(cp 11)] (pi [(pc 11), (pc 13), (pc 3), (pc 5), (pr 16 [(pm 29), (cp 7), m8, m8, (cp 41)] (sp 8 16 [(cp 31), m8, m8, (cp 31)] (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov)), (pc 3), (pr 2 [] (sp 8 16 [(cp 31), m8, m8, (cp 31)] st (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov))), (pr 8 [(cp 11), m8] (sp 8 16 [(cp 31), m8, m8, (cp 31)] st (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov))), (pc 3), (pr 4 [(cp 13)] (sp 8 16 [(cp 31), m8, m8, (cp 31)] st (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov))), (pc 7)]) (pi [(pc 5), (pc 3), (pc 29), (pc 17), (pc 3), (pc 5), (pr 16 [(cp 31), m8, (cp 7), m8, (pm 79), m8] (sp 8 16 [(cp 31), m8, m8, (cp 31)] st (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov))), (pc 3), (pr 2 [] (sp 8 16 [(cp 31), m8, m8, (cp 31)] st (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov))), (pc 11), (pc 3), (pc 7)]))) (ssp 6 10 [(pm 29), (pm 37)] (ssp 2 6 [(cp 11)] (ssp 7 16 [(cp 31), m8, m8, (cp 31)] (pi [(pc 3), (pc 5), (pr 6 [] (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)), (pc 3), (pc 7), (pc 17), (pc 3), (pc 19)]) (pi [(pc 19), (pr 10 [(pm 37), m8, m8, (pm 37)] (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)), (pc 3), (pr 6 [] (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)), (pc 5), (pc 3), (pr 12 [(pm 71), m8, (cp 7), m8] (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)), (pr 8 [(pm 197)] (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov))])) (ssp 7 16 [(cp 31), m8, m8, (cp 31)] (pi [(pc 13), (pc 3), (pr 10 [(cp 7), (cp 31), (pm 29), (cp 7)] (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)), (pr 16 [(cp 7), m8, m8, (cp 7), (pm 991), m8, m8] (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)), (pc 3), (pc 17), (pr 2 [] (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)), (pc 3), (pc 7)]) (pi [(pc 3), (pc 7), (pc 5), (pc 3), (pr 10 [(cp 13), m8, m8, (cp 13)] (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)), (pr 8 [(cp 5), m8] (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)), (pc 3), (pc 5), (pc 7)]))) (ssp 2 6 [(cp 11)] (ssp 7 16 [(cp 31), m8, m8, (cp 31)] (pi [(pc 5), (pc 7), (pc 3), (pr 6 [] (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)), (pr 2 [] (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)), (pc 3), (pc 11), (pr 16 [(pm 29), (cp 13), m8, m8, (cp 13)] (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)), (pc 3)]) (pi [(pc 3), (pc 29), (pc 5), (pc 3), (pc 13), (pc 23), (pc 3), (pc 5), (pr 6 [(cp 7), (cp 31)] (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov))])) (ssp 7 16 [(cp 31), m8, m8, (cp 31)] (pi [(pc 3), (pr 2 [] (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)), (pc 7), (pc 3), (pr 6 [(cp 7), (cp 41)] (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)), (pc 5), (pc 3), (pr 24 [(pm 29), (pm 967), m8, m8, (cp 11), (pm 103), m8, m8, (cp 47)] (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)), (pc 11)]) (pi [(pr 24 [(pm 29), (pm 967), m8, m8, (cp 11), (pm 103), m8, m8, (cp 47)] ov), (pc 11), (pc 3), (pc 5), (pr 6 [] (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)), (pc 3), (pc 19), (pr 24 [(cp 41), m8, (pm 127), m8, (pm 53), m8, (cp 17), m8, (pm 127), m8] (sp 2 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)), (pc 3), (pc 7)])))))⟩
            (bn 42360
              ⟨[(6, []), (2, []), (22, []), (16, []), (6, []), (16, []), (4, []), (6, [])], (pi [(pr 12 [] ov), (pr 16 [] (sp 7 10 [(cp 29), (cp 19)] st ov))])⟩
              be
              be)
            (bn 43384
              ⟨[(6, []), (2, []), (2, []), (16, []), (6, []), (16, []), (4, []), (6, [])], (pi [(pc 7)])⟩
              be
              be))
          (bn 45304
            ⟨[(6, []), (2, []), (30, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (pi [(pc 3), (pc 5), (pr 16 [] (sp 4 8 [m8, m8] st ov)), (pc 3)])⟩
            (bn 44856
              ⟨[(6, []), (2, []), (2, []), (22, []), (4, []), (16, []), (16, []), (4, []), (6, [])], (pi [(pc 5)])⟩
              be
              be)
            be))
        (bn 51448
          ⟨[(10, [(cp 43), (pm 37)]), (4, []), (2, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (ssp 3 8 [m8, m8] (pi [(pc 5), (pc 7), (pc 3), (pr 16 [] (sp 7 10 [(pm 29), (pm 37)] (sp 3 6 [(cp 11)] st (sp 8 16 [(cp 31), m8, m8, (cp 31)] st ov)) ov)), (pr 10 [] (sp 7 10 [(pm 29), (pm 37)] (sp 3 6 [(cp 11)] st (sp 8 16 [(cp 31), m8, m8, (cp 31)] st ov)) ov)), (pc 3), (pc 19), (pr 4 [] (sp 7 10 [(pm 29), (pm 37)] st (sp 3 6 [(cp 11)] st ov))), (pc 3), (pr 24 [(cp 11), m8, (cp 7), m8, (cp 13), m8, (cp 17), m8, (cp 43), m8] (sp 7 10 [(pm 29), (pm 37)] st (sp 3 6 [(cp 11)] st (sp 8 16 [(cp 31), m8, m8, (cp 31)] st ov))))]) (pi [(pc 3), (pr 36 [] (sp 7 10 [(pm 29), (pm 37)] (sp 3 6 [(cp 11)] (sp 8 16 [(cp 31), m8, m8, (cp 31)] st ov) ov) ov)), (pc 7), (pc 3), (pc 11), (pc 5), (pc 3), (pr 4 [(cp 43)] (sp 7 10 [(pm 29), (pm 37)] st (sp 3 6 [(cp 11)] (sp 8 16 [(cp 31), m8, m8, (cp 31)] st ov) ov))), (pc 13), (pc 3), (pc 5), (pr 16 [] (sp 7 10 [(pm 29), (pm 37)] st (sp 3 6 [(cp 11)] st (sp 8 16 [(cp 31), m8, m8, (cp 31)] st ov))))]))⟩
          (bn 50424
            ⟨[(10, [(cp 43), (pm 37)]), (4, []), (22, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (ssp 3 8 [m8, m8] (ssp 6 10 [(cp 29), (pm 37)] (ssp 7 16 [(pm 31), m8, m8, (cp 11)] (ssp 4 36 [(pm 61), m8, m8, (pm 61), (pm 103), m8, m8, (pm 1381), (pm 701), m8, m8, (pm 311), (pm 23), m8] (pi [(pc 13), (pc 3), (pc 7), (pc 167), (pc 3), (pr 4 [] (sp 2 12 [m8, (pm 181), m8] st ov))]) (pi [(pc 23), (pr 2 [] (sp 2 12 [m8, (pm 181), m8] st ov)), (pc 3), (pc 67), (pc 29), (pc 3), (pr 2 [] (sp 2 12 [m8, (pm 181), m8] st ov))])) (ssp 4 36 [(pm 61), m8, m8, (pm 61), (pm 103), m8, m8, (pm 1381), (pm 701), m8, m8, (pm 311), (pm 23), m8] (ssp 1 12 [m8, (pm 181), m8] (pi []) (pi [])) (ssp 1 12 [m8, (pm 181), m8] (pi [(pc 97)]) (pi [])))) sov) sov)⟩
            (bn 47800
              ⟨[(6, []), (2, []), (30, []), (2, []), (4, []), (2, []), (16, []), (4, []), (6, [])], (pi [(pr 4 [] (sp 6 8 [m8, m8] (sp 8 10 [(pm 29), (cp 37)] (sp 4 6 [(cp 11)] (sp 9 16 [(cp 31), m8, m8, (cp 31)] (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)) ov) ov) ov)), (pr 6 [] (sp 6 8 [m8, m8] st ov))])⟩
              be
              be)
            (bn 50552
              ⟨[(10, [(cp 43), (cp 19)]), (4, []), (22, []), (16, []), (6, []), (16, []), (4, []), (6, [])], (pi [(pr 16 [] ov), (pc 3)])⟩
              be
              be))
          (bn 52920
            ⟨[(10, [(cp 43), (pm 37)]), (4, []), (2, []), (22, []), (4, []), (2, []), (16, []), (4, []), (6, [])], (ssp 5 8 [m8, m8] (pi [(pc 3), (pr 2 [] (sp 8 10 [(cp 29), (pm 37)] (sp 3 6 [(cp 11)] st ov) ov)), (pc 5), (pc 3), (pr 4 [] (sp 8 10 [(cp 29), (pm 37)] st (sp 3 6 [(cp 11)] (sp 9 16 [(cp 31), m8, m8, (cp 31)] st ov) ov))), (pc 19), (pc 3)]) (pi [(pc 13), (pr 12 [(cp 11), m8, (pm 37), m8] (sp 8 10 [(cp 29), (pm 37)] (sp 3 6 [(cp 11)] (sp 9 16 [(cp 31), m8, m8, (cp 31)] st ov) ov) ov)), (pc 3), (pr 2 [] (sp 8 10 [(cp 29), (pm 37)] (sp 3 6 [(cp 11)] st (sp 9 16 [(cp 31), m8, m8, (cp 31)] st ov)) ov)), (pc 5), (pc 3), (pr 16 [] (sp 8 10 [(cp 29), (pm 37)] st (sp 3 6 [(cp 11)] st ov))), (pc 17)]))⟩
            (bn 51576
              ⟨[(10, [(cp 43), (cp 19)]), (4, []), (2, []), (16, []), (6, []), (16, []), (4, []), (6, [])], (pi [(pc 5)])⟩
              be
              be)
            be)))
      (bn 58808
        ⟨[(10, [(cp 43), (cp 19)]), (4, []), (2, []), (22, []), (16, []), (2, []), (16, []), (4, []), (6, [])], (ssp 5 10 [m8, m8, (cp 19)] (ssp 7 10 [(cp 29), (cp 19)] (pi [(pr 24 [(cp 7), (cp 19), m8, m8, (cp 11), (pm 239), m8, m8, (pm 277)] ov), (pc 3), (pr 2 [] (sp 9 16 [(cp 19), m8, m8, (cp 11)] (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov)), (pc 7), (pc 3), (pc 13), (pr 10 [(pm 31), m8, m8, (cp 19)] (sp 9 16 [(cp 19), m8, m8, (cp 11)] st (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov))), (pc 3), (pr 6 [] (sp 9 16 [(cp 19), m8, m8, (cp 11)] st (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)))]) (pi [(pc 13), (pc 3), (pr 6 [] (sp 9 16 [(cp 19), m8, m8, (cp 11)] (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov)), (pc 17), (pc 3), (pc 11), (pc 5), (pc 3), (pr 16 [(cp 19), m8, m8, (cp 19), (pm 23), m8, m8] (sp 9 16 [(cp 19), m8, m8, (cp 11)] st (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)))])) (ssp 7 10 [(cp 29), (cp 19)] (pi [(pc 5), (pc 3), (pc 29), (pc 17), (pc 3), (pc 5), (pr 16 [(cp 11), m8, (cp 7), m8, (pm 79), m8] (sp 9 16 [(cp 19), m8, m8, (cp 11)] (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov))), (pc 3), (pr 2 [] (sp 9 16 [(cp 19), m8, m8, (cp 11)] st (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov))), (pc 11), (pc 3), (pc 7)]) (ssp 8 16 [(cp 19), m8, m8, (cp 11)] (pi [(pr 24 [(pm 181), m8, (cp 19), m8, (pm 53), m8, (pm 647), m8, (cp 7), m8] (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)), (pc 13), (pc 3), (pr 10 [(pm 181), m8, m8, (pm 181)] (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)), (pc 5), (pc 3), (pc 7)]) (pi [(pc 3), (pc 7), (pc 31), (pc 3), (pc 5), (pr 2 [] (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)), (pc 3), (pr 12 [(cp 11), m8, (pm 13), m8] (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov))]))))⟩
        (bn 55992
          ⟨[(10, [(cp 43), (cp 37)]), (4, []), (30, []), (2, []), (4, []), (2, []), (16, []), (4, []), (6, [])], (pi [(pr 2 [] (sp 6 8 [m8, m8] st ov))])⟩
          (bn 54968
            ⟨[(10, [(cp 43), (cp 37)]), (4, []), (30, []), (22, []), (4, []), (2, []), (16, []), (4, []), (6, [])], (pi [(pc 3), (pc 5)])⟩
            (bn 53496
              ⟨[(10, [(cp 43), (cp 37)]), (4, []), (30, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (pi [(pr 16 [] (sp 4 8 [m8, m8] (sp 7 10 [(pm 29), (cp 37)] st ov) ov)), (pc 7)])⟩
              be
              be)
            (bn 55736
              ⟨[(10, [(cp 43), (cp 37)]), (4, []), (30, []), (2, []), (16, []), (2, []), (16, []), (4, []), (6, [])], (ssp 5 10 [m8, m8, (cp 19)] (ssp 7 10 [(pm 29), (cp 37)] (ssp 3 6 [(cp 11)] (pi [(pc 3), (pc 29), (pc 5), (pc 3), (pc 13), (pc 23), (pc 3), (pc 5)]) (pi [(pc 11), (pc 3), (pc 5), (pr 6 [] (sp 9 16 [(cp 31), m8, m8, (cp 31)] st ov)), (pc 3), (pc 19), (pr 4 [] (sp 9 16 [(cp 31), m8, m8, (cp 31)] st ov)), (pc 3)])) (ssp 3 6 [(cp 11)] (pi [(pc 3), (pc 5), (pc 31), (pc 3), (pr 12 [(cp 19), (cp 31), (pm 29), (cp 19), (pm 463)] (sp 9 16 [(cp 31), m8, m8, (cp 31)] st ov)), (pr 18 [(pm 13), m8, m8, (pm 13), (pm 23), m8, m8, (pm 919)] (sp 9 16 [(cp 31), m8, m8, (cp 31)] st ov)), (pc 3), (pc 13), (pc 19)]) (pi [(pc 29), (pc 3), (pr 2 [] (sp 9 16 [(cp 31), m8, m8, (cp 31)] st ov)), (pc 5), (pc 3), (pc 11), (pr 10 [(cp 7), m8, m8, (cp 19)] (sp 9 16 [(cp 31), m8, m8, (cp 31)] st ov)), (pc 3), (pc 5)]))) (ssp 7 10 [(pm 29), (cp 37)] (ssp 3 6 [(cp 11)] (ssp 8 16 [(cp 31), m8, m8, (cp 31)] (pi [(pr 6 [(cp 7), (cp 11)] ov)]) (pi [])) (ssp 8 16 [(cp 31), m8, m8, (cp 31)] (pi [(pr 10 [(pm 13), m8, m8, (pm 13)] ov)]) (pi []))) (ssp 3 6 [(cp 11)] (ssp 8 16 [(cp 31), m8, m8, (cp 31)] (pi [(pr 10 [(cp 19), m8, m8, (cp 37)] ov)]) (pi [(pc 37)])) (ssp 8 16 [(cp 31), m8, m8, (cp 31)] (pi [(pr 2 [] ov)]) (pi [(pc 3)])))))⟩
              be
              be))
          (bn 57592
            ⟨[(10, [(cp 43), (pm 37)]), (4, []), (2, []), (2, []), (6, []), (16, []), (4, []), (6, [])], (pi [(pr 2 [] (sp 4 8 [m8, m8] (sp 7 10 [(pm 29), (pm 37)] st (sp 8 16 [(pm 31), m8, m8, (cp 11)] (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] st (sp 0 8 [m8, m8] st ov)) (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov))) ov)), (pc 3)])⟩
            (bn 56440
              ⟨[(10, [(cp 43), (cp 37)]), (4, []), (30, []), (2, []), (22, []), (6, []), (16, []), (4, []), (6, [])], (ssp 7 10 [(cp 29), (cp 37)] (ssp 3 6 [(cp 11)] (ssp 8 16 [(cp 31), m8, m8, (cp 31)] (pi [(pc 3)]) (pi [(pc 7)])) (ssp 8 16 [(cp 31), m8, m8, (cp 31)] (pi [(pc 7)]) (pi [(pc 3)]))) (ssp 3 6 [(cp 11)] (ssp 8 16 [(cp 31), m8, m8, (cp 31)] (pi [(pc 5)]) (pi [])) (ssp 8 16 [(cp 31), m8, m8, (cp 31)] (pi [(pr 24 [(pm 1093), (pm 151), m8, m8, (cp 5), (pm 613), m8, m8, (cp 47)] (sp 6 36 [(pm 61), m8, m8, (pm 61), (pm 103), m8, m8, (pm 1381), (pm 701), m8, m8, (pm 311), (pm 23), m8] (sp 2 12 [m8, (pm 181), m8] st ov) ov))]) (pi [(pc 3)]))))⟩
              be
              be)
            be))
        (bn 61880
          ⟨[(10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (16, []), (2, []), (16, []), (4, []), (6, [])], (pi [(pc 3), (pr 10 [] (sp 6 10 [m8, m8, (cp 19)] st ov)), (pc 5)])⟩
          (bn 60536
            ⟨[(10, [(cp 43), (pm 37)]), (4, []), (2, []), (2, []), (22, []), (6, []), (16, []), (4, []), (6, [])], (pi [(pc 3), (pc 5), (pr 16 [(cp 43), m8, m8, (cp 43), (pm 463), m8, m8] (sp 8 10 [(cp 29), (pm 37)] (sp 4 6 [(cp 11)] st (sp 9 16 [(cp 31), m8, m8, (cp 31)] (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov)) ov)), (pc 3), (pc 11), (pc 7), (pc 3)])⟩
            (bn 59832
              ⟨[(10, [(cp 43), (cp 19)]), (4, []), (2, []), (2, []), (16, []), (2, []), (16, []), (4, []), (6, [])], (ssp 5 10 [m8, m8, (cp 19)] (pi [(pc 5), (pr 16 [] (sp 8 10 [(pm 29), (cp 19)] (sp 4 6 [(cp 11)] st (sp 9 16 [(cp 31), m8, m8, (cp 31)] (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov)) ov)), (pc 3), (pr 10 [] (sp 8 10 [(pm 29), (cp 19)] st (sp 4 6 [(cp 11)] st ov))), (pr 28 [] (sp 8 10 [(pm 29), (cp 19)] st (sp 4 6 [(cp 11)] st (sp 9 16 [(cp 31), m8, m8, (cp 31)] st (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)))))]) (pi [(pc 3), (pr 24 [(cp 43), (pm 37), m8, m8, (cp 31), (pm 647), m8, m8, (pm 277)] (sp 8 10 [(pm 29), (cp 19)] (sp 4 6 [(cp 11)] st ov) ov)), (pc 5), (pc 3), (pc 13)]))⟩
              be
              be)
            be)
          (bn 64824
            ⟨[(10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (2, []), (22, []), (16, []), (16, []), (4, []), (6, [])], (ssp 8 10 [(cp 29), (cp 37)] (ssp 4 6 [(cp 11)] (pi [(pr 2 [] (sp 10 16 [(cp 31), m8, m8, (cp 31)] (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov)), (pc 3), (pc 5), (pc 7), (pc 3), (pr 18 [] (sp 10 16 [(cp 31), m8, m8, (cp 31)] st (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov)))]) (pi [(pc 3), (pr 2 [] (sp 10 16 [(cp 31), m8, m8, (cp 31)] (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov)), (pc 11), (pc 3), (pr 16 [] (sp 10 16 [(cp 31), m8, m8, (cp 31)] st (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov))), (pc 5)])) (ssp 4 6 [(cp 11)] (pi [(pc 5), (pc 3), (pr 12 [] (sp 10 16 [(cp 31), m8, m8, (cp 31)] (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov)), (pr 16 [] (sp 10 16 [(cp 31), m8, m8, (cp 31)] (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov))), (pc 3), (pc 5), (pc 23)]) (pi [(pc 11), (pr 2 [] (sp 10 16 [(cp 31), m8, m8, (cp 31)] (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov) ov)), (pc 3), (pr 6 [] (sp 10 16 [(cp 31), m8, m8, (cp 31)] st (sp 3 16 [m8, m8, (pm 487), (pm 23), m8, m8] st ov))), (pc 7), (pc 3)])))⟩
            (bn 62584
              ⟨[(10, [(cp 43), (cp 37)]), (4, []), (2, []), (30, []), (22, []), (6, []), (16, []), (4, []), (6, [])], (pi [(pc 11)])⟩
              be
              be)
            be)))))

theorem shard10_ok : checkSecondLargestShard 97 192 97 14 shard10State shard10Certs = true :=
  rfl

end UALBF.QPN.SecondLargest.SecondLargest53Cert
