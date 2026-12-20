import Quasiperfect.Kernel.SecondLargestCore
/-! Auto-generated pure-kernel second-largest prime factor shard `26` (`B = 67`, 15 leaves).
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

def shard26State : ShardState :=
  { restPrimes := [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61],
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
    bit := 64 }

noncomputable def shard26Certs : BTree SecondLargestSubsetCert :=
  (bn 441914
    ⟨[(6, []), (12, []), (6, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, [])], (pi [(pc 11), (pc 3)])⟩
    (bn 376378
      ⟨[(6, []), (30, []), (6, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, [])], (pi [(pc 7), (pr 12 [] (sp 6 6 [(cp 11)] (sp 11 16 [(cp 31), m8, m8, (cp 31)] (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov) ov)), (pc 3), (pr 4 [] (sp 6 6 [(cp 11)] (sp 11 16 [(cp 31), m8, m8, (cp 31)] st (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)) ov)), (pc 5), (pc 3), (pr 30 [] (sp 6 6 [(cp 11)] st (sp 11 16 [(cp 31), m8, m8, (cp 31)] st (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)))), (pc 7)])⟩
      (bn 253498
        ⟨[(12, []), (30, []), (10, [(cp 43), (cp 37)]), (4, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, [])], (pi [(pc 5), (pc 3), (pr 16 [] (sp 6 6 [(cp 11)] st ov)), (pc 17)])⟩
        (bn 245306
          ⟨[(12, []), (30, []), (6, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, [])], (pi [(pr 12 [] (sp 6 6 [(cp 11)] (sp 11 16 [(cp 31), m8, m8, (cp 31)] (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov) ov)), (pc 3), (pc 5), (pc 17), (pc 3), (pr 16 [] (sp 6 6 [(cp 11)] (sp 11 16 [(cp 31), m8, m8, (cp 31)] st (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)) ov)), (pc 19), (pc 3), (pc 7), (pr 16 [] (sp 6 6 [(cp 11)] st (sp 11 16 [(cp 31), m8, m8, (cp 31)] (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov))), (pc 3), (pc 23), (pc 5), (pc 3), (pr 16 [(cp 11), (cp 29), (cp 37), (cp 23), (cy 13 79), (cp 11)] (sp 6 6 [(cp 11)] st (sp 11 16 [(cp 31), m8, m8, (cp 31)] st (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov))))])⟩
          be
          be)
        (bn 257594
          ⟨[(12, []), (30, []), (10, [(cp 43), (pm 37)]), (4, []), (2, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, [])], (pi [(pc 3)])⟩
          be
          be))
      (bn 388666
        ⟨[(6, []), (30, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, [])], (pi [(pc 3)])⟩
        (bn 384570
          ⟨[(6, []), (30, []), (10, [(cp 43), (cp 61)]), (4, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, [])], (pi [(pr 30 [(cp 43), (cp 7), m8, m8, (cp 61), (cy 17 103), m8, m8, (cy 23 1381), (cp 11), m8, m8] (sp 6 6 [(cp 11)] (sp 11 16 [(cp 31), m8, m8, (cp 31)] st ov) ov)), (pc 11), (pc 3)])⟩
          be
          be)
        (bn 425530
          ⟨[(6, []), (12, []), (4, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, [])], (pi [(pc 5), (pc 11), (pc 3), (pr 10 [] (sp 6 6 [(cp 11)] (sp 11 16 [(cp 31), m8, m8, (cp 31)] st (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)) ov)), (pr 4 [] (sp 6 6 [(cp 11)] st ov)), (pc 3), (pc 17), (pc 23), (pc 3)])⟩
          be
          be)))
    (bn 482874
      ⟨[(6, []), (12, []), (30, []), (4, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, [])], (pi [(pc 7)])⟩
      (bn 454202
        ⟨[(6, []), (12, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, [])], (pi [(pc 3)])⟩
        (bn 450106
          ⟨[(6, []), (12, []), (10, [(cp 43), (cp 61)]), (4, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, [])], (pi [(pc 3), (pr 30 [] (sp 6 6 [(cp 11)] st ov))])⟩
          be
          be)
        (bn 474682
          ⟨[(6, []), (12, []), (30, []), (2, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, [])], (pi [(pr 16 [] (sp 6 6 [(cp 11)] st (sp 11 16 [(cp 31), m8, m8, (cp 31)] (sp 4 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov)))])⟩
          be
          be))
      (bn 499258
        ⟨[(6, []), (12, []), (30, []), (6, []), (30, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, [])], (pi [(pc 3)])⟩
        (bn 486970
          ⟨[(6, []), (12, []), (30, []), (4, []), (2, []), (2, []), (22, []), (4, []), (16, []), (2, []), (6, [])], (pi [(pr 2 [] ov)])⟩
          be
          be)
        (bn 523322
          ⟨[(6, []), (12, []), (30, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (30, []), (2, []), (22, []), (16, []), (2, []), (6, [])], (pi [(pc 3), (pr 16 [] (sp 8 6 [(cp 11)] st (sp 12 16 [(cp 31), m8, m8, (cp 31)] (sp 6 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov) ov)))])⟩
          be
          be))))

theorem shard26_ok :
    checkSecondLargestShard 97 192 97 18 shard26State shard26Certs = true :=
  rfl

end UALBF.QPN.SecondLargest.SecondLargest67Cert
