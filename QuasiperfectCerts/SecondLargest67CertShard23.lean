import Quasiperfect.Kernel.SecondLargestCore
/-! Auto-generated pure-kernel second-largest prime factor shard `23` (`B = 67`, 12 leaves).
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

def shard23State : ShardState :=
  { restPrimes := [19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61],
    chosen := [17, 13, 11, 7, 5],
    has3 := false,
    has5 := true,
    v3Fixed4 := false,
    v7Fixed2 := true,
    count := 5,
    eNum := 85085,
    eDen := 46080,
    uNum := 692835,
    uDen := 376320,
    lNum := 90330740831877189079842883920459,
    lDen := 49074629013390105993697345140625,
    mask := 62,
    bit := 64 }

noncomputable def shard23Certs : BTree SecondLargestSubsetCert :=
  (bn 434426
    ⟨[(6, []), (12, []), (6, []), (2, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (pi [(pr 16 [] (sp 5 8 [m8, m8] (sp 9 16 [(pm 31), m8, m8, (cp 11)] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov) ov) ov)), (pc 3), (pr 6 [] (sp 5 8 [m8, m8] st ov)), (pc 11), (pc 3), (pc 17), (pc 5), (pc 3), (pc 7), (pr 48 [(cp 59), m8, (cp 11), m8, (cy 37 149), m8, (cy 41 1559), m8, (cp 7), m8] (sp 5 8 [m8, m8] st ov)), (pc 3), (pc 5)])⟩
    (bn 377082
      ⟨[(6, []), (30, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (ssp 4 8 [m8, m8] (pi [(pc 3), (pr 12 [] (sp 9 16 [(pm 31), m8, m8, (cp 11)] st ov))]) (pi [(pr 16 [] (sp 9 16 [(pm 31), m8, m8, (cp 11)] st ov)), (pc 3)]))⟩
      (bn 246010
        ⟨[(12, []), (30, []), (10, [(cp 43), (pm 37)]), (4, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (ssp 4 8 [m8, m8] (pi [(pr 40 [] (sp 9 16 [(pm 31), m8, m8, (cp 11)] st ov)), (pc 3)]) (pi [(pc 3), (pr 2 [] (sp 9 16 [(pm 31), m8, m8, (cp 11)] st ov)), (pr 36 [(cp 59), m8, (cy 3 6733), m8] (sp 9 16 [(pm 31), m8, m8, (cp 11)] st ov))]))⟩
        (bn 237818
          ⟨[(12, []), (30, []), (6, []), (2, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (ssp 4 8 [m8, m8] (ssp 8 16 [(pm 31), m8, m8, (cp 11)] (pi [(pc 3), (pc 7), (pc 5), (pc 3), (pc 13), (pr 12 [(pm 823), (cp 5), (cp 7), (pm 823), (cy 11 2333)] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov)), (pc 3), (pc 5), (pc 7), (pc 3), (pr 16 [(cp 7), m8, m8, (cp 7), (cy 11 23), m8, m8] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov)), (pr 16 [(cp 11), m8, (pm 109), m8, (cp 13), m8] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov)), (pc 3), (pr 2 [] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov)), (pr 2 [] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov)), (pc 3)]) (pi [(pr 2 [] ov), (pc 3), (pr 16 [(pm 197), (cp 7), m8, m8, (cp 7)] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov)), (pc 5), (pc 3), (pr 16 [(cp 11), m8, (pm 199), m8, (cp 53), m8] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov)), (pc 19), (pc 3), (pc 5), (pc 11), (pc 3), (pr 16 [(cp 13), (cp 11), (pm 71), (cp 13), (cy 11 23), (cy 13 79), (cp 13)] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov)), (pc 17), (pc 3), (pc 37), (pc 7), (pc 3)])) (ssp 8 16 [(pm 31), m8, m8, (cp 11)] (ssp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (pi [(pc 3)]) (pi [])) (ssp 3 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] (pi []) (pi []))))⟩
          be
          be)
        (bn 368890
          ⟨[(6, []), (30, []), (6, []), (2, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (ssp 4 8 [m8, m8] (pi [(pc 3), (pc 11), (pc 5), (pc 3), (pr 16 [(cp 13), m8, m8, (cp 13), (cy 11 23), m8, m8] (sp 9 16 [(pm 31), m8, m8, (cp 11)] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov) (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov))), (pr 28 [(cp 5), m8, (pm 31), m8, (cp 53), m8, (cy 17 613), m8, (cy 3 31), m8, (cp 5), m8] (sp 9 16 [(pm 31), m8, m8, (cp 11)] st (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov))), (pc 3), (pc 5), (pc 19)]) (pi [(pc 3), (pc 7), (pc 31), (pc 3), (pc 5), (pr 2 [] (sp 9 16 [(pm 31), m8, m8, (cp 11)] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov) ov)), (pc 3), (pr 12 [(cp 11), m8, (cp 13), m8] (sp 9 16 [(pm 31), m8, m8, (cp 11)] st (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov))), (pc 7), (pc 3), (pr 10 [(cp 7), m8, m8, (cp 7)] (sp 9 16 [(pm 31), m8, m8, (cp 11)] st (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov))), (pc 11), (pc 3)]))⟩
          be
          be))
      (bn 430330
        ⟨[(6, []), (12, []), (6, []), (30, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (ssp 4 8 [m8, m8] (ssp 8 16 [(pm 31), m8, m8, (cp 11)] (pi []) (pi [(pr 2 [] ov)])) (ssp 8 16 [(pm 31), m8, m8, (cp 11)] (pi []) (pi [])))⟩
        (bn 418042
          ⟨[(6, []), (12, []), (4, []), (2, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (ssp 4 8 [m8, m8] (pi [(pc 3), (pc 23), (pr 16 [(pm 2647), (cp 43), m8, m8, (cp 43)] (sp 9 16 [(pm 31), m8, m8, (cp 11)] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov) ov)), (pc 3), (pr 2 [] (sp 9 16 [(pm 31), m8, m8, (cp 11)] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov) ov)), (pr 8 [(pm 181), m8] (sp 9 16 [(pm 31), m8, m8, (cp 11)] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov) (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov))), (pc 3), (pr 6 [(cp 7), (cp 61)] (sp 9 16 [(pm 31), m8, m8, (cp 11)] st (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov))), (pc 5), (pc 3)]) (pi [(pc 5), (pc 13), (pc 3), (pr 18 [(cp 7), (cp 5), (pm 29), (cp 7), (cy 11 12343), (cy 13 53), (cp 7), (cy 17 239)] (sp 9 16 [(pm 31), m8, m8, (cp 11)] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov) ov)), (pr 16 [(cp 7), m8, m8, (cp 7), (cy 11 991), m8, m8] (sp 9 16 [(pm 31), m8, m8, (cp 11)] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov) ov)), (pc 3), (pc 17), (pr 2 [] (sp 9 16 [(pm 31), m8, m8, (cp 11)] (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov) ov)), (pc 3), (pc 7), (pc 5), (pc 3), (pr 10 [(cp 13), m8, m8, (cp 13)] (sp 9 16 [(pm 31), m8, m8, (cp 11)] st (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov))), (pr 8 [(cp 5), m8] (sp 9 16 [(pm 31), m8, m8, (cp 11)] st (sp 4 16 [m8, m8, (pm 487), (cy 11 23), m8, m8] st ov))), (pc 3), (pc 5)]))⟩
          be
          be)
        be))
    (bn 467194
      ⟨[(6, []), (12, []), (30, []), (2, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (pi [(pc 3), (pr 40 [(cp 11), m8, (cp 7), m8, (cy 13 79), m8, (cy 17 103), m8, (cp 7), m8, (cp 11), m8, (cy 29 2437), m8, (cp 7), m8, (cy 37 149), m8] (sp 5 8 [m8, m8] st ov)), (pr 16 [] (sp 5 8 [m8, m8] st ov)), (pc 3)])⟩
      (bn 463098
        ⟨[(6, []), (12, []), (30, []), (30, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (pi [(pc 11), (pc 7), (pc 3), (pr 16 [] (sp 5 8 [m8, m8] st ov)), (pr 6 [] (sp 5 8 [m8, m8] st ov)), (pc 3), (pr 2 [] (sp 5 8 [m8, m8] st ov)), (pc 5), (pc 3), (pr 4 [] (sp 5 8 [m8, m8] st ov)), (pc 19), (pc 3), (pc 5), (pr 6 [(cp 11)] (sp 5 8 [m8, m8] st (sp 9 16 [(pm 31), m8, m8, (cp 11)] st ov)))])⟩
        (bn 442618
          ⟨[(6, []), (12, []), (10, [(cp 43), (cp 61)]), (4, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (pi [(pc 3), (pr 16 [] (sp 5 8 [m8, m8] st ov)), (pc 5), (pc 3), (pr 2 [] (sp 5 8 [m8, m8] st ov)), (pr 2 [] (sp 5 8 [m8, m8] st ov))])⟩
          be
          be)
        be)
      (bn 491770
        ⟨[(6, []), (12, []), (30, []), (6, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (pi [(pr 10 [] ov), (pc 5)])⟩
        (bn 475386
          ⟨[(6, []), (12, []), (30, []), (4, []), (2, []), (6, []), (16, []), (2, []), (6, [])], (pi [(pc 3), (pr 6 [] (sp 5 8 [m8, m8] st ov)), (pr 6 [] (sp 5 8 [m8, m8] st ov))])⟩
          be
          be)
        be)))

theorem shard23_ok :
    checkSecondLargestShard 97 192 97 18 shard23State shard23Certs = true :=
  rfl

end UALBF.QPN.SecondLargest.SecondLargest67Cert
