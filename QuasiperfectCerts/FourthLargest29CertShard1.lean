import Quasiperfect.Kernel.SecondLargestCore
/-! Pure-kernel shard 1 for FourthLargest29Cert (32768 wheel pts). -/

namespace UALBF.QPN.SecondLargest.FourthLargest29Cert

open UALBF.QPN.SmoothnessStraddle
open UALBF.QPN.SecondLargest

set_option maxRecDepth 32768
set_option maxHeartbeats 32000000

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
private abbrev p2i := SecondLargestTree.p2Interval
private abbrev sw := @UALBF.Kernel.RefutationTree.sweepRange SmoothnessLeaf
private abbrev ebn := @BTree.node (Nat × List (Nat × ExpWitness) × SecondLargestTree)
private abbrev ebe : BTree (Nat × List (Nat × ExpWitness) × SecondLargestTree) := BTree.empty
private abbrev p3i := SecondLargestTree.p3Interval
private abbrev ssp := SecondLargestTree.split

private theorem local_twoPrime_ssp {p2Min sN sD : Nat} {has3 : Bool} {chosen : List Nat}
    {entries : List Entry} {fuel idx nextE e0 : Nat} {wits : List ExpWitness}
    {lo hi : SecondLargestTree}
    (hlo : checkTwoPrimeTree p2Min sN sD has3 chosen (updateEntry idx e0 true entries) fuel lo = true)
    (hhi : checkTwoPrimeTree p2Min sN sD has3 chosen (updateEntry idx nextE false entries) fuel hi = true)
    (hpre : (match getEntry? idx entries with
      | none => false
      | some e => cond (Nat.beq e.e e0)
          (cond e.fixed false (Nat.blt e.e nextE && checkExpGap has3 chosen e.p (Nat.add e.e 2) nextE wits))
          false) = true) :
    checkTwoPrimeTree p2Min sN sD has3 chosen entries (fuel + 1) (.splitExpGap idx nextE wits lo hi) = true := by
  unfold checkTwoPrimeTree
  cases hget : getEntry? idx entries with
  | none => rw [hget] at hpre; cases hpre
  | some e =>
    rw [hget] at hpre
    cases heeq : Nat.beq e.e e0 with
    | false => simp only [heeq, cond_false] at hpre; cases hpre
    | true =>
      have he : e.e = e0 := Nat.eq_of_beq_eq_true heeq
      simp only [heeq, cond_true] at hpre
      cases hfix : e.fixed with
      | true => simp only [hfix, cond_true] at hpre; cases hpre
      | false =>
        simp only [hfix, cond_false] at hpre ⊢
        rw [hpre, he, hlo, hhi]; rfl

private noncomputable def sub0 : SecondLargestTree :=
  (sw 0 0 0 0 57071 114140 11 (ebn 57191 (2, [], (pi [pc 157, pc 3, pc 19])) (ebn 57133 (0, [((19), m8)], sst) (ebn 57103 (0, [((17), m8)], sst) (ebn 57089 (2, [], (ssp 0 16 [m8, m8, (cy 3 7), (cp 23), m8, m8] (pi [pc 3]) (pi [pr 8 [] ov]))) (ebn 57077 (6, [], (pi [pc 3, pr 2 [] (sp 2 16 [(cp 23), m8, m8] st ov), pc 11])) (ebn 57073 (8, [], (ssp 1 16 [(cp 23), m8, m8] (pi [pc 3, pc 5, pc 11, pc 3, pc 19, pc 173, pc 3]) (pi [pr 2 [] (sp 3 18 [(cy 3 7), (cy 17 103)] (sp 6 28 [m8, (cp 19), m8, (cy 5 5), m8] st ov) ov), pc 5, pc 3, pc 131, pc 1451, pc 3]))) ebe ebe) ebe) (ebn 57097 (8, [], (pi [pr 4 [] ov])) (ebn 57091 (0, [((37), m8)], sst) ebe ebe) ebe)) (ebn 57121 (0, [((239), m8)], sst) (ebn 57119 (2, [], (pi [pc 5, pc 3, pr 2 [] (sp 1 6 [(cy 5 821)] st ov), pc 89, pc 3, pc 5, pr 8 [] (sp 1 6 [(cy 5 821)] st ov), pc 3, pc 7829, pc 31, pc 3, pr 4 [] (sp 1 6 [(cy 5 821)] st ov), pc 7])) (ebn 57107 (4, [], (pi [])) ebe ebe) ebe) (ebn 57131 (4, [], (pi [pc 19])) ebe ebe))) (ebn 57151 (0, [((67), m8)], sst) (ebn 57143 (2, [], (pi [pc 3, pc 131, pr 8 [] (sp 1 6 [(cp 11)] st ov), pc 3, pc 23, pc 6257])) (ebn 57139 (4, [], (pi [])) (ebn 57137 (0, [((17), m8)], sst) ebe ebe) ebe) (ebn 57149 (6, [], (pi [pc 29])) ebe ebe)) (ebn 57173 (6, [], (pi [pc 3])) (ebn 57163 (4, [], (pi [pc 3])) (ebn 57157 (0, [((61), m8)], sst) ebe ebe) ebe) (ebn 57181 (0, [((211), m8)], sst) ebe ebe)))) (ebn 57373 (6, [], (pi [pc 311])) (ebn 57251 (4, [], (pi [])) (ebn 57209 (0, [((19), m8)], sst) (ebn 57199 (0, [((47), m8)], sst) (ebn 57193 (8, [], (pi [pc 3])) ebe ebe) ebe) (ebn 57223 (4, [], (pi [pc 3])) (ebn 57221 (6, [], (pi [])) ebe ebe) ebe)) (ebn 57271 (4, [], (pi [])) (ebn 57263 (0, [((173), m8)], sst) (ebn 57257 (0, [((31), m8)], sst) ebe ebe) ebe) (ebn 57331 (4, [], (pi [pc 3347])) ebe ebe))) (ebn 57433 (0, [((79), m8)], sst) (ebn 57401 (0, [((61), m8)], sst) (ebn 57383 (2, [], (pi [pr 6 [] (sp 1 6 [(cy 5 31)] st ov)])) (ebn 57377 (0, [((181), m8)], sst) ebe ebe) ebe) (ebn 57403 (0, [((137), m8)], sst) ebe ebe)) (ebn 57847 (4, [], (pi [pc 907])) (ebn 57767 (0, [((61), m8)], sst) (ebn 57493 (6, [], (pi [pr 8 [] ov])) ebe ebe) ebe) (ebn 58081 (0, [((241), m8)], sst) ebe ebe))))))

private theorem sub0_ok :
    checkTwoPrimeTree 75 11248 5775 true [73, 23, 19, 13, 11, 3] [{ p := 73, e := 8, fixed := false }, { p := 23, e := 12, fixed := false }, { p := 19, e := 16, fixed := false }, { p := 13, e := 6, fixed := true }, { p := 11, e := 16, fixed := false }, { p := 3, e := 12, fixed := true }] 12 sub0 = true :=
  rfl

private noncomputable def sub1 : SecondLargestTree :=
  (sw 0 0 0 0 57123 114244 11 (ebn 57229 (0, [((151), m8)], sst) (ebn 57173 (6, [], (pi [])) (ebn 57143 (2, [], (ssp 0 6 [(cp 11)] (pi [pc 5]) (pi []))) (ebn 57137 (0, [((17), m8)], sst) (ebn 57133 (0, [((19), m8)], sst) (ebn 57131 (4, [], (pi [pc 3, pc 1523])) ebe ebe) ebe) (ebn 57139 (4, [], (pi [pc 331])) ebe ebe)) (ebn 57157 (0, [((61), m8)], sst) (ebn 57151 (0, [((67), m8)], sst) (ebn 57149 (6, [], (pi [])) ebe ebe) ebe) (ebn 57163 (4, [], (pi [pc 3])) ebe ebe))) (ebn 57199 (0, [((47), m8)], sst) (ebn 57191 (2, [], (pi [pr 4 [] (sp 1 12 [(cy 5 5), (cy 7 7), (cp 73), (cp 23)] st ov), pc 3, pc 23, pc 29, pc 3, pc 19])) (ebn 57181 (0, [((211), m8)], sst) (ebn 57179 (4, [], (pi [pc 3191])) ebe ebe) ebe) (ebn 57193 (8, [], (pi [])) ebe ebe)) (ebn 57217 (0, [((29), m8)], sst) (ebn 57209 (0, [((19), m8)], sst) (ebn 57203 (4, [], (pi [pc 113])) ebe ebe) ebe) (ebn 57223 (4, [], (pi [])) ebe ebe)))) (ebn 57349 (6, [], (pi [pc 139])) (ebn 57269 (6, [], (pi [pc 1499])) (ebn 57257 (0, [((31), m8)], sst) (ebn 57247 (0, [((19), m8)], sst) (ebn 57241 (8, [], (pi [pc 19])) ebe ebe) ebe) (ebn 57259 (4, [], (pi [pc 11])) ebe ebe)) (ebn 57329 (2, [], (pi [pc 73])) (ebn 57293 (0, [((23), m8)], sst) (ebn 57271 (4, [], (pi [pc 683])) ebe ebe) ebe) (ebn 57341 (0, [((17), m8)], sst) ebe ebe))) (ebn 57709 (6, [], (pi [pc 311])) (ebn 57451 (0, [((73), m8)], sst) (ebn 57383 (2, [], (pi [pc 29])) (ebn 57367 (4, [], (pi [pc 1093])) ebe ebe) ebe) (ebn 57679 (4, [], (pi [pc 383])) ebe ebe)) (ebn 57763 (0, [((47), m8)], sst) (ebn 57721 (0, [((197), m8)], sst) ebe ebe) (ebn 59383 (0, [((43), m8)], sst) ebe ebe))))))

private theorem sub1_ok :
    checkTwoPrimeTree 75 11248 5775 true [73, 23, 19, 13, 11, 3] [{ p := 73, e := 8, fixed := false }, { p := 23, e := 12, fixed := false }, { p := 19, e := 16, fixed := false }, { p := 13, e := 40, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 3, e := 12, fixed := true }] 12 sub1 = true :=
  rfl

noncomputable def s1Tree : SecondLargestTree :=
  (ssp 3 40 [m3, m8, m8, m3, (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), m3, m8, m8, m3] sub0 sub1)

theorem s1Tree_ok :
    checkTwoPrimeTree 75 11248 5775 true [73, 23, 19, 13, 11, 3] [{ p := 73, e := 8, fixed := false }, { p := 23, e := 12, fixed := false }, { p := 19, e := 16, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 3, e := 12, fixed := true }] 13 s1Tree = true :=
  (local_twoPrime_ssp sub0_ok sub1_ok rfl)

end UALBF.QPN.SecondLargest.FourthLargest29Cert
