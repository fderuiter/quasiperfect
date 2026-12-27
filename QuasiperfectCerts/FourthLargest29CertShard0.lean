import Quasiperfect.Kernel.SecondLargestCore
/-! Pure-kernel shard 0 for FourthLargest29Cert (32768 wheel pts). -/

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
  (sw 0 0 0 0 56569 113137 11 (ebn 56699 (0, [((31), m8)], sst) (ebn 56629 (6, [], (pi [pr 2 [] ov])) (ebn 56599 (4, [], (pi [pc 3])) (ebn 56591 (2, [], (ssp 0 6 [(cy 5 5)] (pi [pc 3]) (pi [pr 2 [] ov]))) (ebn 56587 (0, [((71), m8)], sst) (ebn 56579 (0, [((29), m8)], sst) ebe ebe) ebe) (ebn 56597 (6, [], (pi [pc 5])) (ebn 56593 (0, [((17), m8)], sst) ebe ebe) ebe)) (ebn 56621 (0, [((41), m8)], sst) (ebn 56611 (4, [], (pi [pc 13])) (ebn 56603 (0, [((23), m8)], sst) ebe ebe) ebe) (ebn 56627 (0, [((17), m8)], sst) ebe ebe))) (ebn 56659 (4, [], (pi [])) (ebn 56653 (0, [((181), m8)], sst) (ebn 56647 (0, [((37), m8)], sst) (ebn 56633 (2, [], (pi [pc 7, pc 3, pr 4 [] (sp 1 10 [m8, m8, (pm 919)] st ov), pc 5, pc 3, pc 83, pc 47, pc 3])) ebe ebe) ebe) (ebn 56657 (0, [((53), m8)], sst) ebe ebe)) (ebn 56677 (0, [((19), m8)], sst) (ebn 56671 (4, [], (pi [pc 5])) (ebn 56663 (2, [], (pi [pc 5, pc 3, pr 6 [] (sp 1 6 [(cy 5 71)] st ov), pr 4 [] (sp 1 6 [(cy 5 71)] st ov)])) ebe ebe) ebe) (ebn 56687 (2, [], (pi [pc 29, pc 107])) ebe ebe)))) (ebn 56779 (4, [], (pi [pc 83])) (ebn 56723 (0, [((131), m8)], sst) (ebn 56713 (8, [], (pi [pr 4 [] ov])) (ebn 56711 (2, [], (pi [pr 4 [] ov, pr 6 [] (sp 1 18 [(cy 5 5), (cy 7 29), (cy 3 7), (cp 23), (cy 13 1613), (cy 3 7), (cy 17 103)] st ov)])) (ebn 56701 (6, [], (pi [pc 13])) ebe ebe) ebe) (ebn 56717 (0, [((43), m8)], sst) ebe ebe)) (ebn 56759 (0, [((211), m8)], sst) (ebn 56753 (0, [((19), m8)], sst) (ebn 56729 (0, [((17), m8)], sst) ebe ebe) ebe) (ebn 56761 (0, [((31), m8)], sst) ebe ebe))) (ebn 57191 (2, [], (pi [pc 181])) (ebn 57103 (0, [((17), m8)], sst) (ebn 56923 (4, [], (pi [pc 73])) (ebn 56867 (0, [((19), m8)], sst) ebe ebe) ebe) (ebn 57163 (4, [], (pi [pr 4 [] ov])) ebe ebe)) (ebn 57973 (6, [], (pi [pc 17])) (ebn 57877 (0, [((31), m8)], sst) (ebn 57857 (0, [((47), m8)], sst) ebe ebe) ebe) (ebn 67657 (0, [((29), m8)], sst) ebe ebe))))))

private theorem sub0_ok :
    checkTwoPrimeTree 75 11248 5775 true [73, 23, 19, 13, 11, 3] [{ p := 73, e := 8, fixed := false }, { p := 23, e := 4, fixed := true }, { p := 19, e := 16, fixed := false }, { p := 13, e := 6, fixed := true }, { p := 11, e := 16, fixed := false }, { p := 3, e := 12, fixed := true }] 12 sub0 = true :=
  rfl

private noncomputable def sub1 : SecondLargestTree :=
  (sw 0 0 0 0 56620 113239 11 (ebn 56747 (4, [], (pi [pc 29])) (ebn 56681 (2, [], (pi [pc 3, pr 2 [] (sp 1 16 [m8, m8, (cp 19), (cp 23), m8, m8] st ov), pc 5, pc 3, pc 7, pc 181, pc 3, pc 5])) (ebn 56657 (0, [((53), m8)], sst) (ebn 56633 (2, [], (ssp 0 10 [m8, m8, (pm 919)] (pi [pc 3]) (pi [pc 139]))) (ebn 56627 (0, [((17), m8)], sst) (ebn 56621 (0, [((41), m8)], sst) ebe ebe) (ebn 56629 (6, [], (pi [pc 3, pc 197])) ebe ebe)) (ebn 56653 (0, [((181), m8)], sst) (ebn 56647 (0, [((37), m8)], sst) ebe ebe) ebe)) (ebn 56669 (0, [((61), m8)], sst) (ebn 56663 (2, [], (pi [pc 17, pc 5, pc 3, pc 23, pr 4 [] (sp 1 6 [(cy 5 71)] st ov), pc 3, pc 5, pc 673, pc 3, pc 137, pc 1151, pc 3, pc 7, pc 11, pc 3, pr 2 [] (sp 1 6 [(cy 5 71)] st ov)])) (ebn 56659 (4, [], (pi [])) ebe ebe) ebe) (ebn 56677 (0, [((19), m8)], sst) (ebn 56671 (4, [], (pi [pc 3])) ebe ebe) ebe))) (ebn 56717 (0, [((43), m8)], sst) (ebn 56701 (6, [], (pi [pc 3])) (ebn 56689 (0, [((83), m8)], sst) (ebn 56687 (2, [], (pi [pc 19, pc 5, pc 3, pc 7, pc 59, pc 3, pc 5])) ebe ebe) (ebn 56699 (0, [((31), m8)], sst) ebe ebe)) (ebn 56713 (8, [], (pi [pr 4 [] ov])) (ebn 56711 (2, [], (pi [pc 11, pc 3, pc 1303])) ebe ebe) ebe)) (ebn 56737 (8, [], (pi [pc 7])) (ebn 56731 (4, [], (pi [])) (ebn 56723 (0, [((131), m8)], sst) ebe ebe) ebe) (ebn 56743 (0, [((179), m8)], sst) (ebn 56741 (0, [((23), m8)], sst) ebe ebe) ebe)))) (ebn 56879 (0, [((23), m8)], sst) (ebn 56801 (0, [((79), m8)], sst) (ebn 56773 (6, [], (pi [pc 2503])) (ebn 56759 (0, [((211), m8)], sst) (ebn 56753 (0, [((19), m8)], sst) ebe ebe) (ebn 56761 (0, [((31), m8)], sst) ebe ebe)) (ebn 56789 (0, [((109), m8)], sst) (ebn 56779 (4, [], (pi [])) ebe ebe) ebe)) (ebn 56821 (6, [], (pi [pc 17])) (ebn 56813 (6, [], (pi [pc 2347])) (ebn 56803 (0, [((43), m8)], sst) ebe ebe) ebe) (ebn 56867 (0, [((19), m8)], sst) (ebn 56851 (0, [((139), m8)], sst) ebe ebe) ebe))) (ebn 57259 (4, [], (pi [pc 43])) (ebn 56983 (4, [], (pi [pc 109])) (ebn 56981 (0, [((19), m8)], sst) (ebn 56971 (0, [((23), m8)], sst) ebe ebe) ebe) (ebn 57131 (4, [], (pi [pc 307])) (ebn 57053 (0, [((59), m8)], sst) ebe ebe) ebe)) (ebn 57661 (0, [((23), m8)], sst) (ebn 57347 (4, [], (pi [pc 971])) (ebn 57329 (2, [], (pi [pc 89])) ebe ebe) ebe) (ebn 60023 (0, [((193), m8)], sst) (ebn 58523 (0, [((43), m8)], sst) ebe ebe) ebe))))))

private theorem sub1_ok :
    checkTwoPrimeTree 75 11248 5775 true [73, 23, 19, 13, 11, 3] [{ p := 73, e := 8, fixed := false }, { p := 23, e := 4, fixed := true }, { p := 19, e := 16, fixed := false }, { p := 13, e := 40, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 3, e := 12, fixed := true }] 12 sub1 = true :=
  rfl

noncomputable def s0Tree : SecondLargestTree :=
  (ssp 3 40 [m3, m8, m8, m3, (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), m3, m8, m8, m3] sub0 sub1)

theorem s0Tree_ok :
    checkTwoPrimeTree 75 11248 5775 true [73, 23, 19, 13, 11, 3] [{ p := 73, e := 8, fixed := false }, { p := 23, e := 4, fixed := true }, { p := 19, e := 16, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 3, e := 12, fixed := true }] 13 s0Tree = true :=
  (local_twoPrime_ssp sub0_ok sub1_ok rfl)

end UALBF.QPN.SecondLargest.FourthLargest29Cert
