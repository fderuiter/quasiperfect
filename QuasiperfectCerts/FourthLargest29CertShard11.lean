import Quasiperfect.Kernel.SecondLargestCore
/-! Pure-kernel shard 11 for FourthLargest29Cert (32768 wheel pts). -/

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
  (sw 0 0 0 0 30559 61116 10 (ebn 30643 (4, [], (pi [pc 3])) (ebn 30607 (0, [((127), m8)], sst) (ebn 30587 (0, [((73), m8)], sst) (ebn 30577 (8, [], (ssp 6 36 [m8, (cp 23), m8] (pi [pc 2333]) (pi [pc 3]))) (ebn 30571 (0, [((19), m8)], sst) ebe ebe) (ebn 30581 (0, [((53), m8)], sst) ebe ebe)) (ebn 30599 (0, [((37), m8)], sst) (ebn 30593 (2, [], (ssp 0 8 [m8, m8] (pi [pc 19, pc 7, pc 3, pc 5, pc 11, pc 3]) (pi [pc 5, pc 3, pc 7, pr 6 [] (sp 7 36 [m8, (cp 23), m8] st ov), pc 3, pc 5]))) ebe ebe) (ebn 30601 (0, [((71), m8)], sst) ebe ebe))) (ebn 30629 (0, [((109), m8)], sst) (ebn 30619 (0, [((67), m8)], sst) (ebn 30617 (0, [((17), m8)], sst) ebe ebe) (ebn 30623 (0, [((113), m8)], sst) ebe ebe)) (ebn 30637 (6, [], (pi [pc 11])) (ebn 30631 (4, [], (pi [pr 2 [] ov, pc 7])) ebe ebe) ebe))) (ebn 30677 (6, [], (pi [pc 5])) (ebn 30661 (6, [], (pi [pc 3, pc 7])) (ebn 30649 (8, [], (pi [pc 59, pc 3])) (ebn 30647 (0, [((19), m8)], sst) ebe ebe) (ebn 30659 (0, [((23), m8)], sst) ebe ebe)) (ebn 30673 (0, [((37), m8)], sst) (ebn 30671 (2, [], (pi [pr 4 [] (sp 1 12 [(cp 11), (cy 7 127), (cy 3 7), (cp 23)] (sp 7 36 [m8, (cp 23), m8] st ov) ov), pc 3])) ebe ebe) ebe)) (ebn 30781 (6, [], (pi [pr 4 [] ov])) (ebn 30739 (0, [((59), m8)], sst) (ebn 30707 (4, [], (pi [pc 17])) ebe ebe) (ebn 30743 (0, [((71), m8)], sst) ebe ebe)) (ebn 31153 (8, [], (pi [pc 587])) (ebn 30827 (0, [((29), m8)], sst) ebe ebe) ebe)))))

private theorem sub0_ok :
    checkTwoPrimeTree 141 39760 20163 true [139, 23, 17, 13, 11, 3] [{ p := 139, e := 4, fixed := true }, { p := 23, e := 4, fixed := true }, { p := 17, e := 8, fixed := true }, { p := 13, e := 6, fixed := true }, { p := 11, e := 16, fixed := false }, { p := 3, e := 28, fixed := false }] 9 sub0 = true :=
  rfl

private noncomputable def sub1 : SecondLargestTree :=
  (sw 0 0 0 0 30559 61116 10 (ebn 30673 (0, [((37), m8)], sst) (ebn 30623 (0, [((113), m8)], sst) (ebn 30599 (0, [((37), m8)], sst) (ebn 30581 (0, [((53), m8)], sst) (ebn 30577 (8, [], (ssp 3 16 [m8, m8] (ssp 6 36 [m8, (cp 23), m8] (pi []) (pi [])) (ssp 6 36 [m8, (cp 23), m8] (pi []) (pi [])))) (ebn 30571 (0, [((19), m8)], sst) ebe ebe) ebe) (ebn 30593 (2, [], (ssp 0 8 [m8, m8] (ssp 3 16 [m8, m8] (pi [pc 5, pc 3, pc 13, pc 19, pc 3, pc 5]) (pi [pc 31, pc 71, pc 3, pr 2 [] (sp 7 36 [m8, (cp 23), m8] st ov), pc 5, pc 3])) (ssp 3 16 [m8, m8] (pi [pc 3, pr 2 [] (sp 7 36 [m8, (cp 23), m8] st ov), pc 5, pc 3, pr 2 [] (sp 7 36 [m8, (cp 23), m8] st ov), pc 2441]) (pi [pr 6 [] ov, pc 3, pc 3581, pc 7, pc 3, pc 149])))) (ebn 30587 (0, [((73), m8)], sst) ebe ebe) ebe)) (ebn 30617 (0, [((17), m8)], sst) (ebn 30607 (0, [((127), m8)], sst) (ebn 30601 (0, [((71), m8)], sst) ebe ebe) ebe) (ebn 30619 (0, [((67), m8)], sst) ebe ebe))) (ebn 30647 (0, [((19), m8)], sst) (ebn 30637 (6, [], (pi [pc 17, pr 6 [] (sp 4 16 [m8, m8] st ov), pc 3])) (ebn 30631 (4, [], (pi [pc 1621, pc 7, pc 3, pc 5])) (ebn 30629 (0, [((109), m8)], sst) ebe ebe) ebe) (ebn 30643 (4, [], (pi [pc 17, pc 3, pc 13])) ebe ebe)) (ebn 30661 (6, [], (pi [pc 17, pc 3])) (ebn 30659 (0, [((23), m8)], sst) (ebn 30649 (8, [], (pi [pc 3, pc 7, pc 131])) ebe ebe) ebe) (ebn 30671 (2, [], (pi [pc 3, pc 7, pc 71])) ebe ebe)))) (ebn 30791 (0, [((41), m8)], sst) (ebn 30703 (4, [], (pi [pc 17])) (ebn 30689 (2, [], (pi [pc 23, pc 3])) (ebn 30683 (0, [((61), m8)], sst) (ebn 30677 (6, [], (pi [pc 443, pc 643])) ebe ebe) ebe) (ebn 30691 (0, [((47), m8)], sst) ebe ebe)) (ebn 30743 (0, [((71), m8)], sst) (ebn 30739 (0, [((59), m8)], sst) (ebn 30721 (0, [((31), m8)], sst) ebe ebe) ebe) (ebn 30769 (0, [((29), m8)], sst) ebe ebe))) (ebn 31021 (0, [((67), m8)], sst) (ebn 30911 (2, [], (pi [pr 2 [] (sp 1 6 [(cy 5 5)] st (sp 4 16 [m8, m8] st (sp 7 36 [m8, (cp 23), m8] st ov)))])) (ebn 30887 (0, [((67), m8)], sst) (ebn 30871 (4, [], (pi [pc 443])) ebe ebe) ebe) (ebn 30929 (0, [((157), m8)], sst) ebe ebe)) (ebn 32563 (4, [], (pi [pr 2 [] (sp 4 16 [m8, m8] st ov)])) (ebn 31673 (0, [((19), m8)], sst) (ebn 31231 (4, [], (pi [pc 59])) ebe ebe) ebe) (ebn 40763 (4, [], (pi [pc 17])) ebe ebe))))))

private theorem sub1_ok :
    checkTwoPrimeTree 141 39760 20163 true [139, 23, 17, 13, 11, 3] [{ p := 139, e := 4, fixed := true }, { p := 23, e := 4, fixed := true }, { p := 17, e := 10, fixed := false }, { p := 13, e := 6, fixed := true }, { p := 11, e := 16, fixed := false }, { p := 3, e := 28, fixed := false }] 9 sub1 = true :=
  rfl

private noncomputable def sub2 : SecondLargestTree :=
  (sw 0 0 0 0 30559 61116 10 (ebn 30659 (0, [((23), m8)], sst) (ebn 30617 (0, [((17), m8)], sst) (ebn 30593 (2, [], (ssp 0 8 [m8, m8] (pi [pr 4 [] (sp 7 36 [m8, (cp 23), m8] st ov), pc 29, pc 3, pc 17, pc 5, pc 3]) (pi [pc 7, pc 3, pc 11, pr 4 [] (sp 7 36 [m8, (cp 23), m8] st ov), pc 3, pc 181]))) (ebn 30581 (0, [((53), m8)], sst) (ebn 30577 (8, [], (ssp 6 36 [m8, (cp 23), m8] (pi []) (pi []))) (ebn 30571 (0, [((19), m8)], sst) ebe ebe) ebe) (ebn 30587 (0, [((73), m8)], sst) ebe ebe)) (ebn 30601 (0, [((71), m8)], sst) (ebn 30599 (0, [((37), m8)], sst) ebe ebe) (ebn 30607 (0, [((127), m8)], sst) ebe ebe))) (ebn 30631 (4, [], (pi [pc 3, pc 17])) (ebn 30623 (0, [((113), m8)], sst) (ebn 30619 (0, [((67), m8)], sst) ebe ebe) (ebn 30629 (0, [((109), m8)], sst) ebe ebe)) (ebn 30643 (4, [], (pi [pc 13])) (ebn 30637 (6, [], (pi [pc 13, pc 19])) ebe ebe) (ebn 30647 (0, [((19), m8)], sst) ebe ebe)))) (ebn 30743 (0, [((71), m8)], sst) (ebn 30703 (4, [], (pi [pc 23])) (ebn 30691 (0, [((47), m8)], sst) (ebn 30683 (0, [((61), m8)], sst) (ebn 30677 (6, [], (pi [pc 3])) ebe ebe) ebe) (ebn 30697 (8, [], (pi [pc 29])) ebe ebe)) (ebn 30713 (2, [], (pi [pc 5, pc 19])) (ebn 30707 (4, [], (pi [pr 4 [] ov])) ebe ebe) (ebn 30733 (0, [((73), m8)], sst) ebe ebe))) (ebn 30917 (0, [((43), m8)], sst) (ebn 30769 (0, [((29), m8)], sst) (ebn 30757 (6, [], (pi [pc 1663])) ebe ebe) (ebn 30817 (8, [], (pi [pc 53])) ebe ebe)) (ebn 31313 (0, [((173), m8)], sst) (ebn 31111 (0, [((53), m8)], sst) ebe ebe) (ebn 37129 (0, [((107), m8)], sst) ebe ebe))))))

private theorem sub2_ok :
    checkTwoPrimeTree 141 39760 20163 true [139, 23, 17, 13, 11, 3] [{ p := 139, e := 12, fixed := false }, { p := 23, e := 4, fixed := true }, { p := 17, e := 8, fixed := true }, { p := 13, e := 6, fixed := true }, { p := 11, e := 16, fixed := false }, { p := 3, e := 28, fixed := false }] 9 sub2 = true :=
  rfl

private noncomputable def sub3 : SecondLargestTree :=
  (sw 0 0 0 0 30559 61116 10 (ebn 30691 (0, [((47), m8)], sst) (ebn 30629 (0, [((109), m8)], sst) (ebn 30599 (0, [((37), m8)], sst) (ebn 30581 (0, [((53), m8)], sst) (ebn 30577 (8, [], (ssp 3 16 [m8, m8] (ssp 6 36 [m8, (cp 23), m8] (pi [pr 4 [] ov]) (pi [pc 3])) (ssp 6 36 [m8, (cp 23), m8] (pi [pr 4 [] ov]) (pi [])))) (ebn 30571 (0, [((19), m8)], sst) ebe ebe) ebe) (ebn 30593 (2, [], (ssp 0 8 [m8, m8] (ssp 3 16 [m8, m8] (pi [pc 37, pc 3, pc 131, pc 5, pc 3, pc 11]) (pi [pc 13, pr 8 [] (sp 7 36 [m8, (cp 23), m8] st ov), pc 3, pr 6 [] (sp 7 36 [m8, (cp 23), m8] st ov), pc 7, pc 3])) (ssp 3 16 [m8, m8] (pi [pr 6 [] (sp 7 36 [m8, (cp 23), m8] st ov), pc 7, pc 3, pr 4 [] (sp 7 36 [m8, (cp 23), m8] st ov), pc 5, pc 3]) (pi [pc 3, pc 43, pc 11, pc 3, pc 7, pc 277])))) (ebn 30587 (0, [((73), m8)], sst) ebe ebe) ebe)) (ebn 30617 (0, [((17), m8)], sst) (ebn 30607 (0, [((127), m8)], sst) (ebn 30601 (0, [((71), m8)], sst) ebe ebe) ebe) (ebn 30623 (0, [((113), m8)], sst) (ebn 30619 (0, [((67), m8)], sst) ebe ebe) ebe))) (ebn 30659 (0, [((23), m8)], sst) (ebn 30643 (4, [], (pi [pr 4 [] ov, pr 6 [] (sp 4 16 [m8, m8] (sp 7 36 [m8, (cp 23), m8] st ov) ov), pc 3, pc 31])) (ebn 30637 (6, [], (pi [pc 3, pc 19, pc 37, pc 3])) (ebn 30631 (4, [], (pi [pc 3, pc 5, pc 7, pc 3])) ebe ebe) ebe) (ebn 30649 (8, [], (pi [pc 163, pc 11, pc 3])) (ebn 30647 (0, [((19), m8)], sst) ebe ebe) ebe)) (ebn 30677 (6, [], (pi [pc 23, pc 3])) (ebn 30673 (0, [((37), m8)], sst) (ebn 30661 (6, [], (pi [pc 17, pc 3])) ebe ebe) ebe) (ebn 30689 (2, [], (pi [pc 103, pc 107])) (ebn 30683 (0, [((61), m8)], sst) ebe ebe) ebe)))) (ebn 30847 (0, [((109), m8)], sst) (ebn 30757 (6, [], (pi [pc 17])) (ebn 30713 (2, [], (pi [pc 59, pc 3])) (ebn 30703 (4, [], (pi [pr 2 [] (sp 4 16 [m8, m8] (sp 7 36 [m8, (cp 23), m8] st ov) ov)])) (ebn 30697 (8, [], (pi [pc 79])) ebe ebe) ebe) (ebn 30743 (0, [((71), m8)], sst) (ebn 30731 (0, [((79), m8)], sst) ebe ebe) ebe)) (ebn 30799 (0, [((19), m8)], sst) (ebn 30781 (6, [], (pi [pc 41])) (ebn 30761 (0, [((19), m8)], sst) ebe ebe) ebe) (ebn 30841 (8, [], (pi [pc 43])) (ebn 30827 (0, [((29), m8)], sst) ebe ebe) ebe))) (ebn 31159 (4, [], (pi [pc 23])) (ebn 30929 (0, [((157), m8)], sst) (ebn 30881 (2, [], (pi [pc 37])) (ebn 30857 (0, [((59), m8)], sst) ebe ebe) ebe) (ebn 31091 (4, [], (pi [pc 61])) (ebn 30949 (6, [], (pi [pc 701])) ebe ebe) ebe)) (ebn 32959 (0, [((23), m8)], sst) (ebn 31457 (0, [((83), m8)], sst) (ebn 31211 (0, [((23), m8)], sst) ebe ebe) ebe) (ebn 38917 (6, [], (pi [pc 19])) ebe ebe))))))

private theorem sub3_ok :
    checkTwoPrimeTree 141 39760 20163 true [139, 23, 17, 13, 11, 3] [{ p := 139, e := 12, fixed := false }, { p := 23, e := 4, fixed := true }, { p := 17, e := 10, fixed := false }, { p := 13, e := 6, fixed := true }, { p := 11, e := 16, fixed := false }, { p := 3, e := 28, fixed := false }] 9 sub3 = true :=
  rfl

noncomputable def s11Tree : SecondLargestTree :=
  (ssp 0 12 [m8, m3, m8] (ssp 2 10 [] sub0 sub1) (ssp 2 10 [] sub2 sub3))

theorem s11Tree_ok :
    checkTwoPrimeTree 141 39760 20163 true [139, 23, 17, 13, 11, 3] [{ p := 139, e := 4, fixed := false }, { p := 23, e := 4, fixed := true }, { p := 17, e := 8, fixed := false }, { p := 13, e := 6, fixed := true }, { p := 11, e := 16, fixed := false }, { p := 3, e := 28, fixed := false }] 11 s11Tree = true :=
  (local_twoPrime_ssp (local_twoPrime_ssp sub0_ok sub1_ok rfl) (local_twoPrime_ssp sub2_ok sub3_ok rfl) rfl)

end UALBF.QPN.SecondLargest.FourthLargest29Cert
