import Quasiperfect.Kernel.SecondLargestCore
/-! Pure-kernel shard 14 for FourthLargest29Cert (65536 wheel pts). -/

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
  (sw 0 0 0 0 30719 61438 11 (ebn 30809 (2, [], (pi [pc 3, pr 2 [] (sp 1 16 [m8, m8, (cy 3 7), (cp 23), m8, m8] st ov), pr 4 [] (sp 1 16 [m8, m8, (cy 3 7), (cp 23), m8, m8] st (sp 7 36 [m8, (cp 23), m8] st ov))])) (ebn 30761 (0, [((19), m8)], sst) (ebn 30739 (0, [((59), m8)], sst) (ebn 30731 (0, [((79), m8)], sst) (ebn 30727 (4, [], (ssp 6 36 [m8, (cp 23), m8] (pi []) (pi [pc 3]))) (ebn 30721 (0, [((31), m8)], sst) ebe ebe) ebe) (ebn 30733 (0, [((73), m8)], sst) ebe ebe)) (ebn 30749 (0, [((97), m8)], sst) (ebn 30743 (0, [((71), m8)], sst) ebe ebe) (ebn 30757 (6, [], (pi [pc 17, pc 3, pc 5, pc 7, pc 3])) ebe ebe))) (ebn 30787 (0, [((17), m8)], sst) (ebn 30773 (6, [], (pi [pc 3, pc 11])) (ebn 30769 (0, [((29), m8)], sst) (ebn 30763 (4, [], (pi [pc 5, pc 3, pc 107, pc 7])) ebe ebe) ebe) (ebn 30781 (6, [], (pi [pc 7, pc 3])) ebe ebe)) (ebn 30799 (0, [((19), m8)], sst) (ebn 30791 (0, [((41), m8)], sst) ebe ebe) (ebn 30803 (4, [], (pi [pc 43, pc 17])) ebe ebe)))) (ebn 30931 (4, [], (pi [pr 4 [] ov])) (ebn 30847 (0, [((109), m8)], sst) (ebn 30839 (2, [], (pi [pc 3, pc 181])) (ebn 30829 (6, [], (pi [pr 2 [] ov])) (ebn 30827 (0, [((29), m8)], sst) ebe ebe) ebe) (ebn 30841 (8, [], (pi [pc 7])) ebe ebe)) (ebn 30857 (0, [((59), m8)], sst) (ebn 30851 (4, [], (pi [pr 2 [] (sp 7 36 [m8, (cp 23), m8] st ov)])) ebe ebe) (ebn 30859 (4, [], (pi [pc 2153])) ebe ebe))) (ebn 30983 (2, [], (pi [pr 4 [] (sp 1 4 [] st ov)])) (ebn 30967 (0, [((173), m8)], sst) (ebn 30949 (6, [], (pi [pc 227])) ebe ebe) (ebn 30973 (0, [((47), m8)], sst) ebe ebe)) (ebn 31289 (0, [((67), m8)], sst) (ebn 30997 (0, [((139), m8)], sst) ebe ebe) (ebn 31513 (8, [], (pi [pc 1087])) ebe ebe))))))

private theorem sub0_ok :
    checkTwoPrimeTree 141 39760 20163 true [139, 23, 17, 13, 11, 3] [{ p := 139, e := 4, fixed := true }, { p := 23, e := 12, fixed := false }, { p := 17, e := 8, fixed := true }, { p := 13, e := 40, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 3, e := 28, fixed := false }] 9 sub0 = true :=
  rfl

private noncomputable def sub1 : SecondLargestTree :=
  (sw 0 0 0 0 30719 61438 11 (ebn 30809 (2, [], (pi [pc 5, pr 4 [] (sp 1 16 [m8, m8, (cy 3 7), (cp 23), m8, m8] (sp 4 16 [m8, m8] st ov) ov), pc 3, pr 4 [] (sp 1 16 [m8, m8, (cy 3 7), (cp 23), m8, m8] st (sp 4 16 [m8, m8] st ov)), pc 19])) (ebn 30761 (0, [((19), m8)], sst) (ebn 30739 (0, [((59), m8)], sst) (ebn 30731 (0, [((79), m8)], sst) (ebn 30727 (4, [], (ssp 3 16 [m8, m8] (ssp 6 36 [m8, (cp 23), m8] (pi []) (pi [pc 5573])) (ssp 6 36 [m8, (cp 23), m8] (pi [pc 1783]) (pi [pc 7])))) (ebn 30721 (0, [((31), m8)], sst) ebe ebe) ebe) (ebn 30733 (0, [((73), m8)], sst) ebe ebe)) (ebn 30749 (0, [((97), m8)], sst) (ebn 30743 (0, [((71), m8)], sst) ebe ebe) (ebn 30757 (6, [], (pi [pr 4 [] ov, pc 3, pr 2 [] (sp 4 16 [m8, m8] (sp 7 36 [m8, (cp 23), m8] st ov) ov), pc 43, pc 3, pc 19, pc 5, pc 3, pc 29, pr 6 [] (sp 4 16 [m8, m8] st ov), pc 3, pc 5, pc 619, pc 3, pr 2 [] (sp 4 16 [m8, m8] st (sp 7 36 [m8, (cp 23), m8] st ov))])) ebe ebe))) (ebn 30787 (0, [((17), m8)], sst) (ebn 30773 (6, [], (pi [pc 3, pc 13, pr 8 [] (sp 4 16 [m8, m8] (sp 7 36 [m8, (cp 23), m8] st ov) ov), pc 3, pr 6 [] (sp 4 16 [m8, m8] st ov), pc 5, pc 3, pc 157])) (ebn 30769 (0, [((29), m8)], sst) (ebn 30763 (4, [], (pi [pr 4 [] ov, pc 13, pc 3, pc 5, pc 11, pc 3, pc 7, pr 8 [] (sp 4 16 [m8, m8] st ov), pc 3, pr 6 [] (sp 4 16 [m8, m8] st (sp 7 36 [m8, (cp 23), m8] st ov)), pc 431])) ebe ebe) ebe) (ebn 30781 (6, [], (pi [pc 3, pc 31, pc 5, pc 3, pc 61])) ebe ebe)) (ebn 30799 (0, [((19), m8)], sst) (ebn 30791 (0, [((41), m8)], sst) ebe ebe) (ebn 30803 (4, [], (pi [pc 1733, pc 821, pc 3])) ebe ebe)))) (ebn 30871 (4, [], (pi [pc 5, pc 59])) (ebn 30841 (8, [], (pi [pr 2 [] ov, pc 149])) (ebn 30829 (6, [], (pi [pc 3, pc 17])) (ebn 30827 (0, [((29), m8)], sst) (ebn 30817 (8, [], (pi [pr 4 [] ov, pc 19, pc 3])) ebe ebe) ebe) (ebn 30839 (2, [], (pi [pc 349, pc 3, pc 733])) ebe ebe)) (ebn 30853 (6, [], (pi [pc 3, pc 251])) (ebn 30851 (4, [], (pi [pc 23, pc 19])) ebe ebe) (ebn 30859 (4, [], (pi [pr 6 [] ov, pc 3])) ebe ebe))) (ebn 31289 (0, [((67), m8)], sst) (ebn 31001 (0, [((29), m8)], sst) (ebn 30889 (0, [((17), m8)], sst) (ebn 30887 (0, [((67), m8)], sst) ebe ebe) ebe) (ebn 31013 (6, [], (pi [pc 1181])) ebe ebe)) (ebn 31597 (0, [((19), m8)], sst) (ebn 31529 (0, [((41), m8)], sst) ebe ebe) (ebn 34039 (4, [], (pi [pr 2 [] ov])) ebe ebe))))))

private theorem sub1_ok :
    checkTwoPrimeTree 141 39760 20163 true [139, 23, 17, 13, 11, 3] [{ p := 139, e := 4, fixed := true }, { p := 23, e := 12, fixed := false }, { p := 17, e := 10, fixed := false }, { p := 13, e := 40, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 3, e := 28, fixed := false }] 9 sub1 = true :=
  rfl

private noncomputable def sub2 : SecondLargestTree :=
  (sw 0 0 0 0 30719 61438 11 (ebn 30827 (0, [((29), m8)], sst) (ebn 30763 (4, [], (pi [pc 3, pr 6 [] (sp 7 36 [m8, (cp 23), m8] st ov), pc 43, pc 3])) (ebn 30739 (0, [((59), m8)], sst) (ebn 30731 (0, [((79), m8)], sst) (ebn 30727 (4, [], (ssp 6 36 [m8, (cp 23), m8] (pi []) (pi [pc 23]))) (ebn 30721 (0, [((31), m8)], sst) ebe ebe) ebe) (ebn 30733 (0, [((73), m8)], sst) ebe ebe)) (ebn 30757 (6, [], (pi [pc 3, pr 2 [] (sp 7 36 [m8, (cp 23), m8] st ov), pc 1109, pc 3, pr 6 [] (sp 7 36 [m8, (cp 23), m8] st ov)])) (ebn 30749 (0, [((97), m8)], sst) (ebn 30743 (0, [((71), m8)], sst) ebe ebe) ebe) (ebn 30761 (0, [((19), m8)], sst) ebe ebe))) (ebn 30791 (0, [((41), m8)], sst) (ebn 30781 (6, [], (pi [pc 3, pr 2 [] (sp 7 36 [m8, (cp 23), m8] st ov)])) (ebn 30773 (6, [], (pi [pc 3, pc 29, pc 5])) (ebn 30769 (0, [((29), m8)], sst) ebe ebe) ebe) (ebn 30787 (0, [((17), m8)], sst) ebe ebe)) (ebn 30809 (2, [], (pi [pc 3, pc 5, pc 43])) (ebn 30803 (4, [], (pi [pc 7, pc 3])) ebe ebe) (ebn 30817 (8, [], (pi [pc 3])) ebe ebe)))) (ebn 30929 (0, [((157), m8)], sst) (ebn 30857 (0, [((59), m8)], sst) (ebn 30847 (0, [((109), m8)], sst) (ebn 30841 (8, [], (pi [pc 19])) (ebn 30839 (2, [], (pi [pc 2129, pr 6 [] (sp 1 6 [(cy 5 61)] st ov)])) ebe ebe) ebe) (ebn 30851 (4, [], (pi [pr 2 [] (sp 7 36 [m8, (cp 23), m8] st ov)])) ebe ebe)) (ebn 30913 (0, [((19), m8)], sst) (ebn 30893 (6, [], (pi [pr 4 [] ov])) (ebn 30883 (0, [((89), m8)], sst) ebe ebe) ebe) (ebn 30923 (0, [((17), m8)], sst) ebe ebe))) (ebn 31333 (6, [], (pi [pc 73])) (ebn 31039 (4, [], (pi [pc 83])) (ebn 31007 (0, [((101), m8)], sst) (ebn 30973 (0, [((47), m8)], sst) ebe ebe) ebe) (ebn 31151 (2, [], (pi [pr 2 [] (sp 1 18 [(cy 5 5), (cy 7 7), (cp 13), (cp 23), (pm 4759), (cp 13), (cy 17 1021)] st (sp 7 36 [m8, (cp 23), m8] st ov))])) ebe ebe)) (ebn 31481 (2, [], (pi [pc 401])) (ebn 31357 (6, [], (pi [pc 109])) ebe ebe) (ebn 34417 (0, [((127), m8)], sst) ebe ebe))))))

private theorem sub2_ok :
    checkTwoPrimeTree 141 39760 20163 true [139, 23, 17, 13, 11, 3] [{ p := 139, e := 12, fixed := false }, { p := 23, e := 12, fixed := false }, { p := 17, e := 8, fixed := true }, { p := 13, e := 40, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 3, e := 28, fixed := false }] 9 sub2 = true :=
  rfl

private noncomputable def sub3 : SecondLargestTree :=
  (sw 0 0 0 0 30719 61438 11 (ebn 30829 (6, [], (pi [pc 31, pc 137, pc 3])) (ebn 30769 (0, [((29), m8)], sst) (ebn 30743 (0, [((71), m8)], sst) (ebn 30731 (0, [((79), m8)], sst) (ebn 30727 (4, [], (ssp 3 16 [m8, m8] (ssp 6 36 [m8, (cp 23), m8] (pi []) (pi [pc 5])) (ssp 6 36 [m8, (cp 23), m8] (pi []) (pi [pc 5])))) (ebn 30721 (0, [((31), m8)], sst) ebe ebe) ebe) (ebn 30739 (0, [((59), m8)], sst) (ebn 30733 (0, [((73), m8)], sst) ebe ebe) ebe)) (ebn 30761 (0, [((19), m8)], sst) (ebn 30757 (6, [], (pi [pc 3, pc 5, pr 4 [] (sp 4 16 [m8, m8] (sp 7 36 [m8, (cp 23), m8] st ov) ov), pc 3, pc 53, pc 23, pc 3, pc 67, pc 617, pc 3, pc 7, pc 5, pc 3, pc 71, pc 19])) (ebn 30749 (0, [((97), m8)], sst) ebe ebe) ebe) (ebn 30763 (4, [], (pi [pc 3, pc 5, pc 7, pc 3, pc 79, pc 11, pc 3, pc 17, pc 19, pc 3, pc 41, pc 5])) ebe ebe))) (ebn 30799 (0, [((19), m8)], sst) (ebn 30787 (0, [((17), m8)], sst) (ebn 30781 (6, [], (pi [pc 109, pc 113, pc 3, pc 5, pc 251, pc 3])) (ebn 30773 (6, [], (pi [pc 5, pc 3, pr 4 [] (sp 4 16 [m8, m8] st ov), pr 6 [] (sp 4 16 [m8, m8] st ov), pc 3, pc 5, pc 7])) ebe ebe) ebe) (ebn 30791 (0, [((41), m8)], sst) ebe ebe)) (ebn 30817 (8, [], (pi [pc 5, pc 29])) (ebn 30809 (2, [], (pi [pc 43, pc 5, pc 3, pr 6 [] (sp 1 16 [m8, m8, (cy 3 7), (cp 23), m8, m8] st (sp 4 16 [m8, m8] (sp 7 36 [m8, (cp 23), m8] st ov) ov)), pr 4 [] (sp 1 16 [m8, m8, (cy 3 7), (cp 23), m8, m8] st (sp 4 16 [m8, m8] st (sp 7 36 [m8, (cp 23), m8] st ov)))])) (ebn 30803 (4, [], (pi [pc 5, pc 3, pc 463, pc 29])) ebe ebe) ebe) (ebn 30827 (0, [((29), m8)], sst) ebe ebe)))) (ebn 30941 (6, [], (pi [pc 139])) (ebn 30889 (0, [((17), m8)], sst) (ebn 30847 (0, [((109), m8)], sst) (ebn 30841 (8, [], (pi [pc 11, pr 4 [] (sp 4 16 [m8, m8] st (sp 7 36 [m8, (cp 23), m8] st ov))])) (ebn 30839 (2, [], (pi [pc 3, pc 5, pc 19])) ebe ebe) ebe) (ebn 30857 (0, [((59), m8)], sst) (ebn 30851 (4, [], (pi [pc 401])) ebe ebe) ebe)) (ebn 30929 (0, [((157), m8)], sst) (ebn 30911 (2, [], (pi [pc 7, pr 6 [] (sp 1 6 [(cy 5 5)] st (sp 4 16 [m8, m8] st (sp 7 36 [m8, (cp 23), m8] st ov)))])) (ebn 30893 (6, [], (pi [pr 8 [] (sp 4 16 [m8, m8] (sp 7 36 [m8, (cp 23), m8] st ov) ov)])) ebe ebe) ebe) (ebn 30931 (4, [], (pi [pr 6 [] (sp 4 16 [m8, m8] st ov)])) ebe ebe))) (ebn 31081 (8, [], (pi [pc 89])) (ebn 31013 (6, [], (pi [pc 31])) (ebn 31001 (0, [((29), m8)], sst) (ebn 30967 (0, [((173), m8)], sst) ebe ebe) ebe) (ebn 31067 (0, [((47), m8)], sst) ebe ebe)) (ebn 31351 (0, [((107), m8)], sst) (ebn 31279 (0, [((31), m8)], sst) (ebn 31153 (8, [], (pi [pc 19])) ebe ebe) ebe) (ebn 32479 (4, [], (pi [pc 29])) ebe ebe))))))

private theorem sub3_ok :
    checkTwoPrimeTree 141 39760 20163 true [139, 23, 17, 13, 11, 3] [{ p := 139, e := 12, fixed := false }, { p := 23, e := 12, fixed := false }, { p := 17, e := 10, fixed := false }, { p := 13, e := 40, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 3, e := 28, fixed := false }] 9 sub3 = true :=
  rfl

noncomputable def s14Tree : SecondLargestTree :=
  (ssp 0 12 [m8, m3, m8] (ssp 2 10 [] sub0 sub1) (ssp 2 10 [] sub2 sub3))

theorem s14Tree_ok :
    checkTwoPrimeTree 141 39760 20163 true [139, 23, 17, 13, 11, 3] [{ p := 139, e := 4, fixed := false }, { p := 23, e := 12, fixed := false }, { p := 17, e := 8, fixed := false }, { p := 13, e := 40, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 3, e := 28, fixed := false }] 11 s14Tree = true :=
  (local_twoPrime_ssp (local_twoPrime_ssp sub0_ok sub1_ok rfl) (local_twoPrime_ssp sub2_ok sub3_ok rfl) rfl)

end UALBF.QPN.SecondLargest.FourthLargest29Cert
