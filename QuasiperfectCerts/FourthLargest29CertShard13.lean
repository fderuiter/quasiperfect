import Quasiperfect.Kernel.SecondLargestCore
/-! Pure-kernel shard 13 for FourthLargest29Cert (32768 wheel pts). -/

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
  (sw 0 0 0 0 30704 61408 10 (ebn 30787 (0, [((17), m8)], sst) (ebn 30743 (0, [((71), m8)], sst) (ebn 30727 (4, [], (pi [pc 3, pc 37, pc 17, pc 3, pc 127, pc 5, pc 3, pc 43, pc 5897, pc 3, pc 5, pc 53, pc 3, pc 1381])) (ebn 30713 (2, [], (ssp 0 16 [m8, m8, (cy 3 7), (cp 23), m8, m8] (ssp 6 36 [m8, (cp 23), m8] (pi []) (pi [])) (ssp 6 36 [m8, (cp 23), m8] (pi [pc 3]) (pi [pc 107])))) (ebn 30707 (4, [], (ssp 6 36 [m8, (cp 23), m8] (pi [pc 61]) (pi [pc 3, pc 17]))) ebe ebe) (ebn 30721 (0, [((31), m8)], sst) ebe ebe)) (ebn 30733 (0, [((73), m8)], sst) (ebn 30731 (0, [((79), m8)], sst) ebe ebe) (ebn 30739 (0, [((59), m8)], sst) ebe ebe))) (ebn 30763 (4, [], (pi [pc 3, pc 5, pc 43])) (ebn 30757 (6, [], (pi [pc 1759, pr 8 [] (sp 7 36 [m8, (cp 23), m8] st ov), pc 3])) (ebn 30749 (0, [((97), m8)], sst) ebe ebe) (ebn 30761 (0, [((19), m8)], sst) ebe ebe)) (ebn 30773 (6, [], (pi [pc 19, pc 3])) (ebn 30769 (0, [((29), m8)], sst) ebe ebe) (ebn 30781 (6, [], (pi [pc 103])) ebe ebe)))) (ebn 30881 (2, [], (pi [pr 4 [] (sp 1 10 [m8, m8, (cy 3 7)] (sp 7 36 [m8, (cp 23), m8] st ov) ov)])) (ebn 30817 (8, [], (pi [pc 3])) (ebn 30799 (0, [((19), m8)], sst) (ebn 30791 (0, [((41), m8)], sst) ebe ebe) (ebn 30803 (4, [], (pi [pc 3])) ebe ebe)) (ebn 30847 (0, [((109), m8)], sst) (ebn 30827 (0, [((29), m8)], sst) ebe ebe) (ebn 30869 (6, [], (pi [pr 4 [] (sp 7 36 [m8, (cp 23), m8] st ov)])) ebe ebe))) (ebn 31211 (0, [((23), m8)], sst) (ebn 30941 (6, [], (pi [pc 223])) (ebn 30889 (0, [((17), m8)], sst) ebe ebe) (ebn 30949 (6, [], (pi [pc 29])) ebe ebe)) (ebn 49831 (4, [], (pi [pr 6 [] ov])) (ebn 33763 (0, [((19), m8)], sst) ebe ebe) ebe)))))

private theorem sub0_ok :
    checkTwoPrimeTree 141 39760 20163 true [139, 23, 17, 13, 11, 3] [{ p := 139, e := 4, fixed := true }, { p := 23, e := 12, fixed := false }, { p := 17, e := 8, fixed := true }, { p := 13, e := 6, fixed := true }, { p := 11, e := 16, fixed := false }, { p := 3, e := 28, fixed := false }] 9 sub0 = true :=
  rfl

private noncomputable def sub1 : SecondLargestTree :=
  (sw 0 0 0 0 30704 61408 10 (ebn 30827 (0, [((29), m8)], sst) (ebn 30761 (0, [((19), m8)], sst) (ebn 30733 (0, [((73), m8)], sst) (ebn 30721 (0, [((31), m8)], sst) (ebn 30713 (2, [], (ssp 0 16 [m8, m8, (cy 3 7), (cp 23), m8, m8] (ssp 3 16 [m8, m8] (ssp 6 36 [m8, (cp 23), m8] (pi []) (pi [])) (ssp 6 36 [m8, (cp 23), m8] (pi [pr 4 [] (sp 3 18 [(cy 3 7), (cy 17 103)] st (sp 6 28 [m8, (cy 3 7), m8, (cy 5 5), m8] st ov))]) (pi []))) (ssp 3 16 [m8, m8] (ssp 6 36 [m8, (cp 23), m8] (pi []) (pi [])) (ssp 6 36 [m8, (cp 23), m8] (pi []) (pi []))))) (ebn 30707 (4, [], (ssp 3 16 [m8, m8] (ssp 6 36 [m8, (cp 23), m8] (pi [pc 7]) (pi [pc 5])) (ssp 6 36 [m8, (cp 23), m8] (pi [pc 5]) (pi [pc 5, pc 3])))) ebe ebe) ebe) (ebn 30731 (0, [((79), m8)], sst) (ebn 30727 (4, [], (ssp 3 16 [m8, m8] (pi [pc 3, pc 5, pr 4 [] (sp 7 36 [m8, (cp 23), m8] st ov), pc 3, pc 563, pc 6101, pc 3, pc 7, pc 37, pc 3, pc 773, pc 5, pc 3, pc 41]) (pi [pc 3, pc 7, pr 8 [] (sp 7 36 [m8, (cp 23), m8] st ov), pc 3, pc 5, pc 13, pc 3, pc 23, pc 7, pc 3, pr 2 [] (sp 7 36 [m8, (cp 23), m8] st ov), pr 4 [] (sp 7 36 [m8, (cp 23), m8] st ov), pc 3]))) ebe ebe) ebe)) (ebn 30749 (0, [((97), m8)], sst) (ebn 30743 (0, [((71), m8)], sst) (ebn 30739 (0, [((59), m8)], sst) ebe ebe) ebe) (ebn 30757 (6, [], (pi [pc 13, pc 5, pc 3, pc 31, pr 6 [] (sp 4 16 [m8, m8] st ov), pc 3, pc 5])) ebe ebe))) (ebn 30791 (0, [((41), m8)], sst) (ebn 30773 (6, [], (pi [pc 11, pc 3, pc 97, pr 4 [] (sp 4 16 [m8, m8] st (sp 7 36 [m8, (cp 23), m8] st ov)), pc 3])) (ebn 30769 (0, [((29), m8)], sst) (ebn 30763 (4, [], (pi [pc 3, pc 37, pc 11, pc 3, pc 83, pc 19])) ebe ebe) ebe) (ebn 30787 (0, [((17), m8)], sst) (ebn 30781 (6, [], (pi [pr 8 [] (sp 4 16 [m8, m8] (sp 7 36 [m8, (cp 23), m8] st ov) ov), pc 3, pc 5])) ebe ebe) ebe)) (ebn 30809 (2, [], (pi [pr 6 [] (sp 1 16 [m8, m8, (cy 3 7), (cp 23), m8, m8] (sp 4 16 [m8, m8] (sp 7 36 [m8, (cp 23), m8] st ov) ov) ov), pc 5, pc 3])) (ebn 30803 (4, [], (pi [pr 4 [] ov, pr 6 [] (sp 4 16 [m8, m8] st ov), pc 3])) (ebn 30799 (0, [((19), m8)], sst) ebe ebe) ebe) (ebn 30817 (8, [], (pi [pc 23, pc 3])) ebe ebe)))) (ebn 30977 (2, [], (pi [pr 6 [] (sp 1 16 [m8, m8, (cy 3 7), (cp 11), m8, m8] st (sp 4 16 [m8, m8] st (sp 7 36 [m8, (cp 23), m8] st ov)))])) (ebn 30881 (2, [], (pi [pc 313])) (ebn 30857 (0, [((59), m8)], sst) (ebn 30853 (6, [], (pi [pc 19, pc 5])) (ebn 30847 (0, [((109), m8)], sst) ebe ebe) ebe) (ebn 30871 (4, [], (pi [pc 3, pc 47])) (ebn 30869 (6, [], (pi [pc 79])) ebe ebe) ebe)) (ebn 30967 (0, [((173), m8)], sst) (ebn 30907 (0, [((31), m8)], sst) (ebn 30893 (6, [], (pi [pr 6 [] (sp 4 16 [m8, m8] st ov)])) ebe ebe) ebe) (ebn 30971 (4, [], (pi [pc 19])) ebe ebe))) (ebn 31169 (0, [((71), m8)], sst) (ebn 31019 (4, [], (pi [pc 313])) (ebn 30997 (0, [((139), m8)], sst) (ebn 30991 (0, [((17), m8)], sst) ebe ebe) ebe) (ebn 31049 (0, [((61), m8)], sst) ebe ebe)) (ebn 34117 (0, [((109), m8)], sst) (ebn 31987 (0, [((29), m8)], sst) (ebn 31177 (8, [], (pi [pr 2 [] (sp 4 16 [m8, m8] st ov)])) ebe ebe) ebe) (ebn 45007 (4, [], (pi [pc 23])) ebe ebe))))))

private theorem sub1_ok :
    checkTwoPrimeTree 141 39760 20163 true [139, 23, 17, 13, 11, 3] [{ p := 139, e := 4, fixed := true }, { p := 23, e := 12, fixed := false }, { p := 17, e := 10, fixed := false }, { p := 13, e := 6, fixed := true }, { p := 11, e := 16, fixed := false }, { p := 3, e := 28, fixed := false }] 9 sub1 = true :=
  rfl

private noncomputable def sub2 : SecondLargestTree :=
  (sw 0 0 0 0 30704 61408 10 (ebn 30799 (0, [((19), m8)], sst) (ebn 30743 (0, [((71), m8)], sst) (ebn 30727 (4, [], (pi [pr 8 [] (sp 7 36 [m8, (cp 23), m8] st ov), pc 3, pc 5573, pc 5, pc 3, pr 4 [] (sp 7 36 [m8, (cp 23), m8] st ov), pc 17, pc 3, pc 5, pc 3253, pc 3, pc 13, pc 29, pc 3])) (ebn 30713 (2, [], (ssp 0 16 [m8, m8, (cy 3 7), (cp 23), m8, m8] (ssp 6 36 [m8, (cp 23), m8] (pi []) (pi [])) (ssp 6 36 [m8, (cp 23), m8] (pi [pr 4 [] ov]) (pi [pc 3])))) (ebn 30707 (4, [], (ssp 6 36 [m8, (cp 23), m8] (pi [pc 73]) (pi [pc 3, pc 11]))) ebe ebe) (ebn 30721 (0, [((31), m8)], sst) ebe ebe)) (ebn 30733 (0, [((73), m8)], sst) (ebn 30731 (0, [((79), m8)], sst) ebe ebe) (ebn 30739 (0, [((59), m8)], sst) ebe ebe))) (ebn 30763 (4, [], (pi [pr 4 [] (sp 7 36 [m8, (cp 23), m8] st ov), pc 3])) (ebn 30757 (6, [], (pi [pr 4 [] (sp 7 36 [m8, (cp 23), m8] st ov), pc 3, pc 5])) (ebn 30749 (0, [((97), m8)], sst) ebe ebe) (ebn 30761 (0, [((19), m8)], sst) ebe ebe)) (ebn 30773 (6, [], (pi [pc 3])) (ebn 30769 (0, [((29), m8)], sst) ebe ebe) (ebn 30787 (0, [((17), m8)], sst) ebe ebe)))) (ebn 30907 (0, [((31), m8)], sst) (ebn 30827 (0, [((29), m8)], sst) (ebn 30809 (2, [], (pi [pc 3, pc 1483])) (ebn 30803 (4, [], (pi [pc 3])) ebe ebe) (ebn 30817 (8, [], (pi [pc 3])) ebe ebe)) (ebn 30847 (0, [((109), m8)], sst) (ebn 30841 (8, [], (pi [pr 4 [] ov])) ebe ebe) (ebn 30853 (6, [], (pi [])) ebe ebe))) (ebn 31027 (0, [((19), m8)], sst) (ebn 30941 (6, [], (pi [pc 23])) (ebn 30917 (0, [((43), m8)], sst) ebe ebe) (ebn 30949 (6, [], (pi [pr 6 [] ov])) ebe ebe)) (ebn 31729 (8, [], (pi [pc 17])) (ebn 31579 (0, [((23), m8)], sst) ebe ebe) (ebn 54193 (8, [], (pi [pr 4 [] (sp 7 36 [m8, (cp 23), m8] st ov)])) ebe ebe))))))

private theorem sub2_ok :
    checkTwoPrimeTree 141 39760 20163 true [139, 23, 17, 13, 11, 3] [{ p := 139, e := 12, fixed := false }, { p := 23, e := 12, fixed := false }, { p := 17, e := 8, fixed := true }, { p := 13, e := 6, fixed := true }, { p := 11, e := 16, fixed := false }, { p := 3, e := 28, fixed := false }] 9 sub2 = true :=
  rfl

private noncomputable def sub3 : SecondLargestTree :=
  (sw 0 0 0 0 30704 61408 10 (ebn 30847 (0, [((109), m8)], sst) (ebn 30763 (4, [], (pi [pc 19, pc 31, pc 3, pc 7, pc 883, pc 3, pr 2 [] (sp 4 16 [m8, m8] st (sp 7 36 [m8, (cp 23), m8] st ov))])) (ebn 30733 (0, [((73), m8)], sst) (ebn 30721 (0, [((31), m8)], sst) (ebn 30713 (2, [], (ssp 0 16 [m8, m8, (cy 3 7), (cp 23), m8, m8] (ssp 3 16 [m8, m8] (ssp 6 36 [m8, (cp 23), m8] (pi [pc 8867]) (pi [])) (ssp 6 36 [m8, (cp 23), m8] (pi [pc 9413]) (pi []))) (ssp 3 16 [m8, m8] (ssp 6 36 [m8, (cp 23), m8] (pi [pc 3]) (pi [])) (ssp 6 36 [m8, (cp 23), m8] (pi [pc 3]) (pi []))))) (ebn 30707 (4, [], (ssp 3 16 [m8, m8] (ssp 6 36 [m8, (cp 23), m8] (pi [pr 2 [] ov]) (pi [pc 7])) (ssp 6 36 [m8, (cp 23), m8] (pi [pr 6 [] (sp 3 18 [(cy 3 7), (cy 17 103)] st (sp 6 28 [m8, (cy 3 7), m8, (cy 5 5), m8] st ov))]) (pi [pc 977])))) ebe ebe) ebe) (ebn 30731 (0, [((79), m8)], sst) (ebn 30727 (4, [], (ssp 3 16 [m8, m8] (pi [pc 3, pc 5, pc 37, pc 3, pr 6 [] (sp 7 36 [m8, (cp 23), m8] st ov), pc 13, pc 3, pc 191, pr 6 [] (sp 7 36 [m8, (cp 23), m8] st ov), pc 3, pc 31, pc 5, pc 3, pc 7]) (pi [pc 5, pc 3, pc 11, pc 41, pc 3, pc 5, pc 101, pc 3, pc 7, pr 4 [] (sp 7 36 [m8, (cp 23), m8] st ov), pc 3, pc 19, pc 113, pc 3]))) ebe ebe) ebe)) (ebn 30749 (0, [((97), m8)], sst) (ebn 30743 (0, [((71), m8)], sst) (ebn 30739 (0, [((59), m8)], sst) ebe ebe) ebe) (ebn 30761 (0, [((19), m8)], sst) (ebn 30757 (6, [], (pi [pc 3, pc 11, pc 271, pc 3, pc 1373, pc 4027, pc 3, pc 17])) ebe ebe) ebe))) (ebn 30799 (0, [((19), m8)], sst) (ebn 30781 (6, [], (pi [pc 11, pc 3, pc 13, pr 4 [] (sp 4 16 [m8, m8] st (sp 7 36 [m8, (cp 23), m8] st ov))])) (ebn 30773 (6, [], (pi [pc 3, pc 11, pr 8 [] (sp 4 16 [m8, m8] st ov), pc 3, pr 6 [] (sp 4 16 [m8, m8] st (sp 7 36 [m8, (cp 23), m8] st ov))])) (ebn 30769 (0, [((29), m8)], sst) ebe ebe) ebe) (ebn 30791 (0, [((41), m8)], sst) (ebn 30787 (0, [((17), m8)], sst) ebe ebe) ebe)) (ebn 30817 (8, [], (pi [pc 3, pr 4 [] (sp 4 16 [m8, m8] st (sp 7 36 [m8, (cp 23), m8] st ov))])) (ebn 30809 (2, [], (pi [pc 5, pc 3, pc 157, pr 4 [] (sp 1 16 [m8, m8, (cy 3 7), (cp 23), m8, m8] st (sp 4 16 [m8, m8] st (sp 7 36 [m8, (cp 23), m8] st ov)))])) (ebn 30803 (4, [], (pi [pc 59, pr 4 [] (sp 4 16 [m8, m8] st ov)])) ebe ebe) ebe) (ebn 30839 (2, [], (pi [pc 5, pc 41])) (ebn 30827 (0, [((29), m8)], sst) ebe ebe) ebe)))) (ebn 31193 (2, [], (pi [pr 2 [] (sp 1 10 [m8, m8, (cy 3 271)] st (sp 4 16 [m8, m8] st ov))])) (ebn 30881 (2, [], (pi [pc 37, pr 4 [] (sp 1 10 [m8, m8, (cy 3 7)] st (sp 4 16 [m8, m8] st ov))])) (ebn 30859 (4, [], (pi [pc 5])) (ebn 30853 (6, [], (pi [pc 3])) (ebn 30851 (4, [], (pi [pc 3, pc 89])) ebe ebe) ebe) (ebn 30871 (4, [], (pi [pc 659, pc 3])) (ebn 30869 (6, [], (pi [pr 4 [] (sp 4 16 [m8, m8] (sp 7 36 [m8, (cp 23), m8] st ov) ov)])) ebe ebe) ebe)) (ebn 30913 (0, [((19), m8)], sst) (ebn 30911 (2, [], (pi [pc 607])) (ebn 30889 (0, [((17), m8)], sst) ebe ebe) ebe) (ebn 31117 (0, [((29), m8)], sst) (ebn 30971 (4, [], (pi [pc 89])) ebe ebe) ebe))) (ebn 31673 (0, [((19), m8)], sst) (ebn 31379 (4, [], (pi [pr 4 [] (sp 4 16 [m8, m8] (sp 7 36 [m8, (cp 23), m8] st ov) ov)])) (ebn 31219 (4, [], (pi [pc 37])) (ebn 31217 (0, [((19), m8)], sst) ebe ebe) ebe) (ebn 31667 (4, [], (pi [pc 313])) (ebn 31417 (0, [((89), m8)], sst) ebe ebe) ebe)) (ebn 32719 (4, [], (pi [pr 4 [] ov])) (ebn 32243 (0, [((19), m8)], sst) (ebn 31687 (4, [], (pi [pr 2 [] (sp 4 16 [m8, m8] st ov)])) ebe ebe) ebe) (ebn 36667 (0, [((37), m8)], sst) (ebn 33151 (4, [], (pi [pc 71])) ebe ebe) ebe))))))

private theorem sub3_ok :
    checkTwoPrimeTree 141 39760 20163 true [139, 23, 17, 13, 11, 3] [{ p := 139, e := 12, fixed := false }, { p := 23, e := 12, fixed := false }, { p := 17, e := 10, fixed := false }, { p := 13, e := 6, fixed := true }, { p := 11, e := 16, fixed := false }, { p := 3, e := 28, fixed := false }] 9 sub3 = true :=
  rfl

noncomputable def s13Tree : SecondLargestTree :=
  (ssp 0 12 [m8, m3, m8] (ssp 2 10 [] sub0 sub1) (ssp 2 10 [] sub2 sub3))

theorem s13Tree_ok :
    checkTwoPrimeTree 141 39760 20163 true [139, 23, 17, 13, 11, 3] [{ p := 139, e := 4, fixed := false }, { p := 23, e := 12, fixed := false }, { p := 17, e := 8, fixed := false }, { p := 13, e := 6, fixed := true }, { p := 11, e := 16, fixed := false }, { p := 3, e := 28, fixed := false }] 11 s13Tree = true :=
  (local_twoPrime_ssp (local_twoPrime_ssp sub0_ok sub1_ok rfl) (local_twoPrime_ssp sub2_ok sub3_ok rfl) rfl)

end UALBF.QPN.SecondLargest.FourthLargest29Cert
