import Quasiperfect.Kernel.SecondLargestCore
/-! Pure-kernel shard 2 for FourthLargest29Cert (32768 wheel pts). -/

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
  (sw 0 0 0 0 58650 117299 11 (ebn 58867 (0, [((37), m8)], sst) (ebn 58763 (4, [], (pi [pr 2 [] (sp 7 36 [m8, (cp 23), m8] st ov), pc 43, pc 3, pc 5, pc 251, pc 3, pc 17])) (ebn 58703 (0, [((47), m8)], sst) (ebn 58687 (4, [], (ssp 6 36 [m8, (cp 23), m8] (pi []) (pi [pc 41]))) (ebn 58661 (6, [], (ssp 6 36 [m8, (cp 23), m8] (pi [pc 5, pc 59]) (pi [pc 3]))) (ebn 58657 (8, [], (ssp 6 36 [m8, (cp 23), m8] (pi [pr 8 [] (sp 2 16 [(cp 23), m8, m8] (sp 6 28 [m8, (cp 19), m8, (cy 5 5), m8] st ov) ov), pc 3, pc 53]) (pi [pc 3, pc 11321, pc 7, pc 3]))) (ebn 58651 (0, [((89), m8)], sst) ebe ebe) ebe) (ebn 58679 (2, [], (ssp 6 36 [m8, (cp 23), m8] (ssp 0 6 [(cp 11)] (pi []) (pi [])) (ssp 0 6 [(cp 11)] (pi []) (pi [])))) (ebn 58673 (0, [((23), m8)], sst) ebe ebe) ebe)) (ebn 58697 (0, [((79), m8)], sst) (ebn 58693 (6, [], (ssp 6 36 [m8, (cp 23), m8] (pi []) (pi [pc 3]))) (ebn 58691 (0, [((19), m8)], sst) ebe ebe) ebe) (ebn 58699 (4, [], (ssp 6 36 [m8, (cp 23), m8] (pi [pc 331]) (pi [pc 3]))) ebe ebe))) (ebn 58739 (0, [((151), m8)], sst) (ebn 58727 (2, [], (ssp 6 36 [m8, (cp 23), m8] (pi [pc 5, pr 4 [] (sp 1 12 [(cp 11), (cy 7 1877), (cp 19), (cp 23)] st ov), pc 3, pc 7, pc 107]) (pi [pc 5, pc 11, pc 3, pr 6 [] (sp 1 12 [(cp 11), (cy 7 1877), (cp 19), (cp 23)] st ov), pc 17]))) (ebn 58717 (0, [((71), m8)], sst) (ebn 58711 (4, [], (ssp 6 36 [m8, (cp 23), m8] (pi [pc 59]) (pi [pc 13]))) ebe ebe) ebe) (ebn 58733 (6, [], (pi [pc 3, pc 11, pc 5, pc 3, pc 37, pc 13, pc 3, pc 5, pr 4 [] (sp 7 36 [m8, (cp 23), m8] st ov), pc 3, pc 17, pr 8 [] (sp 7 36 [m8, (cp 23), m8] st ov), pc 3, pc 7])) ebe ebe)) (ebn 58757 (6, [], (pi [pc 13, pc 3, pc 19, pc 5, pc 3, pc 61, pc 11, pc 3])) (ebn 58753 (0, [((41), m8)], sst) (ebn 58741 (6, [], (pi [pc 7, pc 3, pc 23, pc 5, pc 3, pc 17, pc 11, pc 3, pc 5, pr 4 [] (sp 7 36 [m8, (cp 23), m8] st ov), pc 3])) ebe ebe) ebe) (ebn 58759 (0, [((67), m8)], sst) ebe ebe)))) (ebn 58819 (0, [((131), m8)], sst) (ebn 58787 (4, [], (pi [pc 3, pc 37, pc 5, pc 3, pr 2 [] (sp 7 36 [m8, (cp 23), m8] st ov)])) (ebn 58777 (0, [((53), m8)], sst) (ebn 58771 (4, [], (pi [pc 11, pc 5, pc 3, pc 7, pc 43, pc 3])) (ebn 58769 (0, [((17), m8)], sst) ebe ebe) ebe) (ebn 58783 (0, [((29), m8)], sst) (ebn 58781 (0, [((43), m8)], sst) ebe ebe) ebe)) (ebn 58811 (0, [((23), m8)], sst) (ebn 58801 (0, [((127), m8)], sst) (ebn 58789 (6, [], (pi [pc 89, pc 11, pc 3, pc 29, pc 5])) ebe ebe) ebe) (ebn 58813 (0, [((103), m8)], sst) ebe ebe))) (ebn 58841 (0, [((29), m8)], sst) (ebn 58831 (4, [], (pi [pc 3, pc 139, pc 5])) (ebn 58829 (0, [((89), m8)], sst) (ebn 58823 (0, [((59), m8)], sst) ebe ebe) ebe) (ebn 58837 (0, [((17), m8)], sst) ebe ebe)) (ebn 58853 (0, [((229), m8)], sst) (ebn 58847 (0, [((83), m8)], sst) (ebn 58843 (0, [((19), m8)], sst) ebe ebe) ebe) (ebn 58859 (0, [((71), m8)], sst) ebe ebe))))) (ebn 59047 (0, [((137), m8)], sst) (ebn 58943 (2, [], (pi [pc 47, pr 4 [] (sp 7 36 [m8, (cp 23), m8] st ov)])) (ebn 58913 (2, [], (pi [pc 101, pc 3])) (ebn 58879 (0, [((97), m8)], sst) (ebn 58873 (0, [((113), m8)], sst) (ebn 58871 (0, [((17), m8)], sst) ebe ebe) ebe) (ebn 58901 (6, [], (pi [pc 3, pr 2 [] (sp 7 36 [m8, (cp 23), m8] st ov)])) (ebn 58889 (2, [], (pi [pr 4 [] (sp 7 36 [m8, (cp 23), m8] (sp 1 8 [m8, m8] st ov) ov), pr 6 [] (sp 7 36 [m8, (cp 23), m8] st ov)])) ebe ebe) ebe)) (ebn 58937 (2, [], (pi [pc 17, pc 19])) (ebn 58931 (0, [((31), m8)], sst) (ebn 58921 (8, [], (pi [pc 271, pc 3])) ebe ebe) ebe) (ebn 58939 (0, [((17), m8)], sst) ebe ebe))) (ebn 58991 (2, [], (pi [pc 11, pc 41])) (ebn 58963 (4, [], (pi [pr 2 [] (sp 7 36 [m8, (cp 23), m8] st ov)])) (ebn 58957 (0, [((19), m8)], sst) (ebn 58951 (0, [((167), m8)], sst) ebe ebe) ebe) (ebn 58987 (0, [((61), m8)], sst) ebe ebe)) (ebn 59027 (0, [((67), m8)], sst) (ebn 59009 (2, [], (pi [pc 463, pc 71])) (ebn 58997 (6, [], (pi [pc 3, pc 139])) ebe ebe) ebe) (ebn 59029 (6, [], (pi [pc 31])) ebe ebe)))) (ebn 59687 (0, [((17), m8)], sst) (ebn 59141 (6, [], (pi [pr 8 [] (sp 7 36 [m8, (cp 23), m8] st ov)])) (ebn 59099 (0, [((113), m8)], sst) (ebn 59089 (0, [((37), m8)], sst) (ebn 59063 (2, [], (pi [pr 6 [] (sp 7 36 [m8, (cp 23), m8] (sp 1 10 [(cp 11), (cy 7 127), (cp 19)] st ov) ov)])) ebe ebe) ebe) (ebn 59131 (0, [((29), m8)], sst) (ebn 59123 (4, [], (pi [pc 599])) ebe ebe) ebe)) (ebn 59327 (0, [((41), m8)], sst) (ebn 59231 (0, [((61), m8)], sst) (ebn 59179 (0, [((23), m8)], sst) ebe ebe) ebe) (ebn 59363 (0, [((23), m8)], sst) ebe ebe))) (ebn 62501 (6, [], (pi [pc 613])) (ebn 60503 (0, [((17), m8)], sst) (ebn 60143 (0, [((137), m8)], sst) (ebn 60107 (4, [], (pi [pc 1223])) ebe ebe) ebe) (ebn 62123 (0, [((23), m8)], sst) ebe ebe)) (ebn 63619 (0, [((113), m8)], sst) (ebn 63347 (4, [], (pi [pc 67])) (ebn 63101 (0, [((89), m8)], sst) ebe ebe) ebe) (ebn 66587 (4, [], (pi [pr 4 [] (sp 7 36 [m8, (cp 23), m8] st ov)])) ebe ebe)))))))

private theorem sub0_ok :
    checkTwoPrimeTree 75 11248 5775 true [73, 23, 19, 13, 11, 3] [{ p := 73, e := 8, fixed := false }, { p := 23, e := 4, fixed := true }, { p := 19, e := 16, fixed := false }, { p := 13, e := 6, fixed := true }, { p := 11, e := 16, fixed := false }, { p := 3, e := 28, fixed := false }] 12 sub0 = true :=
  rfl

private noncomputable def sub1 : SecondLargestTree :=
  (sw 0 0 0 0 58705 117409 11 (ebn 58939 (0, [((17), m8)], sst) (ebn 58819 (0, [((131), m8)], sst) (ebn 58769 (0, [((17), m8)], sst) (ebn 58741 (6, [], (ssp 6 36 [m8, (cp 23), m8] (pi [pc 5]) (pi [pr 2 [] ov]))) (ebn 58727 (2, [], (ssp 6 36 [m8, (cp 23), m8] (ssp 0 12 [(cp 11), (cy 7 1877), (cp 19), (cp 23)] (pi []) (pi [pc 3])) (ssp 0 12 [(cp 11), (cy 7 1877), (cp 19), (cp 23)] (pi [pc 7]) (pi [pc 7])))) (ebn 58717 (0, [((71), m8)], sst) (ebn 58711 (4, [], (ssp 6 36 [m8, (cp 23), m8] (pi [pc 41, pc 31, pc 3, pc 47]) (pi [pc 5, pc 73, pc 3, pc 3343]))) ebe ebe) ebe) (ebn 58739 (0, [((151), m8)], sst) (ebn 58733 (6, [], (ssp 6 36 [m8, (cp 23), m8] (pi [pc 491]) (pi [pc 5]))) ebe ebe) ebe)) (ebn 58759 (0, [((67), m8)], sst) (ebn 58757 (6, [], (ssp 6 36 [m8, (cp 23), m8] (pi []) (pi [pc 3]))) (ebn 58753 (0, [((41), m8)], sst) ebe ebe) ebe) (ebn 58763 (4, [], (ssp 6 36 [m8, (cp 23), m8] (pi []) (pi [pc 3]))) ebe ebe))) (ebn 58787 (4, [], (pi [pc 7, pc 3, pc 17, pc 421, pc 3, pc 13, pc 137, pc 3, pr 2 [] (sp 7 36 [m8, (cp 23), m8] st ov), pc 5, pc 3, pr 6 [] (sp 7 36 [m8, (cp 23), m8] st ov), pr 4 [] (sp 7 36 [m8, (cp 23), m8] st ov)])) (ebn 58781 (0, [((43), m8)], sst) (ebn 58777 (0, [((53), m8)], sst) (ebn 58771 (4, [], (ssp 6 36 [m8, (cp 23), m8] (pi []) (pi []))) ebe ebe) ebe) (ebn 58783 (0, [((29), m8)], sst) ebe ebe)) (ebn 58811 (0, [((23), m8)], sst) (ebn 58801 (0, [((127), m8)], sst) (ebn 58789 (6, [], (pi [pc 7, pr 4 [] (sp 7 36 [m8, (cp 23), m8] st ov), pc 3, pc 11, pc 881, pc 3, pc 19, pc 5, pc 3, pr 2 [] (sp 7 36 [m8, (cp 23), m8] st ov), pr 8 [] (sp 7 36 [m8, (cp 23), m8] st ov), pc 3, pc 5])) ebe ebe) ebe) (ebn 58813 (0, [((103), m8)], sst) ebe ebe)))) (ebn 58871 (0, [((17), m8)], sst) (ebn 58843 (0, [((19), m8)], sst) (ebn 58831 (4, [], (pi [pr 6 [] (sp 7 36 [m8, (cp 23), m8] st ov), pc 3, pc 17, pc 5, pc 3, pc 7])) (ebn 58829 (0, [((89), m8)], sst) (ebn 58823 (0, [((59), m8)], sst) ebe ebe) ebe) (ebn 58841 (0, [((29), m8)], sst) (ebn 58837 (0, [((17), m8)], sst) ebe ebe) ebe)) (ebn 58859 (0, [((71), m8)], sst) (ebn 58853 (0, [((229), m8)], sst) (ebn 58847 (0, [((83), m8)], sst) ebe ebe) ebe) (ebn 58867 (0, [((37), m8)], sst) ebe ebe))) (ebn 58901 (6, [], (pi [pc 23, pc 3, pr 2 [] (sp 7 36 [m8, (cp 23), m8] st ov)])) (ebn 58889 (2, [], (pi [pc 919, pc 17, pc 3, pc 13])) (ebn 58879 (0, [((97), m8)], sst) (ebn 58873 (0, [((113), m8)], sst) ebe ebe) ebe) (ebn 58897 (8, [], (pi [pc 479, pc 23, pc 3])) ebe ebe)) (ebn 58921 (8, [], (pi [pc 3, pr 2 [] (sp 7 36 [m8, (cp 23), m8] st ov), pc 31])) (ebn 58913 (2, [], (pi [pc 5, pc 3, pc 19])) (ebn 58907 (4, [], (pi [pc 3, pc 67])) ebe ebe) ebe) (ebn 58937 (2, [], (pi [pc 3, pc 5, pr 6 [] (sp 7 36 [m8, (cp 23), m8] st (sp 1 16 [m8, m8, (cy 3 7), (pm 2311), m8, m8] st ov))])) ebe ebe))))) (ebn 59153 (0, [((149), m8)], sst) (ebn 59029 (6, [], (pi [pc 31])) (ebn 58987 (0, [((61), m8)], sst) (ebn 58963 (4, [], (pi [pc 41, pc 19])) (ebn 58951 (0, [((167), m8)], sst) (ebn 58943 (2, [], (pi [pr 6 [] (sp 7 36 [m8, (cp 23), m8] (sp 1 6 [(cp 11)] st ov) ov), pc 3])) ebe ebe) ebe) (ebn 58973 (0, [((17), m8)], sst) (ebn 58967 (2, [], (pi [pc 7, pc 1301])) ebe ebe) ebe)) (ebn 59021 (6, [], (pi [pc 97])) (ebn 59009 (2, [], (pi [pr 2 [] (sp 7 36 [m8, (cp 23), m8] (sp 1 8 [m8, m8] st ov) ov), pr 4 [] (sp 7 36 [m8, (cp 23), m8] st (sp 1 8 [m8, m8] st ov))])) (ebn 58997 (6, [], (pi [pc 227])) ebe ebe) ebe) (ebn 59027 (0, [((67), m8)], sst) ebe ebe))) (ebn 59071 (0, [((19), m8)], sst) (ebn 59057 (0, [((73), m8)], sst) (ebn 59041 (0, [((17), m8)], sst) (ebn 59039 (0, [((43), m8)], sst) ebe ebe) ebe) (ebn 59063 (2, [], (pi [pc 3, pr 4 [] (sp 7 36 [m8, (cp 23), m8] st (sp 1 10 [(cp 11), (cy 7 127), (cp 19)] st ov))])) ebe ebe)) (ebn 59123 (4, [], (pi [pc 269])) (ebn 59119 (4, [], (pi [pc 23])) (ebn 59113 (8, [], (pi [pr 8 [] (sp 7 36 [m8, (cp 23), m8] st ov)])) ebe ebe) ebe) (ebn 59149 (6, [], (pi [pc 2081])) ebe ebe)))) (ebn 59663 (2, [], (pi [pr 8 [] (sp 7 36 [m8, (cp 23), m8] st ov)])) (ebn 59317 (0, [((23), m8)], sst) (ebn 59261 (0, [((19), m8)], sst) (ebn 59201 (0, [((53), m8)], sst) (ebn 59173 (0, [((47), m8)], sst) ebe ebe) ebe) (ebn 59287 (0, [((101), m8)], sst) ebe ebe)) (ebn 59603 (0, [((19), m8)], sst) (ebn 59453 (6, [], (pi [pc 17])) (ebn 59347 (0, [((17), m8)], sst) ebe ebe) ebe) (ebn 59629 (6, [], (pi [pc 1181])) ebe ebe))) (ebn 60149 (6, [], (pi [pr 2 [] (sp 7 36 [m8, (cp 23), m8] st ov)])) (ebn 59879 (2, [], (pi [pc 433])) (ebn 59783 (0, [((191), m8)], sst) (ebn 59749 (0, [((149), m8)], sst) ebe ebe) ebe) (ebn 60041 (2, [], (pi [pc 29])) ebe ebe)) (ebn 69829 (6, [], (pi [pc 401])) (ebn 65609 (2, [], (pi [pr 4 [] (sp 7 36 [m8, (cp 23), m8] (sp 1 16 [m8, m8, (cp 73), (cp 23), m8, m8] st ov) ov)])) (ebn 63751 (0, [((37), m8)], sst) ebe ebe) ebe) (ebn 71887 (4, [], (pi [pr 6 [] (sp 7 36 [m8, (cp 23), m8] st ov)])) ebe ebe)))))))

private theorem sub1_ok :
    checkTwoPrimeTree 75 11248 5775 true [73, 23, 19, 13, 11, 3] [{ p := 73, e := 8, fixed := false }, { p := 23, e := 4, fixed := true }, { p := 19, e := 16, fixed := false }, { p := 13, e := 40, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 3, e := 28, fixed := false }] 12 sub1 = true :=
  rfl

noncomputable def s2Tree : SecondLargestTree :=
  (ssp 3 40 [m3, m8, m8, m3, (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), m3, m8, m8, m3] sub0 sub1)

theorem s2Tree_ok :
    checkTwoPrimeTree 75 11248 5775 true [73, 23, 19, 13, 11, 3] [{ p := 73, e := 8, fixed := false }, { p := 23, e := 4, fixed := true }, { p := 19, e := 16, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 3, e := 28, fixed := false }] 13 s2Tree = true :=
  (local_twoPrime_ssp sub0_ok sub1_ok rfl)

end UALBF.QPN.SecondLargest.FourthLargest29Cert
