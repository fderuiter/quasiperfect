import Quasiperfect.Kernel.SecondLargestCore
/-! Pure-kernel shard 3 for FourthLargest29Cert (32768 wheel pts). -/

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
  (sw 0 0 0 0 59189 118378 11 (ebn 59399 (2, [], (pi [pc 47, pc 5, pc 3])) (ebn 59291 (0, [((211), m8)], sst) (ebn 59237 (0, [((37), m8)], sst) (ebn 59209 (8, [], (ssp 6 36 [m8, (cp 23), m8] (pi [pc 3]) (pi [pc 149]))) (ebn 59203 (0, [((73), m8)], sst) (ebn 59201 (0, [((53), m8)], sst) (ebn 59197 (6, [], (ssp 6 36 [m8, (cp 23), m8] (pi [pc 3, pc 23, pc 5]) (pi [pc 11971, pc 3, pc 499]))) ebe ebe) ebe) (ebn 59207 (2, [], (ssp 6 36 [m8, (cp 23), m8] (ssp 0 10 [(cp 11), (cy 7 7), (cp 73)] (pi [pc 5]) (pi [pc 3])) (ssp 0 10 [(cp 11), (cy 7 7), (cp 73)] (pi [pr 4 [] ov]) (pi [pc 7])))) ebe ebe)) (ebn 59231 (0, [((61), m8)], sst) (ebn 59221 (6, [], (ssp 6 36 [m8, (cp 23), m8] (pi [pr 6 [] (sp 2 16 [(cp 23), m8, m8] st ov)]) (pi [pc 3]))) (ebn 59219 (4, [], (ssp 6 36 [m8, (cp 23), m8] (pi [pc 43]) (pi [pc 757]))) ebe ebe) ebe) (ebn 59233 (8, [], (ssp 6 36 [m8, (cp 23), m8] (pi []) (pi []))) ebe ebe))) (ebn 59261 (0, [((19), m8)], sst) (ebn 59249 (0, [((179), m8)], sst) (ebn 59243 (4, [], (ssp 6 36 [m8, (cp 23), m8] (pi [pc 5]) (pi [pc 7]))) (ebn 59239 (4, [], (ssp 6 36 [m8, (cp 23), m8] (pi [pc 6719]) (pi [pc 3]))) ebe ebe) ebe) (ebn 59251 (0, [((193), m8)], sst) ebe ebe)) (ebn 59281 (8, [], (pi [pc 5, pc 13, pc 3, pc 17, pc 11, pc 3, pc 103, pc 19, pc 3, pc 7, pc 5, pc 3])) (ebn 59273 (2, [], (ssp 6 36 [m8, (cp 23), m8] (pi [pc 3, pr 2 [] (sp 1 16 [m8, m8, (cy 3 7), (cp 23), m8, m8] st ov), pc 43, pc 3, pc 5]) (pi [pc 19, pc 5, pc 3, pr 2 [] (sp 1 16 [m8, m8, (cy 3 7), (cp 23), m8, m8] st ov), pc 11]))) (ebn 59263 (4, [], (ssp 6 36 [m8, (cp 23), m8] (pi []) (pi [pc 167]))) ebe ebe) ebe) (ebn 59287 (0, [((101), m8)], sst) ebe ebe)))) (ebn 59347 (0, [((17), m8)], sst) (ebn 59321 (0, [((137), m8)], sst) (ebn 59309 (0, [((127), m8)], sst) (ebn 59303 (0, [((31), m8)], sst) (ebn 59299 (0, [((19), m8)], sst) ebe ebe) ebe) (ebn 59317 (0, [((23), m8)], sst) ebe ebe)) (ebn 59333 (6, [], (pi [pc 71, pc 11, pc 3, pc 29, pc 47])) (ebn 59329 (0, [((79), m8)], sst) (ebn 59327 (0, [((41), m8)], sst) ebe ebe) ebe) (ebn 59341 (6, [], (pi [pc 29, pc 3, pc 5, pc 7, pc 3])) ebe ebe))) (ebn 59369 (2, [], (pi [pc 659, pr 6 [] (sp 7 36 [m8, (cp 23), m8] (sp 1 16 [m8, m8, (cy 3 7), (cp 23), m8, m8] st ov) ov), pc 3, pc 5, pr 4 [] (sp 7 36 [m8, (cp 23), m8] st (sp 1 16 [m8, m8, (cy 3 7), (cp 23), m8, m8] st ov))])) (ebn 59359 (4, [], (pi [pc 3, pc 17, pc 11])) (ebn 59357 (6, [], (pi [pc 17, pc 13, pc 3, pr 2 [] (sp 7 36 [m8, (cp 23), m8] st ov)])) (ebn 59351 (2, [], (pi [pc 7, pc 751, pc 3, pc 197, pr 4 [] (sp 7 36 [m8, (cp 23), m8] st (sp 1 6 [(cy 5 5)] st ov))])) ebe ebe) ebe) (ebn 59363 (0, [((23), m8)], sst) ebe ebe)) (ebn 59387 (4, [], (pi [pc 3, pc 37, pc 7])) (ebn 59383 (0, [((43), m8)], sst) (ebn 59377 (8, [], (pi [pc 181, pc 3613, pc 3])) ebe ebe) ebe) (ebn 59393 (2, [], (pi [pc 3, pc 47, pc 359])) ebe ebe))))) (ebn 59629 (6, [], (pi [pc 19])) (ebn 59467 (4, [], (pi [pc 3, pr 6 [] (sp 7 36 [m8, (cp 23), m8] st ov)])) (ebn 59429 (0, [((67), m8)], sst) (ebn 59413 (0, [((19), m8)], sst) (ebn 59407 (4, [], (pi [pr 4 [] ov, pc 11, pc 3])) (ebn 59401 (0, [((191), m8)], sst) ebe ebe) ebe) (ebn 59419 (4, [], (pi [pc 3, pc 11, pc 43])) ebe ebe)) (ebn 59459 (0, [((37), m8)], sst) (ebn 59453 (6, [], (pi [pc 19, pc 5])) (ebn 59441 (2, [], (pi [pc 23, pc 3])) ebe ebe) ebe) (ebn 59461 (0, [((97), m8)], sst) ebe ebe))) (ebn 59497 (8, [], (pi [pc 5, pc 149])) (ebn 59489 (0, [((19), m8)], sst) (ebn 59473 (8, [], (pi [pc 13, pc 653])) (ebn 59471 (2, [], (pi [pc 1171, pr 4 [] (sp 7 36 [m8, (cp 23), m8] st ov)])) ebe ebe) ebe) (ebn 59491 (0, [((41), m8)], sst) ebe ebe)) (ebn 59569 (0, [((71), m8)], sst) (ebn 59557 (6, [], (pi [pr 2 [] (sp 7 36 [m8, (cp 23), m8] st ov)])) (ebn 59539 (4, [], (pi [pr 2 [] (sp 7 36 [m8, (cp 23), m8] st ov)])) ebe ebe) ebe) (ebn 59611 (4, [], (pi [pc 2069])) ebe ebe)))) (ebn 59909 (0, [((139), m8)], sst) (ebn 59819 (0, [((41), m8)], sst) (ebn 59771 (4, [], (pi [pc 941])) (ebn 59663 (2, [], (pi [pc 29])) (ebn 59639 (0, [((23), m8)], sst) ebe ebe) ebe) (ebn 59779 (4, [], (pi [pr 6 [] (sp 7 36 [m8, (cp 23), m8] st ov)])) ebe ebe)) (ebn 59881 (0, [((233), m8)], sst) (ebn 59863 (4, [], (pi [pc 47])) (ebn 59831 (0, [((19), m8)], sst) ebe ebe) ebe) (ebn 59903 (0, [((37), m8)], sst) ebe ebe))) (ebn 60583 (0, [((47), m8)], sst) (ebn 60239 (0, [((59), m8)], sst) (ebn 60043 (0, [((97), m8)], sst) (ebn 59923 (0, [((31), m8)], sst) ebe ebe) ebe) (ebn 60383 (2, [], (pi [pc 29])) ebe ebe)) (ebn 63373 (0, [((127), m8)], sst) (ebn 61843 (4, [], (pi [pr 2 [] (sp 7 36 [m8, (cp 23), m8] st ov)])) (ebn 60649 (8, [], (pi [pr 4 [] ov])) ebe ebe) ebe) (ebn 72053 (6, [], (pi [pr 4 [] ov])) ebe ebe)))))))

private theorem sub0_ok :
    checkTwoPrimeTree 75 11248 5775 true [73, 23, 19, 13, 11, 3] [{ p := 73, e := 8, fixed := false }, { p := 23, e := 12, fixed := false }, { p := 19, e := 16, fixed := false }, { p := 13, e := 6, fixed := true }, { p := 11, e := 16, fixed := false }, { p := 3, e := 28, fixed := false }] 12 sub0 = true :=
  rfl

private noncomputable def sub1 : SecondLargestTree :=
  (sw 0 0 0 0 59245 118489 11 (ebn 59447 (2, [], (pi [pc 11, pc 3, pc 29])) (ebn 59351 (2, [], (pi [pc 113, pc 13, pc 3, pr 4 [] (sp 7 36 [m8, (cp 23), m8] st ov), pc 5, pc 3, pc 7, pc 37, pc 3, pc 5, pc 241])) (ebn 59303 (0, [((31), m8)], sst) (ebn 59273 (2, [], (ssp 6 36 [m8, (cp 23), m8] (ssp 0 16 [m8, m8, (cy 3 7), (cp 23), m8, m8] (pi [pc 7]) (pi [pc 3])) (ssp 0 16 [m8, m8, (cy 3 7), (cp 23), m8, m8] (pi [pc 3]) (pi [pc 7])))) (ebn 59261 (0, [((19), m8)], sst) (ebn 59251 (0, [((193), m8)], sst) (ebn 59249 (0, [((179), m8)], sst) ebe ebe) ebe) (ebn 59263 (4, [], (ssp 6 36 [m8, (cp 23), m8] (pi [pr 6 [] ov]) (pi [pc 2207]))) ebe ebe)) (ebn 59291 (0, [((211), m8)], sst) (ebn 59287 (0, [((101), m8)], sst) (ebn 59281 (8, [], (ssp 6 36 [m8, (cp 23), m8] (pi [pc 5]) (pi [pc 23]))) ebe ebe) ebe) (ebn 59299 (0, [((19), m8)], sst) ebe ebe))) (ebn 59329 (0, [((79), m8)], sst) (ebn 59321 (0, [((137), m8)], sst) (ebn 59317 (0, [((23), m8)], sst) (ebn 59309 (0, [((127), m8)], sst) ebe ebe) ebe) (ebn 59327 (0, [((41), m8)], sst) ebe ebe)) (ebn 59341 (6, [], (pi [pc 1297, pc 3, pc 17, pc 5, pc 3, pc 2689, pc 11, pc 3, pc 5, pc 19, pc 3])) (ebn 59333 (6, [], (pi [pc 5, pc 3, pr 4 [] (sp 7 36 [m8, (cp 23), m8] st ov), pr 6 [] (sp 7 36 [m8, (cp 23), m8] st ov), pc 3, pc 5, pc 37, pc 3, pc 43, pc 233, pc 3, pc 11, pc 7])) ebe ebe) (ebn 59347 (0, [((17), m8)], sst) ebe ebe)))) (ebn 59401 (0, [((191), m8)], sst) (ebn 59377 (8, [], (pi [pr 4 [] (sp 7 36 [m8, (cp 23), m8] st ov), pc 3, pc 859, pc 7, pc 3])) (ebn 59363 (0, [((23), m8)], sst) (ebn 59359 (4, [], (pi [pc 3, pc 17, pc 23, pc 3, pc 5, pr 4 [] (sp 7 36 [m8, (cp 23), m8] st ov), pc 3, pc 31])) (ebn 59357 (6, [], (pi [pc 3, pr 6 [] (sp 7 36 [m8, (cp 23), m8] st ov), pc 7, pc 3, pc 5, pc 389, pc 3])) ebe ebe) ebe) (ebn 59369 (2, [], (pi [pc 5, pc 2179, pc 3, pc 373, pc 1049, pc 3, pc 13, pc 19])) ebe ebe)) (ebn 59393 (2, [], (pi [pc 5, pc 3, pc 53, pc 1279, pc 3, pc 5])) (ebn 59387 (4, [], (pi [pc 3, pc 19, pc 5, pc 3, pr 2 [] (sp 7 36 [m8, (cp 23), m8] st ov)])) (ebn 59383 (0, [((43), m8)], sst) ebe ebe) ebe) (ebn 59399 (2, [], (pi [pr 6 [] ov, pc 3, pc 5, pc 7, pc 3, pc 4513])) ebe ebe))) (ebn 59429 (0, [((67), m8)], sst) (ebn 59417 (2, [], (pi [pc 3, pc 11, pc 41, pc 3, pc 5])) (ebn 59413 (0, [((19), m8)], sst) (ebn 59407 (4, [], (pi [pc 11, pc 3, pc 331, pc 13])) ebe ebe) ebe) (ebn 59419 (4, [], (pi [pc 7, pc 3, pc 19, pc 2579])) ebe ebe)) (ebn 59441 (2, [], (pi [pc 19, pc 3, pc 5, pc 139])) (ebn 59431 (0, [((103), m8)], sst) ebe ebe) (ebn 59443 (4, [], (pi [pc 1321, pc 3, pc 13])) ebe ebe))))) (ebn 59677 (0, [((83), m8)], sst) (ebn 59519 (0, [((53), m8)], sst) (ebn 59473 (8, [], (pi [pc 47, pc 3, pc 491])) (ebn 59467 (4, [], (pi [pr 4 [] ov, pc 3, pc 1733])) (ebn 59459 (0, [((37), m8)], sst) (ebn 59453 (6, [], (pi [pc 3, pc 11, pc 439])) ebe ebe) ebe) (ebn 59471 (2, [], (pi [pc 11, pc 17])) ebe ebe)) (ebn 59497 (8, [], (pi [pc 499, pc 3])) (ebn 59489 (0, [((19), m8)], sst) (ebn 59483 (0, [((17), m8)], sst) ebe ebe) ebe) (ebn 59503 (0, [((157), m8)], sst) ebe ebe))) (ebn 59611 (4, [], (pi [pc 1051])) (ebn 59597 (0, [((61), m8)], sst) (ebn 59593 (0, [((23), m8)], sst) (ebn 59531 (0, [((59), m8)], sst) ebe ebe) ebe) (ebn 59603 (0, [((19), m8)], sst) ebe ebe)) (ebn 59623 (0, [((109), m8)], sst) (ebn 59617 (8, [], (pi [pc 23])) ebe ebe) (ebn 59671 (4, [], (pi [pc 107])) ebe ebe)))) (ebn 60661 (6, [], (pi [pc 17])) (ebn 59809 (8, [], (pi [pc 79])) (ebn 59777 (0, [((23), m8)], sst) (ebn 59747 (4, [], (pi [pc 607])) (ebn 59743 (4, [], (pi [pc 419])) ebe ebe) ebe) (ebn 59791 (4, [], (pi [pc 643])) ebe ebe)) (ebn 60223 (4, [], (pi [pc 1609])) (ebn 60029 (6, [], (pi [pr 4 [] ov])) (ebn 59953 (0, [((167), m8)], sst) ebe ebe) ebe) (ebn 60391 (0, [((131), m8)], sst) ebe ebe))) (ebn 61777 (0, [((163), m8)], sst) (ebn 61181 (0, [((193), m8)], sst) (ebn 60679 (4, [], (pi [pr 2 [] (sp 7 36 [m8, (cp 23), m8] st ov)])) (ebn 60677 (0, [((47), m8)], sst) ebe ebe) ebe) (ebn 61349 (0, [((31), m8)], sst) ebe ebe)) (ebn 63359 (0, [((17), m8)], sst) (ebn 63197 (6, [], (pi [pc 17])) ebe ebe) (ebn 118399 (4, [], (pi [pr 2 [] (sp 7 36 [m8, (cp 23), m8] st (sp 0 6 [(cp 11)] st ov))])) ebe ebe)))))))

private theorem sub1_ok :
    checkTwoPrimeTree 75 11248 5775 true [73, 23, 19, 13, 11, 3] [{ p := 73, e := 8, fixed := false }, { p := 23, e := 12, fixed := false }, { p := 19, e := 16, fixed := false }, { p := 13, e := 40, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 3, e := 28, fixed := false }] 12 sub1 = true :=
  rfl

noncomputable def s3Tree : SecondLargestTree :=
  (ssp 3 40 [m3, m8, m8, m3, (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), m3, m8, m8, m3] sub0 sub1)

theorem s3Tree_ok :
    checkTwoPrimeTree 75 11248 5775 true [73, 23, 19, 13, 11, 3] [{ p := 73, e := 8, fixed := false }, { p := 23, e := 12, fixed := false }, { p := 19, e := 16, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 3, e := 28, fixed := false }] 13 s3Tree = true :=
  (local_twoPrime_ssp sub0_ok sub1_ok rfl)

end UALBF.QPN.SecondLargest.FourthLargest29Cert
