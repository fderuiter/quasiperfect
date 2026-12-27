import Quasiperfect.Kernel.SecondLargestCore
/-! Pure-kernel shard 10 for FourthLargest29Cert (32768 wheel pts). -/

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
  (sw 0 0 0 0 30139 60277 10 (ebn 30211 (4, [], (pi [])) (ebn 30181 (6, [], (pi [pr 6 [] ov])) (ebn 30167 (0, [((97), m8)], sst) (ebn 30157 (0, [((53), m8)], sst) (ebn 30143 (0, [((43), m8)], sst) ebe ebe) (ebn 30161 (2, [], (ssp 0 8 [m8, m8] (pi [pr 2 [] ov]) (pi [pc 3]))) ebe ebe)) (ebn 30179 (0, [((103), m8)], sst) (ebn 30169 (8, [], (pi [pc 3923])) ebe ebe) ebe)) (ebn 30197 (6, [], (pi [pc 5])) (ebn 30193 (0, [((109), m8)], sst) (ebn 30187 (4, [], (pi [])) ebe ebe) ebe) (ebn 30209 (0, [((17), m8)], sst) (ebn 30203 (4, [], (pi [])) ebe ebe) ebe))) (ebn 30343 (0, [((19), m8)], sst) (ebn 30293 (6, [], (pi [pc 29])) (ebn 30257 (0, [((79), m8)], sst) (ebn 30229 (0, [((19), m8)], sst) ebe ebe) ebe) (ebn 30323 (4, [], (pi [pr 2 [] ov])) (ebn 30319 (4, [], (pi [pc 89])) ebe ebe) ebe)) (ebn 30439 (0, [((61), m8)], sst) (ebn 30409 (0, [((47), m8)], sst) (ebn 30377 (0, [((37), m8)], sst) ebe ebe) ebe) (ebn 30881 (2, [], (pi [pr 4 [] (sp 1 10 [m8, m8, (cy 3 7)] st ov)])) (ebn 30661 (6, [], (pi [pc 43])) ebe ebe) ebe)))))

private theorem sub0_ok :
    checkTwoPrimeTree 141 39760 20163 true [139, 23, 17, 13, 11, 3] [{ p := 139, e := 4, fixed := true }, { p := 23, e := 12, fixed := false }, { p := 17, e := 8, fixed := true }, { p := 13, e := 40, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 3, e := 12, fixed := true }] 9 sub0 = true :=
  rfl

private noncomputable def sub1 : SecondLargestTree :=
  (sw 0 0 0 0 30139 60277 10 (ebn 30229 (0, [((19), m8)], sst) (ebn 30193 (0, [((109), m8)], sst) (ebn 30169 (8, [], (pi [pc 19, pc 263, pc 3, pc 3847, pc 5, pc 3, pc 13, pc 23, pc 3, pc 5, pc 4177, pc 3, pc 17, pc 179])) (ebn 30161 (2, [], (ssp 0 8 [m8, m8] (ssp 3 16 [m8, m8] (pi []) (pi [pc 3])) (ssp 3 16 [m8, m8] (pi []) (pi [pc 17])))) (ebn 30157 (0, [((53), m8)], sst) (ebn 30143 (0, [((43), m8)], sst) ebe ebe) ebe) (ebn 30167 (0, [((97), m8)], sst) ebe ebe)) (ebn 30181 (6, [], (pi [pc 5, pc 3, pc 67, pc 7, pc 3, pc 5, pc 179])) (ebn 30179 (0, [((103), m8)], sst) ebe ebe) (ebn 30187 (4, [], (pi [pc 7, pc 3, pc 5, pr 8 [] (sp 4 16 [m8, m8] st ov), pc 3, pc 53])) ebe ebe))) (ebn 30211 (4, [], (pi [pc 11, pc 5, pc 3])) (ebn 30203 (4, [], (pi [pc 3, pc 5, pc 37])) (ebn 30197 (6, [], (pi [pc 11, pc 5, pc 3, pr 6 [] (sp 4 16 [m8, m8] st ov)])) ebe ebe) (ebn 30209 (0, [((17), m8)], sst) ebe ebe)) (ebn 30223 (4, [], (pi [pc 7, pc 5])) (ebn 30221 (0, [((47), m8)], sst) ebe ebe) (ebn 30227 (0, [((167), m8)], sst) ebe ebe)))) (ebn 30391 (4, [], (pi [pc 31])) (ebn 30271 (4, [], (pi [pc 101])) (ebn 30259 (4, [], (pi [pc 97])) (ebn 30257 (0, [((79), m8)], sst) (ebn 30241 (8, [], (pi [pc 727, pc 19])) ebe ebe) ebe) (ebn 30263 (0, [((53), m8)], sst) ebe ebe)) (ebn 30319 (4, [], (pi [pc 1439])) (ebn 30301 (0, [((157), m8)], sst) ebe ebe) (ebn 30389 (6, [], (pi [pc 19])) ebe ebe))) (ebn 30689 (2, [], (pi [pr 6 [] (sp 1 10 [m8, m8, (cp 13)] st ov)])) (ebn 30419 (0, [((19), m8)], sst) (ebn 30403 (4, [], (pi [pc 307])) ebe ebe) (ebn 30449 (2, [], (pi [pc 67])) ebe ebe)) (ebn 32243 (0, [((19), m8)], sst) (ebn 31013 (6, [], (pi [pc 23])) ebe ebe) (ebn 39937 (8, [], (pi [pr 2 [] (sp 4 16 [m8, m8] (sp 0 36 [m8, m8, (pm 37), (cp 23), m8, m8, (pm 2143), (cy 19 191), m8, m8, (pm 151), (pm 37), m8, m8, (cp 23), (pm 71)] st ov) ov)])) ebe ebe))))))

private theorem sub1_ok :
    checkTwoPrimeTree 141 39760 20163 true [139, 23, 17, 13, 11, 3] [{ p := 139, e := 4, fixed := true }, { p := 23, e := 12, fixed := false }, { p := 17, e := 10, fixed := false }, { p := 13, e := 40, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 3, e := 12, fixed := true }] 9 sub1 = true :=
  rfl

private noncomputable def sub2 : SecondLargestTree :=
  (sw 0 0 0 0 30139 60277 10 (ebn 30221 (0, [((47), m8)], sst) (ebn 30181 (6, [], (pi [])) (ebn 30167 (0, [((97), m8)], sst) (ebn 30157 (0, [((53), m8)], sst) (ebn 30143 (0, [((43), m8)], sst) ebe ebe) (ebn 30161 (2, [], (ssp 0 8 [m8, m8] (pi []) (pi [pc 47]))) ebe ebe)) (ebn 30179 (0, [((103), m8)], sst) (ebn 30169 (8, [], (pi [])) ebe ebe) ebe)) (ebn 30197 (6, [], (pi [])) (ebn 30193 (0, [((109), m8)], sst) (ebn 30187 (4, [], (pi [pc 7])) ebe ebe) ebe) (ebn 30211 (4, [], (pi [pc 3])) (ebn 30203 (4, [], (pi [])) ebe ebe) ebe))) (ebn 30337 (0, [((23), m8)], sst) (ebn 30241 (8, [], (pi [])) (ebn 30229 (0, [((19), m8)], sst) (ebn 30223 (4, [], (pi [])) ebe ebe) ebe) (ebn 30263 (0, [((53), m8)], sst) (ebn 30259 (4, [], (pi [pc 487])) ebe ebe) ebe)) (ebn 30619 (0, [((67), m8)], sst) (ebn 30497 (2, [], (pi [pc 43])) (ebn 30343 (0, [((19), m8)], sst) ebe ebe) ebe) (ebn 34883 (4, [], (pi [pr 4 [] ov])) (ebn 30809 (2, [], (pi [pc 239])) ebe ebe) ebe)))))

private theorem sub2_ok :
    checkTwoPrimeTree 141 39760 20163 true [139, 23, 17, 13, 11, 3] [{ p := 139, e := 12, fixed := false }, { p := 23, e := 12, fixed := false }, { p := 17, e := 8, fixed := true }, { p := 13, e := 40, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 3, e := 12, fixed := true }] 9 sub2 = true :=
  rfl

private noncomputable def sub3 : SecondLargestTree :=
  (sw 0 0 0 0 30139 60277 10 (ebn 30269 (6, [], (pi [pc 3])) (ebn 30197 (6, [], (pi [pc 29, pc 3, pc 1811, pc 11])) (ebn 30169 (8, [], (pi [pr 6 [] (sp 4 16 [m8, m8] st ov), pc 3, pc 7, pc 5, pc 3, pc 2347, pc 17, pc 3, pc 5, pc 7, pc 3, pr 4 [] (sp 4 16 [m8, m8] st ov), pc 11, pc 3])) (ebn 30161 (2, [], (ssp 0 8 [m8, m8] (ssp 3 16 [m8, m8] (pi []) (pi [])) (ssp 3 16 [m8, m8] (pi []) (pi [pc 3])))) (ebn 30157 (0, [((53), m8)], sst) (ebn 30143 (0, [((43), m8)], sst) ebe ebe) ebe) (ebn 30167 (0, [((97), m8)], sst) ebe ebe)) (ebn 30187 (4, [], (pi [pc 3, pc 13, pr 4 [] (sp 4 16 [m8, m8] st ov), pc 3, pc 239])) (ebn 30181 (6, [], (pi [pc 3, pc 5, pc 7, pc 3, pc 13, pc 89, pc 3, pr 2 [] (sp 4 16 [m8, m8] st ov)])) (ebn 30179 (0, [((103), m8)], sst) ebe ebe) ebe) (ebn 30193 (0, [((109), m8)], sst) ebe ebe))) (ebn 30223 (4, [], (pi [pc 19, pc 5, pc 3])) (ebn 30211 (4, [], (pi [pc 3, pr 2 [] (sp 4 16 [m8, m8] st ov)])) (ebn 30209 (0, [((17), m8)], sst) (ebn 30203 (4, [], (pi [pc 5, pc 13, pc 3, pc 17])) ebe ebe) ebe) (ebn 30221 (0, [((47), m8)], sst) ebe ebe)) (ebn 30257 (0, [((79), m8)], sst) (ebn 30229 (0, [((19), m8)], sst) (ebn 30227 (0, [((167), m8)], sst) ebe ebe) ebe) (ebn 30263 (0, [((53), m8)], sst) ebe ebe)))) (ebn 30451 (0, [((37), m8)], sst) (ebn 30311 (0, [((17), m8)], sst) (ebn 30293 (6, [], (pi [pc 113])) (ebn 30287 (0, [((31), m8)], sst) (ebn 30271 (4, [], (pi [pc 19])) ebe ebe) ebe) (ebn 30307 (4, [], (pi [pc 53])) ebe ebe)) (ebn 30379 (0, [((17), m8)], sst) (ebn 30343 (0, [((19), m8)], sst) (ebn 30337 (0, [((23), m8)], sst) ebe ebe) ebe) (ebn 30413 (0, [((17), m8)], sst) ebe ebe))) (ebn 31789 (0, [((83), m8)], sst) (ebn 31043 (0, [((37), m8)], sst) (ebn 30637 (6, [], (pi [pr 2 [] ov])) (ebn 30521 (0, [((23), m8)], sst) ebe ebe) ebe) (ebn 31159 (4, [], (pi [pc 103])) ebe ebe)) (ebn 32293 (0, [((43), m8)], sst) (ebn 32147 (0, [((17), m8)], sst) ebe ebe) (ebn 45323 (0, [((61), m8)], sst) ebe ebe))))))

private theorem sub3_ok :
    checkTwoPrimeTree 141 39760 20163 true [139, 23, 17, 13, 11, 3] [{ p := 139, e := 12, fixed := false }, { p := 23, e := 12, fixed := false }, { p := 17, e := 10, fixed := false }, { p := 13, e := 40, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 3, e := 12, fixed := true }] 9 sub3 = true :=
  rfl

noncomputable def s10Tree : SecondLargestTree :=
  (ssp 0 12 [m8, m3, m8] (ssp 2 10 [] sub0 sub1) (ssp 2 10 [] sub2 sub3))

theorem s10Tree_ok :
    checkTwoPrimeTree 141 39760 20163 true [139, 23, 17, 13, 11, 3] [{ p := 139, e := 4, fixed := false }, { p := 23, e := 12, fixed := false }, { p := 17, e := 8, fixed := false }, { p := 13, e := 40, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 3, e := 12, fixed := true }] 11 s10Tree = true :=
  (local_twoPrime_ssp (local_twoPrime_ssp sub0_ok sub1_ok rfl) (local_twoPrime_ssp sub2_ok sub3_ok rfl) rfl)

end UALBF.QPN.SecondLargest.FourthLargest29Cert
