import Quasiperfect.Kernel.SecondLargestCore
/-! Pure-kernel shard 8 for FourthLargest29Cert (32768 wheel pts). -/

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
  (sw 0 0 0 0 29998 59996 10 (ebn 30083 (0, [((67), m8)], sst) (ebn 30049 (0, [((151), m8)], sst) (ebn 30013 (6, [], (pi [pc 5023])) (ebn 30007 (0, [((37), m8)], sst) (ebn 30001 (0, [((19), m8)], sst) (ebn 29999 (0, [((131), m8)], sst) ebe ebe) ebe) (ebn 30011 (4, [], (pi [pc 3])) ebe ebe)) (ebn 30031 (0, [((59), m8)], sst) (ebn 30029 (6, [], (pi [])) ebe ebe) (ebn 30047 (2, [], (pi [pc 197, pr 6 [] (sp 1 6 [(cy 5 31)] st ov), pc 3, pc 11, pc 631, pc 3, pc 17])) ebe ebe))) (ebn 30067 (0, [((107), m8)], sst) (ebn 30059 (4, [], (pi [])) (ebn 30053 (0, [((41), m8)], sst) ebe ebe) (ebn 30061 (0, [((23), m8)], sst) ebe ebe)) (ebn 30073 (0, [((17), m8)], sst) (ebn 30071 (2, [], (pi [pr 2 [] ov, pc 269, pc 3, pc 5])) ebe ebe) (ebn 30077 (0, [((19), m8)], sst) ebe ebe)))) (ebn 30161 (2, [], (pi [pc 709])) (ebn 30103 (4, [], (pi [])) (ebn 30091 (4, [], (pi [pc 3])) (ebn 30089 (2, [], (pi [pc 3, pr 2 [] (sp 1 10 [m8, m8, (pm 181)] st ov)])) ebe ebe) (ebn 30097 (8, [], (pi [pc 101])) ebe ebe)) (ebn 30127 (0, [((47), m8)], sst) (ebn 30113 (2, [], (pi [pc 17])) ebe ebe) (ebn 30137 (2, [], (pi [pr 2 [] (sp 1 10 [m8, m8, (cp 13)] st ov)])) ebe ebe))) (ebn 30353 (0, [((127), m8)], sst) (ebn 30259 (4, [], (pi [pr 4 [] ov])) (ebn 30223 (4, [], (pi [pr 6 [] ov])) ebe ebe) (ebn 30281 (0, [((107), m8)], sst) ebe ebe)) (ebn 30379 (0, [((17), m8)], sst) (ebn 30377 (0, [((37), m8)], sst) ebe ebe) (ebn 46741 (0, [((43), m8)], sst) ebe ebe))))))

private theorem sub0_ok :
    checkTwoPrimeTree 141 39760 20163 true [139, 23, 17, 13, 11, 3] [{ p := 139, e := 4, fixed := true }, { p := 23, e := 4, fixed := true }, { p := 17, e := 8, fixed := true }, { p := 13, e := 40, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 3, e := 12, fixed := true }] 9 sub0 = true :=
  rfl

private noncomputable def sub1 : SecondLargestTree :=
  (sw 0 0 0 0 29998 59996 10 (ebn 30091 (4, [], (pi [pc 7, pc 17])) (ebn 30049 (0, [((151), m8)], sst) (ebn 30013 (6, [], (ssp 3 16 [m8, m8] (pi [pr 2 [] ov]) (pi []))) (ebn 30007 (0, [((37), m8)], sst) (ebn 30001 (0, [((19), m8)], sst) (ebn 29999 (0, [((131), m8)], sst) ebe ebe) ebe) (ebn 30011 (4, [], (ssp 3 16 [m8, m8] (pi []) (pi [pr 4 [] ov]))) ebe ebe)) (ebn 30031 (0, [((59), m8)], sst) (ebn 30029 (6, [], (pi [pc 3, pc 1129, pc 5, pc 3, pr 2 [] (sp 4 16 [m8, m8] st ov), pc 179, pc 3, pc 5, pc 73, pc 3, pr 4 [] (sp 4 16 [m8, m8] st ov), pc 19, pc 3, pc 11])) ebe ebe) (ebn 30047 (2, [], (pi [pc 3, pc 19, pc 2687, pc 3, pc 101, pc 23, pc 3, pc 3209, pc 5, pc 3, pc 13, pc 43])) ebe ebe))) (ebn 30071 (2, [], (pi [pc 3, pc 13, pc 5, pc 3, pc 83, pc 7])) (ebn 30061 (0, [((23), m8)], sst) (ebn 30059 (4, [], (pi [pc 5, pc 3, pc 3121, pc 19])) (ebn 30053 (0, [((41), m8)], sst) ebe ebe) ebe) (ebn 30067 (0, [((107), m8)], sst) ebe ebe)) (ebn 30077 (0, [((19), m8)], sst) (ebn 30073 (0, [((17), m8)], sst) ebe ebe) (ebn 30083 (0, [((67), m8)], sst) ebe ebe)))) (ebn 30179 (0, [((103), m8)], sst) (ebn 30127 (0, [((47), m8)], sst) (ebn 30113 (2, [], (pi [pc 2579, pc 5])) (ebn 30103 (4, [], (pi [pc 3, pr 2 [] (sp 4 16 [m8, m8] st ov)])) (ebn 30097 (8, [], (pi [pc 3, pc 359])) ebe ebe) ebe) (ebn 30119 (2, [], (pi [pc 23, pr 4 [] (sp 1 4 [] st (sp 4 16 [m8, m8] st ov))])) ebe ebe)) (ebn 30137 (2, [], (pi [pc 7, pc 67])) (ebn 30131 (0, [((29), m8)], sst) ebe ebe) (ebn 30157 (0, [((53), m8)], sst) ebe ebe))) (ebn 30391 (4, [], (pi [pr 4 [] ov])) (ebn 30287 (0, [((31), m8)], sst) (ebn 30271 (4, [], (pi [pc 1097])) (ebn 30223 (4, [], (pi [pr 2 [] (sp 4 16 [m8, m8] st ov)])) ebe ebe) ebe) (ebn 30337 (0, [((23), m8)], sst) ebe ebe)) (ebn 30439 (0, [((61), m8)], sst) (ebn 30403 (4, [], (pi [pr 6 [] (sp 4 16 [m8, m8] st ov)])) ebe ebe) (ebn 31609 (0, [((73), m8)], sst) ebe ebe))))))

private theorem sub1_ok :
    checkTwoPrimeTree 141 39760 20163 true [139, 23, 17, 13, 11, 3] [{ p := 139, e := 4, fixed := true }, { p := 23, e := 4, fixed := true }, { p := 17, e := 10, fixed := false }, { p := 13, e := 40, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 3, e := 12, fixed := true }] 9 sub1 = true :=
  rfl

private noncomputable def sub2 : SecondLargestTree :=
  (sw 0 0 0 0 29998 59996 10 (ebn 30077 (0, [((19), m8)], sst) (ebn 30047 (2, [], (pi [pc 19, pc 3, pc 5, pc 103, pc 3, pc 31])) (ebn 30011 (4, [], (pi [pr 4 [] ov])) (ebn 30001 (0, [((19), m8)], sst) (ebn 29999 (0, [((131), m8)], sst) ebe ebe) (ebn 30007 (0, [((37), m8)], sst) ebe ebe)) (ebn 30029 (6, [], (pi [])) (ebn 30013 (6, [], (pi [pc 3])) ebe ebe) (ebn 30031 (0, [((59), m8)], sst) ebe ebe))) (ebn 30061 (0, [((23), m8)], sst) (ebn 30053 (0, [((41), m8)], sst) (ebn 30049 (0, [((151), m8)], sst) ebe ebe) (ebn 30059 (4, [], (pi [pc 3])) ebe ebe)) (ebn 30071 (2, [], (pi [pr 8 [] ov, pc 3, pc 2129, pc 19])) (ebn 30067 (0, [((107), m8)], sst) ebe ebe) (ebn 30073 (0, [((17), m8)], sst) ebe ebe)))) (ebn 30211 (4, [], (pi [pc 1637])) (ebn 30113 (2, [], (pi [pr 8 [] (sp 1 8 [m8, m8] st ov)])) (ebn 30101 (0, [((31), m8)], sst) (ebn 30091 (4, [], (pi [])) ebe ebe) (ebn 30109 (6, [], (pi [])) ebe ebe)) (ebn 30161 (2, [], (pi [pc 167, pc 53])) (ebn 30133 (6, [], (pi [pc 67])) ebe ebe) (ebn 30187 (4, [], (pi [pc 853])) ebe ebe))) (ebn 30631 (4, [], (pi [pr 6 [] ov])) (ebn 30307 (4, [], (pi [pr 8 [] ov])) (ebn 30287 (0, [((31), m8)], sst) ebe ebe) (ebn 30313 (8, [], (pi [pr 2 [] ov])) ebe ebe)) (ebn 30923 (0, [((17), m8)], sst) (ebn 30643 (4, [], (pi [pc 89])) ebe ebe) (ebn 33139 (0, [((31), m8)], sst) ebe ebe))))))

private theorem sub2_ok :
    checkTwoPrimeTree 141 39760 20163 true [139, 23, 17, 13, 11, 3] [{ p := 139, e := 12, fixed := false }, { p := 23, e := 4, fixed := true }, { p := 17, e := 8, fixed := true }, { p := 13, e := 40, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 3, e := 12, fixed := true }] 9 sub2 = true :=
  rfl

private noncomputable def sub3 : SecondLargestTree :=
  (sw 0 0 0 0 29998 59996 10 (ebn 30113 (2, [], (pi [pc 587, pc 7])) (ebn 30061 (0, [((23), m8)], sst) (ebn 30029 (6, [], (pi [pc 3, pc 3527, pr 6 [] (sp 4 16 [m8, m8] st ov), pc 3, pc 17, pc 5, pc 3, pc 7, pc 4547, pc 3, pc 5, pc 89, pc 3])) (ebn 30007 (0, [((37), m8)], sst) (ebn 30001 (0, [((19), m8)], sst) (ebn 29999 (0, [((131), m8)], sst) ebe ebe) ebe) (ebn 30013 (6, [], (ssp 3 16 [m8, m8] (pi [pc 281]) (pi [pc 3]))) (ebn 30011 (4, [], (ssp 3 16 [m8, m8] (pi [pc 23]) (pi [pc 19]))) ebe ebe) ebe)) (ebn 30049 (0, [((151), m8)], sst) (ebn 30047 (2, [], (pi [pc 137, pc 2111, pc 3, pc 5, pc 11, pc 3, pr 6 [] (sp 1 6 [(cy 5 31)] st ov), pc 13, pc 3, pr 4 [] (sp 1 6 [(cy 5 31)] st (sp 4 16 [m8, m8] st ov)), pc 7, pc 3, pc 17])) (ebn 30031 (0, [((59), m8)], sst) ebe ebe) ebe) (ebn 30059 (4, [], (pi [pr 2 [] ov, pc 587, pc 3, pc 5])) (ebn 30053 (0, [((41), m8)], sst) ebe ebe) ebe))) (ebn 30089 (2, [], (pi [pc 3, pc 19, pc 7])) (ebn 30073 (0, [((17), m8)], sst) (ebn 30071 (2, [], (pi [pc 1871, pc 17, pc 3, pc 5, pc 37, pc 3])) (ebn 30067 (0, [((107), m8)], sst) ebe ebe) ebe) (ebn 30083 (0, [((67), m8)], sst) (ebn 30077 (0, [((19), m8)], sst) ebe ebe) ebe)) (ebn 30101 (0, [((31), m8)], sst) (ebn 30097 (8, [], (pi [pc 19, pc 3])) (ebn 30091 (4, [], (pi [pc 7, pc 37])) ebe ebe) ebe) (ebn 30109 (6, [], (pi [pr 4 [] (sp 4 16 [m8, m8] st ov)])) (ebn 30103 (4, [], (pi [pc 193, pc 11])) ebe ebe) ebe)))) (ebn 30227 (0, [((167), m8)], sst) (ebn 30167 (0, [((97), m8)], sst) (ebn 30133 (6, [], (pi [pr 2 [] (sp 4 16 [m8, m8] st ov)])) (ebn 30131 (0, [((29), m8)], sst) (ebn 30119 (2, [], (pi [pr 6 [] ov, pc 3, pc 43])) ebe ebe) ebe) (ebn 30143 (0, [((43), m8)], sst) (ebn 30139 (4, [], (pi [pc 229])) ebe ebe) ebe)) (ebn 30197 (6, [], (pi [pc 1427])) (ebn 30193 (0, [((109), m8)], sst) (ebn 30179 (0, [((103), m8)], sst) ebe ebe) ebe) (ebn 30211 (4, [], (pi [pc 31])) (ebn 30203 (4, [], (pi [pc 127])) ebe ebe) ebe))) (ebn 30739 (0, [((59), m8)], sst) (ebn 30311 (0, [((17), m8)], sst) (ebn 30253 (6, [], (pi [pr 6 [] ov])) (ebn 30229 (0, [((19), m8)], sst) ebe ebe) ebe) (ebn 30697 (8, [], (pi [pc 97])) (ebn 30683 (0, [((61), m8)], sst) ebe ebe) ebe)) (ebn 31237 (6, [], (pi [pc 53])) (ebn 30931 (4, [], (pi [pr 4 [] ov])) (ebn 30871 (4, [], (pi [pr 6 [] ov])) ebe ebe) ebe) (ebn 31799 (2, [], (pi [pc 19])) ebe ebe))))))

private theorem sub3_ok :
    checkTwoPrimeTree 141 39760 20163 true [139, 23, 17, 13, 11, 3] [{ p := 139, e := 12, fixed := false }, { p := 23, e := 4, fixed := true }, { p := 17, e := 10, fixed := false }, { p := 13, e := 40, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 3, e := 12, fixed := true }] 9 sub3 = true :=
  rfl

noncomputable def s8Tree : SecondLargestTree :=
  (ssp 0 12 [m8, m3, m8] (ssp 2 10 [] sub0 sub1) (ssp 2 10 [] sub2 sub3))

theorem s8Tree_ok :
    checkTwoPrimeTree 141 39760 20163 true [139, 23, 17, 13, 11, 3] [{ p := 139, e := 4, fixed := false }, { p := 23, e := 4, fixed := true }, { p := 17, e := 8, fixed := false }, { p := 13, e := 40, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 3, e := 12, fixed := true }] 11 s8Tree = true :=
  (local_twoPrime_ssp (local_twoPrime_ssp sub0_ok sub1_ok rfl) (local_twoPrime_ssp sub2_ok sub3_ok rfl) rfl)

end UALBF.QPN.SecondLargest.FourthLargest29Cert
