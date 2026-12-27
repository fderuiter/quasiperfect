import Quasiperfect.Kernel.SecondLargestCore
/-! Pure-kernel shard 7 for FourthLargest29Cert (32768 wheel pts). -/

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
  (sw 0 0 0 0 29984 59967 10 (ebn 30061 (0, [((23), m8)], sst) (ebn 30013 (6, [], (pi [])) (ebn 29999 (0, [((131), m8)], sst) (ebn 29989 (6, [], (pi [])) (ebn 29987 (0, [((157), m8)], sst) ebe ebe) (ebn 29993 (0, [((89), m8)], sst) ebe ebe)) (ebn 30007 (0, [((37), m8)], sst) (ebn 30001 (0, [((19), m8)], sst) ebe ebe) (ebn 30011 (4, [], (pi [])) ebe ebe))) (ebn 30049 (0, [((151), m8)], sst) (ebn 30031 (0, [((59), m8)], sst) (ebn 30029 (6, [], (pi [])) ebe ebe) (ebn 30047 (2, [], (pi [pc 5, pc 3631, pc 3, pc 11])) ebe ebe)) (ebn 30059 (4, [], (pi [])) (ebn 30053 (0, [((41), m8)], sst) ebe ebe) ebe))) (ebn 30119 (2, [], (pi [pc 3, pc 233])) (ebn 30083 (0, [((67), m8)], sst) (ebn 30073 (0, [((17), m8)], sst) (ebn 30071 (2, [], (pi [pc 5, pc 29, pc 3])) ebe ebe) (ebn 30077 (0, [((19), m8)], sst) ebe ebe)) (ebn 30113 (2, [], (pi [pc 3, pr 4 [] (sp 1 8 [m8, m8] st ov)])) (ebn 30101 (0, [((31), m8)], sst) ebe ebe) ebe)) (ebn 30257 (0, [((79), m8)], sst) (ebn 30229 (0, [((19), m8)], sst) (ebn 30203 (4, [], (pi [pc 439])) ebe ebe) (ebn 30253 (6, [], (pi [pc 31])) ebe ebe)) (ebn 46733 (0, [((17), m8)], sst) (ebn 30259 (4, [], (pi [pr 4 [] ov])) ebe ebe) ebe)))))

private theorem sub0_ok :
    checkTwoPrimeTree 141 39760 20163 true [139, 23, 17, 13, 11, 3] [{ p := 139, e := 4, fixed := true }, { p := 23, e := 4, fixed := true }, { p := 17, e := 8, fixed := true }, { p := 13, e := 6, fixed := true }, { p := 11, e := 16, fixed := false }, { p := 3, e := 12, fixed := true }] 9 sub0 = true :=
  rfl

private noncomputable def sub1 : SecondLargestTree :=
  (sw 0 0 0 0 29984 59967 10 (ebn 30101 (0, [((31), m8)], sst) (ebn 30047 (2, [], (pi [pc 3, pc 167, pc 7, pc 3, pr 2 [] (sp 1 6 [(cy 5 31)] st (sp 4 16 [m8, m8] st ov)), pc 2063, pc 3])) (ebn 30007 (0, [((37), m8)], sst) (ebn 29993 (0, [((89), m8)], sst) (ebn 29989 (6, [], (ssp 3 16 [m8, m8] (pi [pc 5]) (pi [pc 887]))) (ebn 29987 (0, [((157), m8)], sst) ebe ebe) ebe) (ebn 30001 (0, [((19), m8)], sst) (ebn 29999 (0, [((131), m8)], sst) ebe ebe) ebe)) (ebn 30029 (6, [], (pi [pc 3, pr 6 [] (sp 4 16 [m8, m8] st ov), pc 31, pc 3, pr 4 [] (sp 4 16 [m8, m8] st ov), pc 5])) (ebn 30013 (6, [], (pi [pc 23, pc 3, pr 6 [] (sp 4 16 [m8, m8] st ov), pc 5, pc 3, pc 281, pc 13, pc 3, pc 5, pr 4 [] (sp 4 16 [m8, m8] st ov), pc 3, pc 7, pc 59, pc 3, pc 11])) (ebn 30011 (4, [], (ssp 3 16 [m8, m8] (pi []) (pi []))) ebe ebe) ebe) (ebn 30031 (0, [((59), m8)], sst) ebe ebe))) (ebn 30071 (2, [], (pi [pc 569, pc 3, pc 89, pc 5])) (ebn 30059 (4, [], (pi [pc 3, pc 1153])) (ebn 30053 (0, [((41), m8)], sst) (ebn 30049 (0, [((151), m8)], sst) ebe ebe) ebe) (ebn 30067 (0, [((107), m8)], sst) (ebn 30061 (0, [((23), m8)], sst) ebe ebe) ebe)) (ebn 30089 (2, [], (pi [pc 3, pr 6 [] (sp 1 10 [m8, m8, (pm 181)] (sp 4 16 [m8, m8] st ov) ov), pr 4 [] (sp 1 10 [m8, m8, (pm 181)] st (sp 4 16 [m8, m8] st ov))])) (ebn 30077 (0, [((19), m8)], sst) (ebn 30073 (0, [((17), m8)], sst) ebe ebe) ebe) (ebn 30091 (4, [], (pi [pc 37])) ebe ebe)))) (ebn 30241 (8, [], (pi [pc 29])) (ebn 30139 (4, [], (pi [pr 6 [] ov])) (ebn 30119 (2, [], (pi [pc 11, pc 71])) (ebn 30113 (2, [], (pi [pc 157, pc 7])) (ebn 30103 (4, [], (pi [pr 4 [] ov, pc 3])) ebe ebe) ebe) (ebn 30137 (2, [], (pi [pc 29])) (ebn 30133 (6, [], (pi [pc 701])) ebe ebe) ebe)) (ebn 30197 (6, [], (pi [pr 8 [] ov])) (ebn 30179 (0, [((103), m8)], sst) (ebn 30161 (2, [], (pi [pc 61])) ebe ebe) ebe) (ebn 30211 (4, [], (pi [pc 17])) ebe ebe))) (ebn 30559 (4, [], (pi [pc 17])) (ebn 30379 (0, [((17), m8)], sst) (ebn 30269 (6, [], (pi [pc 61])) (ebn 30253 (6, [], (pi [pr 4 [] ov])) ebe ebe) ebe) (ebn 30553 (8, [], (pi [pc 47])) (ebn 30451 (0, [((37), m8)], sst) ebe ebe) ebe)) (ebn 31981 (6, [], (pi [pc 31])) (ebn 30991 (0, [((17), m8)], sst) (ebn 30803 (4, [], (pi [pc 463])) ebe ebe) ebe) (ebn 32569 (8, [], (pi [pc 53])) ebe ebe))))))

private theorem sub1_ok :
    checkTwoPrimeTree 141 39760 20163 true [139, 23, 17, 13, 11, 3] [{ p := 139, e := 4, fixed := true }, { p := 23, e := 4, fixed := true }, { p := 17, e := 10, fixed := false }, { p := 13, e := 6, fixed := true }, { p := 11, e := 16, fixed := false }, { p := 3, e := 12, fixed := true }] 9 sub1 = true :=
  rfl

private noncomputable def sub2 : SecondLargestTree :=
  (sw 0 0 0 0 29984 59967 10 (ebn 30073 (0, [((17), m8)], sst) (ebn 30029 (6, [], (pi [])) (ebn 30001 (0, [((19), m8)], sst) (ebn 29993 (0, [((89), m8)], sst) (ebn 29989 (6, [], (pi [pc 5])) (ebn 29987 (0, [((157), m8)], sst) ebe ebe) ebe) (ebn 29999 (0, [((131), m8)], sst) ebe ebe)) (ebn 30011 (4, [], (pi [pr 2 [] ov])) (ebn 30007 (0, [((37), m8)], sst) ebe ebe) (ebn 30013 (6, [], (pi [pc 23])) ebe ebe))) (ebn 30059 (4, [], (pi [pc 463])) (ebn 30049 (0, [((151), m8)], sst) (ebn 30047 (2, [], (pi [pc 3, pc 7, pc 41, pc 3])) (ebn 30031 (0, [((59), m8)], sst) ebe ebe) ebe) (ebn 30053 (0, [((41), m8)], sst) ebe ebe)) (ebn 30067 (0, [((107), m8)], sst) (ebn 30061 (0, [((23), m8)], sst) ebe ebe) (ebn 30071 (2, [], (pi [pr 4 [] (sp 1 6 [(cy 5 5)] st ov), pc 1091])) ebe ebe)))) (ebn 30143 (0, [((43), m8)], sst) (ebn 30103 (4, [], (pi [pc 2671])) (ebn 30089 (2, [], (pi [pc 3, pc 31])) (ebn 30083 (0, [((67), m8)], sst) (ebn 30077 (0, [((19), m8)], sst) ebe ebe) ebe) (ebn 30091 (4, [], (pi [pr 2 [] ov])) ebe ebe)) (ebn 30113 (2, [], (pi [pc 29])) (ebn 30109 (6, [], (pi [pc 631])) ebe ebe) (ebn 30139 (4, [], (pi [pc 19])) ebe ebe))) (ebn 30223 (4, [], (pi [pr 2 [] ov])) (ebn 30179 (0, [((103), m8)], sst) (ebn 30157 (0, [((53), m8)], sst) ebe ebe) (ebn 30193 (0, [((109), m8)], sst) ebe ebe)) (ebn 30299 (0, [((41), m8)], sst) (ebn 30227 (0, [((167), m8)], sst) ebe ebe) (ebn 30467 (4, [], (pi [pc 383])) ebe ebe))))))

private theorem sub2_ok :
    checkTwoPrimeTree 141 39760 20163 true [139, 23, 17, 13, 11, 3] [{ p := 139, e := 12, fixed := false }, { p := 23, e := 4, fixed := true }, { p := 17, e := 8, fixed := true }, { p := 13, e := 6, fixed := true }, { p := 11, e := 16, fixed := false }, { p := 3, e := 12, fixed := true }] 9 sub2 = true :=
  rfl

private noncomputable def sub3 : SecondLargestTree :=
  (sw 0 0 0 0 29984 59967 10 (ebn 30083 (0, [((67), m8)], sst) (ebn 30031 (0, [((59), m8)], sst) (ebn 30001 (0, [((19), m8)], sst) (ebn 29993 (0, [((89), m8)], sst) (ebn 29989 (6, [], (ssp 3 16 [m8, m8] (pi [pc 5]) (pi []))) (ebn 29987 (0, [((157), m8)], sst) ebe ebe) ebe) (ebn 29999 (0, [((131), m8)], sst) ebe ebe)) (ebn 30013 (6, [], (pi [pc 7, pc 5, pc 3, pr 6 [] (sp 4 16 [m8, m8] st ov), pc 19, pc 3, pc 5, pc 7, pc 3, pr 2 [] (sp 4 16 [m8, m8] st ov), pc 4951, pc 3, pr 2 [] (sp 4 16 [m8, m8] st ov), pc 13, pc 3])) (ebn 30011 (4, [], (ssp 3 16 [m8, m8] (pi [pc 11]) (pi []))) (ebn 30007 (0, [((37), m8)], sst) ebe ebe) ebe) (ebn 30029 (6, [], (pi [pc 3, pc 5, pc 23, pc 3, pr 2 [] (sp 4 16 [m8, m8] st ov), pc 67, pc 3])) ebe ebe))) (ebn 30061 (0, [((23), m8)], sst) (ebn 30053 (0, [((41), m8)], sst) (ebn 30049 (0, [((151), m8)], sst) (ebn 30047 (2, [], (pi [pr 4 [] (sp 1 6 [(cy 5 31)] (sp 4 16 [m8, m8] st ov) ov), pc 3, pc 11, pc 5, pc 3, pc 167, pc 17])) ebe ebe) ebe) (ebn 30059 (4, [], (pi [pc 7, pc 3, pc 233])) ebe ebe)) (ebn 30073 (0, [((17), m8)], sst) (ebn 30071 (2, [], (pi [pc 17, pc 31, pc 3, pc 61])) (ebn 30067 (0, [((107), m8)], sst) ebe ebe) ebe) (ebn 30077 (0, [((19), m8)], sst) ebe ebe)))) (ebn 30181 (6, [], (pi [pc 17])) (ebn 30103 (4, [], (pi [pc 3])) (ebn 30097 (8, [], (pi [pr 6 [] ov, pc 3])) (ebn 30091 (4, [], (pi [pc 3])) (ebn 30089 (2, [], (pi [pc 2393, pc 7, pc 3])) ebe ebe) ebe) (ebn 30101 (0, [((31), m8)], sst) ebe ebe)) (ebn 30143 (0, [((43), m8)], sst) (ebn 30131 (0, [((29), m8)], sst) (ebn 30119 (2, [], (pi [pc 3, pr 2 [] (sp 1 4 [] st (sp 4 16 [m8, m8] st ov))])) ebe ebe) ebe) (ebn 30167 (0, [((97), m8)], sst) ebe ebe))) (ebn 30319 (4, [], (pi [pc 761])) (ebn 30253 (6, [], (pi [pr 4 [] (sp 4 16 [m8, m8] st ov)])) (ebn 30227 (0, [((167), m8)], sst) (ebn 30187 (4, [], (pi [pc 19])) ebe ebe) ebe) (ebn 30299 (0, [((41), m8)], sst) ebe ebe)) (ebn 32191 (4, [], (pi [pc 61])) (ebn 30691 (0, [((47), m8)], sst) (ebn 30377 (0, [((37), m8)], sst) ebe ebe) ebe) (ebn 35081 (2, [], (pi [pc 179])) ebe ebe))))))

private theorem sub3_ok :
    checkTwoPrimeTree 141 39760 20163 true [139, 23, 17, 13, 11, 3] [{ p := 139, e := 12, fixed := false }, { p := 23, e := 4, fixed := true }, { p := 17, e := 10, fixed := false }, { p := 13, e := 6, fixed := true }, { p := 11, e := 16, fixed := false }, { p := 3, e := 12, fixed := true }] 9 sub3 = true :=
  rfl

noncomputable def s7Tree : SecondLargestTree :=
  (ssp 0 12 [m8, m3, m8] (ssp 2 10 [] sub0 sub1) (ssp 2 10 [] sub2 sub3))

theorem s7Tree_ok :
    checkTwoPrimeTree 141 39760 20163 true [139, 23, 17, 13, 11, 3] [{ p := 139, e := 4, fixed := false }, { p := 23, e := 4, fixed := true }, { p := 17, e := 8, fixed := false }, { p := 13, e := 6, fixed := true }, { p := 11, e := 16, fixed := false }, { p := 3, e := 12, fixed := true }] 11 s7Tree = true :=
  (local_twoPrime_ssp (local_twoPrime_ssp sub0_ok sub1_ok rfl) (local_twoPrime_ssp sub2_ok sub3_ok rfl) rfl)

end UALBF.QPN.SecondLargest.FourthLargest29Cert
