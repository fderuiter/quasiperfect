import Quasiperfect.Kernel.SecondLargestCore
/-! Pure-kernel P3-chunk shard 5 for FourthLargest29Cert (20480 wheel pts). -/

namespace UALBF.QPN.SecondLargest.FourthLargest29Cert

open UALBF.QPN.SmoothnessStraddle
open UALBF.QPN.SecondLargest

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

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

def s5CandsChunk (has3 : Bool) (chosen : List Nat) (entries : List Entry) (fuel : Nat) :
    Nat → Nat → List PCandidateCert → Bool
  | _, _, [] => true
  | cur, p3Hi, c :: cs =>
    Nat.ble cur p3Hi && checkP3Candidate has3 chosen entries fuel cur c &&
    s5CandsChunk has3 chosen entries fuel (Nat.add cur 2) p3Hi cs

noncomputable def s5Cands : List PCandidateCert :=
  [pr 2 [] sov, pr 4 [] sov, pc 3, pr 6 [] sov, pc 7, pc 3, pr 30 [] sov, pc 5, pc 3, pr 12 [] sov, pr 6 [] sov, pc 3, pc 5, pr 4 [] sov, pc 3, pr 2 [] sov, pr 8 [] sov, pc 3, pc 7, pr 4 [] sov, pc 3, pr 4 [] sov, pc 5, pc 3, pr 2 [] sov, pc 7, pc 3, pc 5, pr 8 [] sov, pc 3, pr 30 [] sov, pr 4 [] sov, pc 3, pr 4 [] sov, pr 6 [] sov, pc 3, pr 10 [] sov, pc 5, pc 3, pc 7, pc 11, pc 3, pc 5, pr 4 [] sov, pc 3, pr 16 [] sov, pc 7, pc 3, pr 10 [] (ssp 5 28 [m8, (cy 17 1871), m8, (cp 13), m8, (cp 11), m8] (ssp 1 12 [(cy 7 29), (cy 3 7), (cp 11)] (ssp 3 40 [m3, m8, m8, m3, (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), m3, m8, m8, m3] (sw 0 0 0 0 7627 15252 8 (ebn 7663 (0, [((79), m8)], sst) (ebn 7643 (4, [], (pi [pc 3])) (ebn 7639 (4, [], (pi [pc 3])) (ebn 7633 (0, [((17), m8)], sst) ebe ebe) ebe) (ebn 7661 (0, [((47), m8)], sst) (ebn 7649 (2, [], (pi [pr 4 [] ov, pc 3, pc 359, pc 43, pc 3, pc 13, pc 5, pc 3, pc 7])) ebe ebe) ebe)) (ebn 7697 (0, [((43), m8)], sst) (ebn 7687 (4, [], (pi [pc 17])) (ebn 7669 (6, [], (pi [])) ebe ebe) ebe) (ebn 8273 (2, [], (pi [pc 101])) ebe ebe)))) (sw 0 0 0 0 7627 15254 8 (ebn 7663 (0, [((79), m8)], sst) (ebn 7643 (4, [], (pi [])) (ebn 7639 (4, [], (pi [])) (ebn 7633 (0, [((17), m8)], sst) ebe ebe) ebe) (ebn 7661 (0, [((47), m8)], sst) (ebn 7649 (2, [], (pi [pc 151, pc 5, pc 3, pr 6 [] (sp 1 8 [m8, m8] st ov), pc 401, pc 3, pc 5, pc 53, pc 3])) ebe ebe) ebe)) (ebn 7703 (2, [], (pi [pc 349, pc 37])) (ebn 7691 (4, [], (pi [pc 271])) (ebn 7673 (2, [], (pi [pc 3, pc 7, pr 6 [] (sp 1 10 [m8, m8, (cp 13)] st ov)])) ebe ebe) ebe) (ebn 8563 (4, [], (pi [pr 4 [] ov])) (ebn 7769 (0, [((17), m8)], sst) ebe ebe) ebe))))) (ssp 3 40 [m3, m8, m8, m3, (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), m3, m8, m8, m3] (sw 0 0 0 0 7636 15270 8 (ebn 7687 (4, [], (pi [pc 29])) (ebn 7649 (2, [], (ssp 0 8 [m8, m8] (pi [pc 5]) (pi []))) (ebn 7643 (4, [], (pi [pc 5])) (ebn 7639 (4, [], (pi [])) ebe ebe) ebe) (ebn 7669 (6, [], (pi [])) (ebn 7661 (0, [((47), m8)], sst) ebe ebe) ebe)) (ebn 7979 (0, [((79), m8)], sst) (ebn 7831 (0, [((41), m8)], sst) (ebn 7703 (2, [], (pi [pc 7, pr 4 [] (sp 1 6 [(cp 11)] st ov)])) ebe ebe) ebe) (ebn 8381 (0, [((17), m8)], sst) ebe ebe)))) (sw 0 0 0 0 7636 15272 8 (ebn 7669 (6, [], (pi [pc 43])) (ebn 7649 (2, [], (ssp 0 8 [m8, m8] (pi [pc 3]) (pi []))) (ebn 7643 (4, [], (pi [])) (ebn 7639 (4, [], (pi [])) ebe ebe) ebe) (ebn 7663 (0, [((79), m8)], sst) (ebn 7661 (0, [((47), m8)], sst) ebe ebe) ebe)) (ebn 7697 (0, [((43), m8)], sst) (ebn 7681 (8, [], (pi [pc 3])) (ebn 7673 (2, [], (pi [pc 3, pc 5, pc 1093])) ebe ebe) ebe) (ebn 8959 (0, [((17), m8)], sst) (ebn 7703 (2, [], (pi [pc 269, pc 29])) ebe ebe) ebe)))))) (ssp 1 12 [(cy 7 29), (cy 3 7), (cp 11)] (ssp 3 40 [m3, m8, m8, m3, (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), m3, m8, m8, m3] (sw 0 0 0 0 7663 15325 8 (ebn 7729 (0, [((59), m8)], sst) (ebn 7691 (4, [], (pi [])) (ebn 7681 (8, [], (pi [])) (ebn 7673 (2, [], (ssp 0 10 [m8, m8, (cp 13)] (pi []) (pi []))) (ebn 7669 (6, [], (pi [pc 3])) ebe ebe) ebe) (ebn 7687 (4, [], (pi [pc 3])) ebe ebe)) (ebn 7703 (2, [], (pi [pc 3, pc 19, pc 5])) (ebn 7699 (4, [], (pi [])) (ebn 7697 (0, [((43), m8)], sst) ebe ebe) ebe) (ebn 7723 (4, [], (pi [])) ebe ebe))) (ebn 7783 (0, [((43), m8)], sst) (ebn 7751 (0, [((23), m8)], sst) (ebn 7741 (6, [], (pi [])) (ebn 7739 (0, [((71), m8)], sst) ebe ebe) ebe) (ebn 7771 (0, [((19), m8)], sst) ebe ebe)) (ebn 7811 (0, [((73), m8)], sst) (ebn 7801 (0, [((29), m8)], sst) ebe ebe) (ebn 8009 (2, [], (pi [pc 23])) ebe ebe))))) (sw 0 0 0 0 7664 15327 8 (ebn 7703 (2, [], (pi [pc 3, pc 5, pc 101])) (ebn 7687 (4, [], (pi [])) (ebn 7673 (2, [], (ssp 0 10 [m8, m8, (cp 13)] (pi [pc 3]) (pi []))) (ebn 7669 (6, [], (pi [pc 3, pc 19])) ebe ebe) (ebn 7681 (8, [], (pi [pr 6 [] ov])) ebe ebe)) (ebn 7697 (0, [((43), m8)], sst) (ebn 7691 (4, [], (pi [pc 3])) ebe ebe) (ebn 7699 (4, [], (pi [])) ebe ebe))) (ebn 7841 (2, [], (pi [pc 461])) (ebn 7757 (6, [], (pi [pr 6 [] ov])) (ebn 7727 (2, [], (pi [pc 73])) ebe ebe) (ebn 7771 (0, [((19), m8)], sst) ebe ebe)) (ebn 8297 (2, [], (pi [pr 6 [] (sp 1 10 [m8, m8, (cp 13)] st ov)])) (ebn 8011 (4, [], (pi [pc 421])) ebe ebe) ebe))))) (ssp 3 40 [m3, m8, m8, m3, (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), m3, m8, m8, m3] (sw 0 0 0 0 7672 15344 9 (ebn 7703 (2, [], (pi [pc 3, pc 281, pr 8 [] (sp 1 6 [(cp 11)] st ov), pc 3, pc 89])) (ebn 7691 (4, [], (pi [pc 11])) (ebn 7681 (8, [], (pi [pc 3])) (ebn 7673 (2, [], (ssp 0 10 [m8, m8, (cp 13)] (ssp 6 36 [m8, (cp 23), m8] (pi [pc 3]) (pi [pc 3])) (ssp 6 36 [m8, (cp 23), m8] (pi [pc 3]) (pi [])))) ebe ebe) (ebn 7687 (4, [], (pi [pc 5])) ebe ebe)) (ebn 7699 (4, [], (pi [pc 3])) (ebn 7697 (0, [((43), m8)], sst) ebe ebe) ebe)) (ebn 7757 (6, [], (pi [pc 191])) (ebn 7751 (0, [((23), m8)], sst) (ebn 7717 (6, [], (pi [])) ebe ebe) ebe) (ebn 9773 (0, [((29), m8)], sst) (ebn 7877 (6, [], (pi [pr 2 [] ov])) ebe ebe) ebe)))) (sw 0 0 0 0 7673 15346 9 (ebn 7717 (6, [], (pi [pc 5])) (ebn 7691 (4, [], (pi [])) (ebn 7687 (4, [], (pi [pc 3])) (ebn 7681 (8, [], (pi [pc 491])) ebe ebe) ebe) (ebn 7699 (4, [], (pi [])) (ebn 7697 (0, [((43), m8)], sst) ebe ebe) ebe)) (ebn 7853 (6, [], (pi [pr 4 [] ov])) (ebn 7841 (2, [], (pi [pr 4 [] (sp 1 10 [m8, m8, (pm 37)] st ov)])) (ebn 7739 (0, [((71), m8)], sst) ebe ebe) ebe) (ebn 8291 (4, [], (pi [pc 23])) ebe ebe)))))))]

theorem s5Cands_ok :
    s5CandsChunk true [23, 17, 13, 11, 3] [{ p := 23, e := 4, fixed := false }, { p := 17, e := 2, fixed := true }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 3, e := 12, fixed := false }] 14 41 400 s5Cands = true :=
  rfl

end UALBF.QPN.SecondLargest.FourthLargest29Cert
