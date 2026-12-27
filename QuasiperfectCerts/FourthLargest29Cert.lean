import Quasiperfect.Kernel.ThreePrimeCore
import QuasiperfectCerts.FourthLargest29CertShard0
import QuasiperfectCerts.FourthLargest29CertShard1
import QuasiperfectCerts.FourthLargest29CertShard2
import QuasiperfectCerts.FourthLargest29CertShard3
import QuasiperfectCerts.FourthLargest29CertShard4
import QuasiperfectCerts.FourthLargest29CertShard5
import QuasiperfectCerts.FourthLargest29CertShard6
import QuasiperfectCerts.FourthLargest29CertShard7
import QuasiperfectCerts.FourthLargest29CertShard8
import QuasiperfectCerts.FourthLargest29CertShard9
import QuasiperfectCerts.FourthLargest29CertShard10
import QuasiperfectCerts.FourthLargest29CertShard11
import QuasiperfectCerts.FourthLargest29CertShard12
import QuasiperfectCerts.FourthLargest29CertShard13
import QuasiperfectCerts.FourthLargest29CertShard14
import QuasiperfectCerts.FourthLargest29CertShard15
/-! Pure-kernel 4-leaf sharded `.p3Interval` certificate establishing `P_4^+(N) ≥ 29`
    for every quasiperfect number `N` (using `P_1 ≥ 103`, `P_2 ≥ 71`, `P_3 ≥ 41`,
    starvation floor `571200 / 299833`).
    Zero Mathlib imports; all shards and assembly verified strictly by pure kernel reduction. -/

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
private abbrev p3i := ThreePrimeTree.p3Interval
private abbrev tssp := ThreePrimeTree.splitExpGap
private abbrev ssp := SecondLargestTree.split
private abbrev bn := @BTree.node ThreePrimeSubsetCert
private abbrev be : BTree ThreePrimeSubsetCert := BTree.empty

def fourthLargest29Primes : List Nat :=
  [3, 5, 7, 11, 13, 17, 19, 23]

-- Pure-Init structural composition helpers (zero Mathlib)
private theorem twoPrime_ssp {p2Min sN sD : Nat} {has3 : Bool} {chosen : List Nat}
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

private theorem p3Cand_prime {has3 : Bool} {chosen : List Nat} {entries : List Entry}
    {fuel P3 eP3 : Nat} {wits : List ExpWitness} {sub : SecondLargestTree}
    (hpre : (Nat.ble (minExpFor has3 P3) eP3 &&
      checkExpGap has3 (P3 :: chosen) P3 (minExpFor has3 P3) eP3 wits) = true)
    (hsub : checkTwoPrimeTree (Nat.add P3 2) (Nat.mul 2 (Nat.mul (Nat.add P3 1) (Nat.add P3 3)))
      (Nat.mul (Nat.add P3 2) (Nat.add P3 4)) has3 (P3 :: chosen)
      ({ p := P3, e := eP3, fixed := false } :: entries) fuel sub = true) :
    checkP3Candidate has3 chosen entries fuel P3 (.primeRefute eP3 wits sub) = true := by
  unfold checkP3Candidate
  dsimp only
  rw [hpre, hsub]; rfl

private def checkP3ChunkLocal (has3 : Bool) (chosen : List Nat) (entries : List Entry) (fuel : Nat) :
    Nat → Nat → List PCandidateCert → Bool
  | _, _, [] => true
  | cur, p3Hi, c :: cs =>
    Nat.ble cur p3Hi && checkP3Candidate has3 chosen entries fuel cur c &&
    checkP3ChunkLocal has3 chosen entries fuel (Nat.add cur 2) p3Hi cs

private theorem p3Interval_append (has3 : Bool) (chosen : List Nat) (entries : List Entry) (fuel : Nat) :
    ∀ (cs₁ cs₂ : List PCandidateCert) (cur p3Hi : Nat),
      checkP3ChunkLocal has3 chosen entries fuel cur p3Hi cs₁ = true →
      checkP3Interval has3 chosen entries fuel (Nat.add cur (Nat.mul 2 cs₁.length)) p3Hi cs₂ = true →
      checkP3Interval has3 chosen entries fuel cur p3Hi (cs₁ ++ cs₂) = true
  | [], cs₂, cur, p3Hi, _, h2 => by
    simp only [List.nil_append, List.length_nil] at h2 ⊢
    exact h2
  | c :: cs₁, cs₂, cur, p3Hi, h1, h2 => by
    simp only [List.cons_append, checkP3Interval]
    unfold checkP3ChunkLocal at h1
    cases hle : Nat.ble cur p3Hi <;> cases hc : checkP3Candidate has3 chosen entries fuel cur c
    · simp only [hle, hc, Bool.false_and] at h1; cases h1
    · simp only [hle, hc, Bool.false_and] at h1; cases h1
    · simp only [hle, hc, Bool.and_false, Bool.false_and] at h1; cases h1
    · simp only [hle, hc, Bool.true_and] at h1 ⊢
      apply p3Interval_append has3 chosen entries fuel cs₁ cs₂ (Nat.add cur 2) p3Hi h1
      have hlen : Nat.add (Nat.add cur 2) (Nat.mul 2 cs₁.length) = Nat.add cur (Nat.mul 2 (c :: cs₁).length) := by
        simp only [List.length_cons]; change (cur + 2) + 2 * cs₁.length = cur + 2 * (cs₁.length + 1); omega
      rw [hlen]; exact h2

private theorem p3Interval_cons {has3 : Bool} {chosen : List Nat} {entries : List Entry}
    {fuel cur p3Hi : Nat} {c : PCandidateCert} {cs : List PCandidateCert}
    (hle : Nat.ble cur p3Hi = true)
    (hc : checkP3Candidate has3 chosen entries fuel cur c = true)
    (hcs : checkP3Interval has3 chosen entries fuel (Nat.add cur 2) p3Hi cs = true) :
    checkP3Interval has3 chosen entries fuel cur p3Hi (c :: cs) = true := by
  unfold checkP3Interval
  rw [hle, hc, hcs]; rfl

private theorem chunk_eq_4 (has3 : Bool) (chosen : List Nat) (entries : List Entry) (fuel : Nat) :
    ∀ cur p3Hi cs, s4CandsChunk has3 chosen entries fuel cur p3Hi cs = checkP3ChunkLocal has3 chosen entries fuel cur p3Hi cs
  | _, _, [] => rfl
  | cur, p3Hi, c :: cs => by unfold s4CandsChunk checkP3ChunkLocal; rw [chunk_eq_4]

private theorem chunk_eq_5 (has3 : Bool) (chosen : List Nat) (entries : List Entry) (fuel : Nat) :
    ∀ cur p3Hi cs, s5CandsChunk has3 chosen entries fuel cur p3Hi cs = checkP3ChunkLocal has3 chosen entries fuel cur p3Hi cs
  | _, _, [] => rfl
  | cur, p3Hi, c :: cs => by unfold s5CandsChunk checkP3ChunkLocal; rw [chunk_eq_5]

private theorem chunk_eq_6 (has3 : Bool) (chosen : List Nat) (entries : List Entry) (fuel : Nat) :
    ∀ cur p3Hi cs, s6CandsChunk has3 chosen entries fuel cur p3Hi cs = checkP3ChunkLocal has3 chosen entries fuel cur p3Hi cs
  | _, _, [] => rfl
  | cur, p3Hi, c :: cs => by unfold s6CandsChunk checkP3ChunkLocal; rw [chunk_eq_6]

private theorem chunk_eq_15 (has3 : Bool) (chosen : List Nat) (entries : List Entry) (fuel : Nat) :
    ∀ cur p3Hi cs, s15CandsChunk has3 chosen entries fuel cur p3Hi cs = checkP3ChunkLocal has3 chosen entries fuel cur p3Hi cs
  | _, _, [] => rfl
  | cur, p3Hi, c :: cs => by unfold s15CandsChunk checkP3ChunkLocal; rw [chunk_eq_15]

private theorem multiPrime_p3i {p1Min sN sD : Nat} {has3 : Bool} {chosen : List Nat}
    {entries : List Entry} {fuel p3Hi : Nat} {cands : List PCandidateCert}
    (hhd : (Nat.blt 0 p3Hi &&
      Nat.ble (Nat.mul (uNumOf entries) (Nat.mul (Nat.add p3Hi 1) (Nat.mul (Nat.add p3Hi 3) (Nat.add p3Hi 5))))
        (Nat.mul 2 (Nat.mul (uDenOf entries) (Nat.mul p3Hi (Nat.mul (Nat.add p3Hi 2) (Nat.add p3Hi 4)))))) = true)
    (hint : checkP3Interval has3 chosen entries fuel
      (cond (Nat.beq (Nat.mod p1Min 2) 0) (Nat.add p1Min 1) p1Min) p3Hi cands = true) :
    checkThreePrimeTree p1Min sN sD has3 chosen entries (fuel + 1) (p3i p3Hi cands) = true := by
  unfold checkThreePrimeTree
  dsimp only
  rw [hhd, hint]; rfl

private theorem p3Interval_nil_of {has3 : Bool} {chosen : List Nat} {entries : List Entry}
    {fuel cur p3Hi : Nat} (h : Nat.blt p3Hi cur = true) :
    checkP3Interval has3 chosen entries fuel cur p3Hi [] = true := by
  exact h

-- Leaf 0 (sharded across 10 parallel shards)
private noncomputable def l0HiPre : List PCandidateCert := [pr 2 [] sov, pr 4 [] sov, pc 3, pr 6 [] sov, pc 7, pc 3, pr 30 [] sov, pc 5, pc 3, pr 12 [] sov, pr 6 [] sov, pc 3, pc 5, pr 4 [] sov, pc 3, pr 2 [] sov, pr 8 [] sov, pc 3, pc 7, pr 4 [] sov, pc 3, pr 4 [] sov, pc 5, pc 3, pr 2 [] sov, pc 7, pc 3, pc 5, pr 8 [] sov, pc 3, pr 30 [] sov, pr 4 [] sov, pc 3, pr 4 [] sov, pr 6 [] sov, pc 3, pr 10 [] sov, pc 5, pc 3, pc 7, pc 11, pc 3, pc 5, pr 4 [] sov, pc 3, pr 16 [] sov, pc 7, pc 3, pr 10 [] sov]
private noncomputable def l0Hi139Tree : SecondLargestTree := (ssp 5 28 [m8, (cy 17 1871), m8, (cp 13), m8, (cp 11), m8] (ssp 1 12 [(cy 7 29), (cy 3 7), (cp 11)] (ssp 3 40 [m3, m8, m8, m3, (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), m3, m8, m8, m3] s7Tree s8Tree) (ssp 3 40 [m3, m8, m8, m3, (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), m3, m8, m8, m3] s9Tree s10Tree)) (ssp 1 12 [(cy 7 29), (cy 3 7), (cp 11)] (ssp 3 40 [m3, m8, m8, m3, (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), m3, m8, m8, m3] s11Tree s12Tree) (ssp 3 40 [m3, m8, m8, m3, (cy 17 103), m8, m8, (cy 23 1381), (pm 701), m8, m8, (cy 31 311), m3, m8, m8, m3] s13Tree s14Tree)))
private noncomputable def l0LoTree : ThreePrimeTree := p3i 400 (s5Cands ++ s6Cands)
private noncomputable def l0HiTree : ThreePrimeTree := p3i 412 (l0HiPre ++ (pr 4 [] l0Hi139Tree :: s15Cands))
noncomputable def leaf0 : ThreePrimeSubsetCert :=
  ⟨[(4, []), (2, []), (6, []), (16, []), (12, [])], tssp 1 8 [m8, m8] l0LoTree l0HiTree⟩

private theorem l0Lo_ok :
    checkThreePrimeTree 41 571200 299833 true [23, 17, 13, 11, 3] [{ p := 23, e := 4, fixed := false }, { p := 17, e := 2, fixed := true }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 3, e := 12, fixed := false }] 15 l0LoTree = true := by
  refine multiPrime_p3i rfl ?_
  apply p3Interval_append true [23, 17, 13, 11, 3] [{ p := 23, e := 4, fixed := false }, { p := 17, e := 2, fixed := true }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 3, e := 12, fixed := false }] 14 s5Cands s6Cands 41 400
  · rw [← chunk_eq_5]; exact s5Cands_ok
  · have hlen : Nat.add 41 (Nat.mul 2 s5Cands.length) = 139 := rfl
    rw [hlen]
    have htail : s6Cands = s6Cands ++ [] := (List.append_nil _).symm
    rw [htail]
    apply p3Interval_append true [23, 17, 13, 11, 3] [{ p := 23, e := 4, fixed := false }, { p := 17, e := 2, fixed := true }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 3, e := 12, fixed := false }] 14 s6Cands [] 139 400
    · rw [← chunk_eq_6]; exact s6Cands_ok
    · exact p3Interval_nil_of rfl

private theorem l0Hi_ok :
    checkThreePrimeTree 41 571200 299833 true [23, 17, 13, 11, 3] [{ p := 23, e := 4, fixed := false }, { p := 17, e := 8, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 3, e := 12, fixed := false }] 15 l0HiTree = true := by
  refine multiPrime_p3i rfl ?_
  have h139 : checkTwoPrimeTree 141 (Nat.mul 2 (Nat.mul 140 142)) (Nat.mul 141 143) true (139 :: [23, 17, 13, 11, 3])
      ({ p := 139, e := 4, fixed := false } :: [{ p := 23, e := 4, fixed := false }, { p := 17, e := 8, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 3, e := 12, fixed := false }]) 14 l0Hi139Tree = true :=
    twoPrime_ssp (twoPrime_ssp (twoPrime_ssp s7Tree_ok s8Tree_ok rfl) (twoPrime_ssp s9Tree_ok s10Tree_ok rfl) rfl) (twoPrime_ssp (twoPrime_ssp s11Tree_ok s12Tree_ok rfl) (twoPrime_ssp s13Tree_ok s14Tree_ok rfl) rfl) rfl
  apply p3Interval_append true [23, 17, 13, 11, 3] [{ p := 23, e := 4, fixed := false }, { p := 17, e := 8, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 3, e := 12, fixed := false }] 14 l0HiPre _ 41 412
  · rfl
  · have hlen : Nat.add 41 (Nat.mul 2 l0HiPre.length) = 139 := rfl
    rw [hlen]
    apply p3Interval_cons rfl (p3Cand_prime rfl h139)
    have htail : s15Cands = s15Cands ++ [] := (List.append_nil _).symm
    rw [htail]
    apply p3Interval_append true [23, 17, 13, 11, 3] [{ p := 23, e := 4, fixed := false }, { p := 17, e := 8, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 3, e := 12, fixed := false }] 14 s15Cands [] 141 412
    · rw [← chunk_eq_15]; exact s15Cands_ok
    · exact p3Interval_nil_of rfl

private theorem multiPrime_ssp {p1Min sN sD : Nat} {has3 : Bool} {chosen : List Nat}
    {entries : List Entry} {fuel idx nextE e0 : Nat} {wits : List ExpWitness}
    {lo hi : ThreePrimeTree}
    (hlo : checkThreePrimeTree p1Min sN sD has3 chosen (updateEntry idx e0 true entries) fuel lo = true)
    (hhi : checkThreePrimeTree p1Min sN sD has3 chosen (updateEntry idx nextE false entries) fuel hi = true)
    (hpre : (match getEntry? idx entries with
      | none => false
      | some e => cond (Nat.beq e.e e0)
          (cond e.fixed false (Nat.blt e.e nextE && checkExpGap has3 chosen e.p (Nat.add e.e 2) nextE wits))
          false) = true) :
    checkThreePrimeTree p1Min sN sD has3 chosen entries (fuel + 1) (.splitExpGap idx nextE wits lo hi) = true := by
  unfold checkThreePrimeTree
  cases hget : getEntry? idx entries with
  | none => rw [hget] at hpre; cases hpre
  | some e =>
    rw [hget] at hpre
    dsimp only at hpre ⊢
    cases heeq : Nat.beq e.e e0 with
    | false => rw [heeq] at hpre; cases hpre
    | true =>
      have he : e.e = e0 := Nat.eq_of_beq_eq_true heeq
      rw [heeq] at hpre
      cases hfix : e.fixed with
      | true => rw [hfix] at hpre; cases hpre
      | false =>
        rw [hfix] at hpre
        simp only [cond_true, cond_false] at hpre ⊢
        rw [hpre, he, hlo, hhi]; rfl

private abbrev checkLeaf4 (has3 v3Fixed4 v7Fixed2 : Bool) (chosen : List Nat) (fuel : Nat)
    (sc : ThreePrimeSubsetCert) : Bool :=
  checkCustomSubset (·.initExps)
    (fun h3 ch ent f s => checkThreePrimeTree 41 571200 299833 h3 ch ent f s.tree)
    has3 v3Fixed4 v7Fixed2 chosen fuel sc

private theorem leaf0_ok :
    checkLeaf4 true false false [23, 17, 13, 11, 3] 16 leaf0 = true := by
  unfold checkLeaf4 checkCustomSubset leaf0
  have hinit : buildInitEntries true false false [23, 17, 13, 11, 3] [23, 17, 13, 11, 3]
      [(4, []), (2, []), (6, []), (16, []), (12, [])] =
      some [{ p := 23, e := 4, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 3, e := 12, fixed := false }] := rfl
  dsimp only
  rw [hinit]
  exact multiPrime_ssp l0Lo_ok l0Hi_ok rfl

-- Leaf 1 (sharded across 5 parallel shards)
private noncomputable def l1Pre : List PCandidateCert := [pr 2 [] sov, pr 4 [] sov, pc 3, pr 6 [] sov, pc 7, pc 3, pr 30 [] sov, pc 5, pc 3, pr 12 [] sov, pr 6 [] sov, pc 3, pc 5, pr 4 [] sov, pc 3, pr 2 [] sov]
private noncomputable def l1_73Tree : SecondLargestTree := (ssp 5 28 [m8, (cy 17 1871), m8, (cp 13), m8, (cp 11), m8] (ssp 1 12 [(cy 7 29), (cp 19), (cp 11)] s0Tree s1Tree) (ssp 1 12 [(cy 7 29), (cp 19), (cp 11)] s2Tree s3Tree))
noncomputable def leaf1 : ThreePrimeSubsetCert :=
  ⟨[(4, []), (16, []), (6, []), (16, []), (12, [])], p3i 215 (l1Pre ++ (pr 8 [] l1_73Tree :: s4Cands))⟩

private theorem leaf1_ok :
    checkLeaf4 true false false [23, 19, 13, 11, 3] 16 leaf1 = true := by
  unfold checkLeaf4 checkCustomSubset leaf1
  have hinit : buildInitEntries true false false [23, 19, 13, 11, 3] [23, 19, 13, 11, 3]
      [(4, []), (16, []), (6, []), (16, []), (12, [])] =
      some [{ p := 23, e := 4, fixed := false }, { p := 19, e := 16, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 3, e := 12, fixed := false }] := rfl
  dsimp only
  rw [hinit]
  refine multiPrime_p3i rfl ?_
  have h73 : checkTwoPrimeTree 75 (Nat.mul 2 (Nat.mul 74 76)) (Nat.mul 75 77) true (73 :: [23, 19, 13, 11, 3])
      ({ p := 73, e := 8, fixed := false } :: [{ p := 23, e := 4, fixed := false }, { p := 19, e := 16, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 3, e := 12, fixed := false }]) 15 l1_73Tree = true :=
    twoPrime_ssp (twoPrime_ssp s0Tree_ok s1Tree_ok rfl) (twoPrime_ssp s2Tree_ok s3Tree_ok rfl) rfl
  apply p3Interval_append true [23, 19, 13, 11, 3] [{ p := 23, e := 4, fixed := false }, { p := 19, e := 16, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 3, e := 12, fixed := false }] 15 l1Pre _ 41 215
  · rfl
  · have hlen : Nat.add 41 (Nat.mul 2 l1Pre.length) = 73 := rfl
    rw [hlen]
    apply p3Interval_cons rfl (p3Cand_prime rfl h73)
    have htail : s4Cands = s4Cands ++ [] := (List.append_nil _).symm
    rw [htail]
    apply p3Interval_append true [23, 19, 13, 11, 3] [{ p := 23, e := 4, fixed := false }, { p := 19, e := 16, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 3, e := 12, fixed := false }] 15 s4Cands [] 75 215
    · rw [← chunk_eq_4]; exact s4Cands_ok
    · exact p3Interval_nil_of rfl

-- Leaf 2 and Leaf 3 (compact, verified directly by rfl)
noncomputable def leaf2 : ThreePrimeSubsetCert :=
  ⟨[(4, []), (16, []), (2, []), (16, []), (12, [])], (p3i 88 [pr 2 [] (sw 0 0 0 0 114 233 3 (ebn 179 (4, [], (pi [pr 6 [] ov, pc 11, pc 3, pc 17, pc 5, pc 3, pc 7, pr 28 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 5, pr 8 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 11])) (ebn 151 (6, [], (ssp 4 10 [m8, m8, (cp 19)] (pi [pc 5, pc 3]) (pi [pc 3, pc 17, pc 23]))) (ebn 137 (10, [], (ssp 4 10 [m8, m8, (cp 19)] (pi [pr 16 [] (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pc 19, pc 3, pc 7]) (pi [pc 19, pc 3, pr 6 [] (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pr 4 [] (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pc 3, pr 4 [] (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 7 28 [m8, (cy 17 1871), m8, (cy 3 13), m8, (cp 11), m8] st ov))]))) (ebn 131 (16, [], (ssp 4 10 [m8, m8, (cp 19)] (pi [pc 7, pr 4 [] (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pc 3, pc 13, pc 5, pc 3, pr 2 [] (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st (sp 7 28 [m8, (cy 17 1871), m8, (cy 3 13), m8, (cp 11), m8] (sp 3 12 [(cy 7 29), (cp 19), (cp 11)] st ov) ov))]) (pi [pc 7, pr 8 [] (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pc 3, pc 11, pc 5, pc 3, pc 17, pc 7, pc 3, pc 5]))) (ebn 127 (4, [], (ssp 4 10 [m8, m8, (cp 19)] (pi [pc 11, pc 3, pr 6 [] (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pc 7, pc 3, pr 4 [] (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pc 29, pc 3, pr 2 [] (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pc 5, pc 3, pc 11]) (ssp 1 16 [m8, m8, (pm 487), (cp 23), m8, m8] (pi [pr 6 [] (sp 7 28 [m8, (cy 17 1871), m8, (cy 3 13), m8, (cp 11), m8] (sp 3 12 [(cy 7 29), (cp 19), (cp 11)] st ov) ov)]) (pi [pc 5])))) ebe ebe) ebe) (ebn 149 (6, [], (ssp 4 10 [m8, m8, (cp 19)] (pi [pc 3, pc 7, pr 12 [] (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)]) (pi [pc 19, pc 7, pc 3]))) (ebn 139 (4, [], (ssp 4 10 [m8, m8, (cp 19)] (pi [pr 16 [] (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pc 5, pc 3]) (pi [pr 4 [] ov, pc 3, pc 5, pr 6 [] (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov), pc 3]))) ebe ebe) ebe)) (ebn 167 (2, [], (pi [pc 5, pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 7, pr 22 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 13, pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pr 2 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 5, pc 3, pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 17, pc 3, pc 5])) (ebn 163 (12, [], (ssp 4 10 [m8, m8, (cp 19)] (pi [pc 5, pc 3]) (pi [pc 3, pr 12 [] (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov)]))) (ebn 157 (16, [], (ssp 4 10 [m8, m8, (cp 19)] (pi [pc 3, pc 5]) (pi [pr 4 [] ov, pc 3]))) ebe ebe) ebe) (ebn 173 (16, [], (pi [pc 3, pc 11, pc 7, pc 3, pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pr 6 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pr 2 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 5, pc 3, pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 19, pc 3, pc 5])) ebe ebe))) (ebn 199 (4, [], (pi [pr 16 [] ov, pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 5, pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pr 10 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pr 28 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3])) (ebn 193 (16, [], (pi [pr 10 [] ov, pr 28 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 7, pc 17, pc 3, pr 6 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 5, pc 3, pc 13])) (ebn 191 (12, [], (pi [pc 3, pc 7, pc 17, pc 3, pr 6 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 5, pc 3, pc 13, pc 7, pc 3])) (ebn 181 (16, [], (pi [pr 2 [] ov, pr 16 [] (sp 5 10 [m8, m8, (cp 19)] (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov), pc 3, pr 6 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 11, pc 3, pc 17, pc 5, pc 3, pc 7, pr 28 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3])) ebe ebe) ebe) (ebn 197 (30, [], (pi [pc 3, pc 5, pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pr 10 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pr 28 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 7, pc 17])) ebe ebe)) (ebn 227 (4, [], (pi [pc 3, pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 5, pc 3, pr 2 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pr 8 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3])) (ebn 223 (4, [], (pi [pc 5, pc 3, pr 2 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pr 8 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 5, pc 13])) (ebn 211 (36, [], (pi [pr 12 [] (sp 5 10 [m8, m8, (cp 19)] (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] st ov) ov), pc 11, pc 3, pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 7, pc 3, pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov)])) ebe ebe) ebe) (ebn 229 (6, [], (pi [pc 3, pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 5, pc 3, pr 2 [] (sp 5 10 [m8, m8, (cp 19)] st ov)])) ebe ebe))))), pr 4 [] (sw 0 0 0 0 101 205 2 (ebn 151 (6, [], (pi [pr 28 [] ov, pc 3, pr 2 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pr 6 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 11, pc 3, pc 17, pc 5, pc 3])) (ebn 127 (4, [], (ssp 4 10 [m8, m8, (cp 19)] (pi [pc 3]) (pi []))) (ebn 109 (6, [], (ssp 4 10 [m8, m8, (cp 19)] (pi [pr 4 [] ov, pc 3]) (pi [pc 5, pc 31]))) (ebn 107 (4, [], (ssp 4 10 [m8, m8, (cp 19)] (pi [pc 3, pc 5]) (pi [pc 41, pc 7, pc 3, pc 5]))) (ebn 103 (4, [], (ssp 4 10 [m8, m8, (cp 19)] (ssp 6 28 [m8, (cy 17 1871), m8, (cy 3 13), m8, (cp 11), m8] (pi [pc 13, pc 7, pc 3, pr 2 [] (sp 3 12 [(cy 7 29), (cp 19), (cp 11)] st ov), pc 19]) (pi [pc 7, pr 4 [] (sp 3 12 [(cy 7 29), (cp 19), (cp 11)] st ov), pc 3, pc 71])) sov)) ebe ebe) ebe) (ebn 113 (10, [], (ssp 4 10 [m8, m8, (cp 19)] (pi [pc 3]) (pi [pc 5]))) ebe ebe)) (ebn 139 (4, [], (pi [pr 22 [] ov, pc 3, pc 13, pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pr 2 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 5, pc 3, pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 17, pc 3, pc 5, pr 30 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pr 10 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 13])) (ebn 137 (10, [], (ssp 4 10 [m8, m8, (cp 19)] (pi []) (pi [pr 40 [] ov]))) (ebn 131 (16, [], (ssp 4 10 [m8, m8, (cp 19)] (pi [pc 3]) (pi [pr 40 [] ov]))) ebe ebe) ebe) (ebn 149 (6, [], (pi [pr 6 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 11, pc 3, pc 17, pc 5, pc 3, pc 7, pr 28 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 5, pr 8 [] (sp 5 10 [m8, m8, (cp 19)] st ov)])) ebe ebe))) (ebn 179 (4, [], (pi [pr 16 [] ov, pc 5, pc 3, pr 2 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pr 8 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3])) (ebn 167 (2, [], (pi [pr 16 [] ov, pc 7, pc 3, pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 5, pc 3, pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov)])) (ebn 163 (12, [], (pi [pc 3, pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 5, pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pr 10 [] (sp 5 10 [m8, m8, (cp 19)] st ov)])) (ebn 157 (16, [], (pi [pc 3, pc 7, pc 17, pc 3, pr 6 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 5, pc 3, pc 13, pc 7])) ebe ebe) ebe) (ebn 173 (16, [], (pi [pc 5, pc 13, pc 3, pr 12 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 11, pc 3])) ebe ebe)) (ebn 197 (30, [], (pi [pc 11, pr 36 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 5, pc 7])) (ebn 191 (12, [], (pi [pc 5, pc 7, pc 3, pc 13, pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3])) (ebn 181 (16, [], (pi [pr 6 [] ov, pc 3, pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 5, pc 3, pr 2 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pr 8 [] (sp 5 10 [m8, m8, (cp 19)] st (sp 7 28 [m8, (cy 17 1871), m8, (cy 3 13), m8, (cp 11), m8] st ov))])) ebe ebe) ebe) (ebn 199 (4, [], (pi [pc 3, pc 11, pr 36 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 5])) ebe ebe))))), pc 3, pr 6 [] (sw 0 0 0 0 84 170 2 (ebn 127 (4, [], (pi [pc 3, pr 12 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 11, pc 3, pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 7, pc 3])) (ebn 103 (4, [], (ssp 4 10 [m8, m8, (cp 19)] (pi [pr 6 [] ov]) (pi [pr 30 [] (sp 7 28 [m8, (cy 17 1871), m8, (cy 3 13), m8, (cp 11), m8] (sp 3 12 [(cy 7 29), (cp 19), (cp 11)] st ov) ov)]))) (ebn 97 (8, [], (ssp 4 10 [m8, m8, (cp 19)] (pi []) (pi [pc 3]))) (ebn 89 (2, [], (ssp 4 10 [m8, m8, (cp 19)] (pi [pc 3, pc 5, pr 6 [] (sp 1 8 [m8, m8] st (sp 7 28 [m8, (cy 17 1871), m8, (cy 3 13), m8, (cp 11), m8] st ov))]) (pi [pc 3, pr 6 [] (sp 1 8 [m8, m8] (sp 7 28 [m8, (cy 17 1871), m8, (cy 3 13), m8, (cp 11), m8] st ov) ov), pc 7, pc 3, pc 17, pc 5, pc 3]))) ebe ebe) (ebn 101 (30, [], (ssp 4 10 [m8, m8, (cp 19)] (pi []) (pi []))) ebe ebe)) (ebn 109 (6, [], (pi [pc 3, pc 7, pr 22 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 13, pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pr 2 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 5, pc 3, pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 17, pc 3, pc 5, pr 30 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3])) (ebn 107 (4, [], (ssp 4 10 [m8, m8, (cp 19)] (pi []) (pi [pc 3]))) ebe ebe) (ebn 113 (10, [], (pi [pc 7, pr 28 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 5, pr 8 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 11, pc 7, pc 3, pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pr 6 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pr 2 [] (sp 5 10 [m8, m8, (cp 19)] st ov)])) ebe ebe))) (ebn 151 (6, [], (pi [pc 3, pr 12 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pr 30 [] (sp 5 10 [m8, m8, (cp 19)] st ov)])) (ebn 137 (10, [], (pi [pc 7, pc 3, pc 13, pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov)])) (ebn 131 (16, [], (pi [pc 5, pc 3, pr 2 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pr 8 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 5])) ebe ebe) (ebn 149 (6, [], (pi [pr 16 [] ov, pc 3, pr 30 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov)])) ebe ebe)) (ebn 167 (2, [], (pi [pc 13, pc 3, pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 5])) (ebn 163 (12, [], (pi [pr 16 [] ov, pc 5, pc 3, pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov)])) ebe ebe) ebe)))), pc 7, pc 3, pr 30 [] (sw 0 0 0 0 70 140 2 (ebn 97 (8, [], (pi [pc 3, pr 12 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 11, pc 3, pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 7, pc 3])) (ebn 79 (4, [], (ssp 4 10 [m8, m8, (cp 19)] (pi []) (pi []))) (ebn 73 (8, [], (ssp 4 10 [m8, m8, (cp 19)] (pi [pr 6 [] (sp 7 28 [m8, (cy 17 1871), m8, (cy 3 13), m8, (cp 11), m8] st ov)]) (pi [pc 29, pc 3, pc 5]))) (ebn 71 (2, [], (ssp 4 10 [m8, m8, (cp 19)] (ssp 0 12 [(cp 11), (cy 7 7), (pm 37), (cp 23)] (pi [pr 2 [] (sp 7 28 [m8, (cy 17 1871), m8, (cy 3 13), m8, (cp 11), m8] (sp 3 12 [(cy 7 29), (cp 19), (cp 11)] st ov) ov), pc 11, pc 3, pr 2 [] (sp 7 28 [m8, (cy 17 1871), m8, (cy 3 13), m8, (cp 11), m8] st ov), pc 5, pc 3, pc 7, pr 4 [] (sp 7 28 [m8, (cy 17 1871), m8, (cy 3 13), m8, (cp 11), m8] st ov), pc 3, pc 5]) (pi [pc 5, pc 3, pr 2 [] (sp 7 28 [m8, (cy 17 1871), m8, (cy 3 13), m8, (cp 11), m8] (sp 3 12 [(cy 7 29), (cp 19), (cp 11)] st ov) ov), pr 4 [] (sp 7 28 [m8, (cy 17 1871), m8, (cy 3 13), m8, (cp 11), m8] st ov), pc 3, pc 5, pc 29, pc 3, pr 6 [] (sp 7 28 [m8, (cy 17 1871), m8, (cy 3 13), m8, (cp 11), m8] st ov), pr 4 [] (sp 7 28 [m8, (cy 17 1871), m8, (cy 3 13), m8, (cp 11), m8] st (sp 3 12 [(cy 7 29), (cp 19), (cp 11)] st ov)), pc 3])) sov)) ebe ebe) ebe) (ebn 89 (2, [], (pi [pc 5, pc 3, pc 7, pr 28 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 5, pr 8 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 11, pc 7, pc 3, pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov)])) (ebn 83 (4, [], (ssp 4 10 [m8, m8, (cp 19)] (pi []) (pi []))) ebe ebe) ebe)) (ebn 109 (6, [], (pi [pc 3, pr 30 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3])) (ebn 103 (4, [], (pi [pc 7, pc 3, pc 13, pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3])) (ebn 101 (30, [], (pi [pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pr 6 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 5])) ebe ebe) ebe) (ebn 131 (16, [], (pi [pr 6 [] ov, pr 6 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3])) (ebn 127 (4, [], (pi [pc 5, pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3])) ebe ebe) ebe)))), pc 5, pc 3, pr 12 [] (sw 0 0 0 0 61 123 2 (ebn 83 (4, [], (pi [pc 3, pr 2 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pr 8 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 5, pc 13, pc 3])) (ebn 73 (8, [], (ssp 4 10 [m8, m8, (cp 19)] (pi [pc 3]) (pi [pc 7]))) (ebn 71 (2, [], (ssp 4 10 [m8, m8, (cp 19)] (pi [pc 3]) (pi [pc 3]))) (ebn 67 (4, [], (ssp 4 10 [m8, m8, (cp 19)] (pi [pr 8 [] ov]) (pi []))) ebe ebe) ebe) (ebn 79 (4, [], (pi [pc 3, pr 10 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pr 28 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 7, pc 17, pc 3, pr 6 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 5])) ebe ebe)) (ebn 103 (4, [], (pi [pc 3, pc 5, pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov)])) (ebn 97 (8, [], (pi [pr 2 [] ov, pc 13, pc 3, pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov)])) (ebn 89 (2, [], (pi [pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 7, pc 5, pc 3])) ebe ebe) ebe) (ebn 113 (10, [], (pi [pc 3, pr 10 [] (sp 5 10 [m8, m8, (cp 19)] st ov)])) ebe ebe)))), pr 6 [] (p2i 119 [pc 3, pc 5, pr 4 [] (ssp 4 10 [m8, m8, (cp 19)] (pi []) (pi [])), pc 3, pr 2 [] (pi [pr 4 [] ov, pc 3, pc 7, pr 22 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 13, pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pr 2 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 5, pc 3, pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 17, pc 3, pc 5, pr 30 [] (sp 5 10 [m8, m8, (cp 19)] st ov)]), pr 8 [] (pi [pc 17, pc 5, pc 3, pc 7, pr 28 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 5, pr 8 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 11, pc 7]), pc 3, pc 7, pr 4 [] (pi [pr 8 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 5, pc 13, pc 3, pr 12 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 11]), pc 3, pr 4 [] (pi [pc 11, pr 36 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 5, pc 7]), pc 5, pc 3, pr 2 [] (pi [pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 5]), pc 7, pc 3, pc 5, pr 8 [] (pi [pc 3, pc 5, pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov)]), pc 3, pr 30 [] (pi [pc 5, pc 3]), pr 4 [] (pi [pc 3, pc 11]), pc 3, pr 4 [] (pi [pc 7, pc 3, pr 10 [] (sp 5 10 [m8, m8, (cp 19)] st ov)]), pr 6 [] (pi [pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 7]), pc 3, pr 10 [] (pi [pc 5, pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov)]), pc 5, pc 3, pc 7]), pc 3, pc 5, pr 4 [] (p2i 109 [pc 3, pr 2 [] (pi [pc 3, pr 2 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pr 8 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 5, pc 13, pc 3]), pr 8 [] (pi [pc 7, pc 3, pc 13, pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov)]), pc 3, pc 7, pr 4 [] (pi [pc 3, pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3]), pc 3, pr 4 [] (pi [pc 3, pc 7, pr 12 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3]), pc 5, pc 3, pr 2 [] (pi [pc 3, pc 11, pc 5]), pc 7, pc 3, pc 5, pr 8 [] (pi [pc 5, pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov)]), pc 3, pr 30 [] (pi [pc 7, pc 11]), pr 4 [] (pi [pc 3, pc 7]), pc 3, pr 4 [] (pi [pc 3, pr 10 [] (sp 5 10 [m8, m8, (cp 19)] st ov)]), pr 6 [] (pi [pc 3])]), pc 3, pr 2 [] (p2i 104 [pr 8 [] (pi [pc 3, pc 5, pc 11, pc 3]), pc 3, pc 7, pr 4 [] (pi [pc 5, pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3]), pc 3, pr 4 [] (pi [pc 3, pc 11]), pc 5, pc 3, pr 2 [] (pi [pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3]), pc 7, pc 3, pc 5, pr 8 [] (pi [pr 10 [] ov, pc 5]), pc 3, pr 30 [] (pi [pr 6 [] (sp 5 10 [m8, m8, (cp 19)] st ov)]), pr 4 [] (pi [pc 3, pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov)])]), pr 8 [] (p2i 102 [pc 3, pc 7, pr 4 [] (pi [pc 5, pc 3, pr 6 [] (sp 5 10 [m8, m8, (cp 19)] st ov)]), pc 3, pr 4 [] (pi [pc 7, pc 3, pr 10 [] (sp 5 10 [m8, m8, (cp 19)] st ov)]), pc 5, pc 3, pr 2 [] (pi [pc 11, pc 3]), pc 7, pc 3, pc 5, pr 8 [] (pi [pr 6 [] (sp 5 10 [m8, m8, (cp 19)] st ov)]), pc 3, pr 30 [] (pi [pr 4 [] ov, pc 3])]), pc 3, pc 7, pr 4 [] (p2i 97 [pc 3, pr 4 [] (pi [pc 3, pc 7]), pc 5, pc 3, pr 2 [] (pi [pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pr 6 [] (sp 5 10 [m8, m8, (cp 19)] st ov)]), pc 7, pc 3, pc 5, pr 8 [] (pi [pc 3])]), pc 3, pr 4 [] (p2i 94 [pc 5, pc 3, pr 2 [] (pi [pr 30 [] (sp 5 10 [m8, m8, (cp 19)] st ov)]), pc 7, pc 3]), pc 5, pc 3])⟩

private theorem leaf2_ok :
    checkLeaf4 true false false [23, 19, 17, 11, 3] 16 leaf2 = true := rfl

noncomputable def leaf3 : ThreePrimeSubsetCert :=
  ⟨[(4, []), (16, []), (2, []), (6, []), (12, [])], (p3i 60 [pr 2 [] (p2i 83 [pr 4 [] (ssp 4 10 [m8, m8, (cp 19)] (ssp 1 16 [m8, m8, (pm 487), (cp 23), m8, m8] (pi [pc 5, pc 3]) (pi [pc 3, pr 4 [] (sp 7 24 [m8, (cy 17 1871), m8, (cp 13), m8] st ov)])) (ssp 1 16 [m8, m8, (pm 487), (cp 23), m8, m8] (pi [pc 23, pc 5, pc 3, pc 7, pc 59]) (pi [pc 3, pr 4 [] (sp 7 24 [m8, (cy 17 1871), m8, (cp 13), m8] (sp 3 10 [(cy 7 29), (cp 19)] st ov) ov), pc 7, pc 3, pc 5, pc 19]))), pc 3, pr 6 [] (ssp 4 10 [m8, m8, (cp 19)] (pi [pr 30 [] ov, pc 3]) (pi [pr 10 [] (sp 2 16 [m8, m8, (pm 487), (cp 23), m8, m8] (sp 7 24 [m8, (cy 17 1871), m8, (cp 13), m8] (sp 3 10 [(cy 7 29), (cp 19)] st ov) ov) ov), pc 3])), pc 7, pc 3, pr 30 [] (pi [pc 3, pc 7, pc 5, pc 3, pc 11]), pc 5, pc 3, pr 12 [] (pi [pc 5, pc 3, pr 6 [] (sp 5 10 [m8, m8, (cp 19)] st ov)]), pr 6 [] (pi [pc 7, pc 3, pr 10 [] (sp 5 10 [m8, m8, (cp 19)] st ov)]), pc 3, pc 5, pr 4 [] (pi [pc 3, pr 10 [] (sp 5 10 [m8, m8, (cp 19)] st ov)]), pc 3, pr 2 [] (pi [pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov)]), pr 8 [] (pi [pc 3]), pc 3, pc 7, pr 4 [] (pi [pr 2 [] ov]), pc 3, pr 4 [] (pi [pc 5])]), pr 4 [] (p2i 79 [pc 3, pr 6 [] (pi [pc 3, pc 5, pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pr 10 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pr 28 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 7, pc 17]), pc 7, pc 3, pr 30 [] (pi [pr 12 [] ov, pc 3, pr 2 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 13]), pc 5, pc 3, pr 12 [] (pi [pc 5, pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov)]), pr 6 [] (pi [pc 3, pc 7]), pc 3, pc 5, pr 4 [] (pi [pc 3, pr 30 [] (sp 5 10 [m8, m8, (cp 19)] st ov)]), pc 3, pr 2 [] (pi [pc 7, pc 3]), pr 8 [] (pi [pr 2 [] (sp 5 10 [m8, m8, (cp 19)] st ov)]), pc 3, pc 7, pr 4 [] (pi [pc 3])]), pc 3, pr 6 [] (p2i 73 [pc 7, pc 3, pr 30 [] (pi [pc 3, pc 5]), pc 5, pc 3, pr 12 [] (pi [pc 3, pr 30 [] (sp 5 10 [m8, m8, (cp 19)] st ov)]), pr 6 [] (pi [pc 5]), pc 3, pc 5, pr 4 [] (pi [pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov)]), pc 3, pr 2 [] (pi [pc 7]), pr 8 [] (pi [pc 3])]), pc 7, pc 3, pr 30 [] (p2i 67 [pc 5, pc 3, pr 12 [] (pi [pc 3]), pr 6 [] (pi [pc 7]), pc 3, pc 5, pr 4 [] (pi [pc 3])]), pc 5, pc 3, pr 12 [] (p2i 63 [pr 6 [] (pi [pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov)]), pc 3])])⟩

private theorem leaf3_ok :
    checkLeaf4 true false false [23, 19, 17, 13, 3] 16 leaf3 = true := rfl

noncomputable def fourthLargest29Certs : BTree ThreePrimeSubsetCert :=
  (bn 932 leaf2 (bn 868 leaf1 (bn 740 leaf0 be be) be) (bn 964 leaf3 be be))

theorem fourthLargest29Pool_ok : checkOddPrimePool 29 fourthLargest29Primes = true := rfl

-- Pure-Init skeleton DFS verifying that all 129 DFS nodes reduce to the 4 verified leaves
private def checkSkelDFS :
    List Nat → Nat → Nat → Nat → List Nat → Bool → Bool → Bool → Bool → Bool → Bool → Bool →
    Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | rest, sufNum, sufDen, remLen, chosen, has3, has5, has7, has11, has19, v3Fixed4, v7Fixed2,
    count, eNum, eDen, uNum, uDen, lNum, lDen, mask, bit =>
    let no3 := !has3 && Nat.blt 3 41 && match rest with | [] => true | p :: _ => Nat.blt 3 p
    let no5 := !has5 && Nat.blt 5 41 && match rest with | [] => true | p :: _ => Nat.blt 5 p
    let no7 := !has7 && Nat.blt 7 41 && match rest with | [] => true | p :: _ => Nat.blt 7 p
    cond (isEulerCeilingExceeded5 has3 no3 no5 no7 has11 has19 eNum eDen) true
      (cond (Nat.ble (Nat.mul 299833 (Nat.mul uNum sufNum)) (Nat.mul 571200 (Nat.mul uDen sufDen))) true
        (let maxCount := Nat.add (Nat.add count remLen) 3
         let omegaPruned :=
           cond has3
             (cond (true && no5) (Nat.blt maxCount 8)
               (Nat.blt maxCount UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND))
             (cond no3
               (cond no5 (Nat.blt maxCount UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND)
                 (Nat.blt maxCount UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND))
               false)
         cond omegaPruned true
           (cond (isSmallCofactorOverflow lNum lDen) true
             (match rest with
              | [] =>
                let k := leafKey mask v3Fixed4 v7Fixed2
                (k == 740 && has3 && !v3Fixed4 && !v7Fixed2 && chosen == [23, 17, 13, 11, 3]) ||
                (k == 868 && has3 && !v3Fixed4 && !v7Fixed2 && chosen == [23, 19, 13, 11, 3]) ||
                (k == 932 && has3 && !v3Fixed4 && !v7Fixed2 && chosen == [23, 19, 17, 11, 3]) ||
                (k == 964 && has3 && !v3Fixed4 && !v7Fixed2 && chosen == [23, 19, 17, 13, 3])
              | p :: ps =>
                let pm1 := Nat.sub p 1
                let nextSufNum := Nat.div sufNum p; let nextSufDen := Nat.div sufDen pm1
                let nextRemLen := Nat.sub remLen 1; let nextBit := Nat.mul bit 2
                let nextMask := Nat.add mask bit; let nextCount := Nat.add count 1
                let nextENum := Nat.mul eNum p; let nextEDen := Nat.mul eDen pm1
                cond (Nat.beq p 3)
                  (checkSkelDFS ps nextSufNum nextSufDen nextRemLen (3 :: chosen) true has5 has7 has11 has19 true false
                     nextCount nextENum nextEDen (Nat.mul uNum SIGMA_3_4) (Nat.mul uDen POW_3_4)
                     (Nat.mul lNum SIGMA_3_4) (Nat.mul lDen POW_3_4) nextMask nextBit &&
                   checkSkelDFS ps nextSufNum nextSufDen nextRemLen (3 :: chosen) true has5 has7 has11 has19 false false
                     nextCount nextENum nextEDen (Nat.mul uNum 3) (Nat.mul uDen 2)
                     (Nat.mul lNum SIGMA_3_12) (Nat.mul lDen POW_3_12) nextMask nextBit &&
                   checkSkelDFS ps nextSufNum nextSufDen nextRemLen chosen false has5 has7 has11 has19 false false
                     count eNum eDen uNum uDen lNum lDen mask nextBit)
                  (cond (Nat.beq p 7 && !has3)
                    (checkSkelDFS ps nextSufNum nextSufDen nextRemLen (7 :: chosen) false has5 true has11 has19 v3Fixed4 true
                       nextCount nextENum nextEDen (Nat.mul uNum SIGMA_7_2) (Nat.mul uDen POW_7_2)
                       (Nat.mul lNum SIGMA_7_2) (Nat.mul lDen POW_7_2) nextMask nextBit &&
                     checkSkelDFS ps nextSufNum nextSufDen nextRemLen (7 :: chosen) false has5 true has11 has19 v3Fixed4 false
                       nextCount nextENum nextEDen (Nat.mul uNum 7) (Nat.mul uDen 6)
                       (Nat.mul lNum SIGMA_7_4) (Nat.mul lDen POW_7_4) nextMask nextBit &&
                     checkSkelDFS ps nextSufNum nextSufDen nextRemLen chosen false has5 false has11 has19 v3Fixed4 false
                       count eNum eDen uNum uDen lNum lDen mask nextBit)
                    (let forbidden := (Nat.beq p 11 && v3Fixed4) || (Nat.beq p 19 && v7Fixed2)
                     let incOk :=
                       cond forbidden true
                         (let e0 := minExpFor has3 p; let powP := Nat.pow p e0
                          let sigP := Nat.div (Nat.sub (Nat.mul powP p) 1) pm1
                          checkSkelDFS ps nextSufNum nextSufDen nextRemLen (p :: chosen) has3 (has5 || Nat.beq p 5)
                            (has7 || Nat.beq p 7) (has11 || Nat.beq p 11) (has19 || Nat.beq p 19) v3Fixed4 v7Fixed2
                            nextCount nextENum nextEDen (Nat.mul uNum p) (Nat.mul uDen pm1)
                            (Nat.mul lNum sigP) (Nat.mul lDen powP) nextMask nextBit)
                     incOk &&
                     checkSkelDFS ps nextSufNum nextSufDen nextRemLen chosen has3 has5 has7 has11 has19 v3Fixed4 v7Fixed2
                       count eNum eDen uNum uDen lNum lDen mask nextBit))))))

private theorem skel_imp_dfs :
    ∀ (rest : List Nat) (sufNum sufDen remLen : Nat) (chosen : List Nat)
      (has3 has5 has7 has11 has19 v3Fixed4 v7Fixed2 : Bool)
      (count eNum eDen uNum uDen lNum lDen mask bit : Nat),
      checkSkelDFS rest sufNum sufDen remLen chosen has3 has5 has7 has11 has19 v3Fixed4 v7Fixed2
        count eNum eDen uNum uDen lNum lDen mask bit = true →
      checkCustomMPDFS (·.initExps)
        (fun h3 ch ent f s => checkThreePrimeTree 41 571200 299833 h3 ch ent f s.tree)
        3 41 571200 299833 true fourthLargest29Certs 16
        rest sufNum sufDen remLen chosen has3 has5 has7 has11 has19 v3Fixed4 v7Fixed2
        count eNum eDen uNum uDen lNum lDen mask bit = true
  | rest, sufNum, sufDen, remLen, chosen, has3, has5, has7, has11, has19, v3Fixed4, v7Fixed2,
    count, eNum, eDen, uNum, uDen, lNum, lDen, mask, bit, h => by
    unfold checkSkelDFS at h
    unfold checkCustomMPDFS
    have hor : ∀ a b : Bool, (a || b) = true → a = true ∨ b = true := by
      intro a b hab; cases a <;> cases b <;> simp_all
    have hand : ∀ a b : Bool, (a && b) = true → a = true ∧ b = true := by
      intro a b hab; cases a <;> cases b <;> simp_all
    cases rest with
    | nil =>
      dsimp only at h ⊢
      cases h1 : isEulerCeilingExceeded5 has3 (!has3 && Nat.blt 3 41 && true)
          (!has5 && Nat.blt 5 41 && true) (!has7 && Nat.blt 7 41 && true) has11 has19 eNum eDen
      · simp only [h1, cond_false] at h ⊢
        cases h2 : Nat.ble (Nat.mul 299833 (Nat.mul uNum sufNum)) (Nat.mul 571200 (Nat.mul uDen sufDen))
        · simp only [h2, cond_false] at h ⊢
          cases h3 : (cond has3
            (cond (true && (!has5 && Nat.blt 5 41 && true)) (Nat.blt (Nat.add (Nat.add count remLen) 3) 8)
              (Nat.blt (Nat.add (Nat.add count remLen) 3) UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND))
            (cond (!has3 && Nat.blt 3 41 && true)
              (cond (!has5 && Nat.blt 5 41 && true) (Nat.blt (Nat.add (Nat.add count remLen) 3) UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND)
                (Nat.blt (Nat.add (Nat.add count remLen) 3) UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND))
              false))
          · simp only [h3, cond_false] at h ⊢
            cases h4 : isSmallCofactorOverflow lNum lDen
            · simp only [h4, cond_false] at h ⊢
              rcases hor _ _ h with h123 | hL3
              · rcases hor _ _ h123 with h12 | hL2
                · rcases hor _ _ h12 with hL0 | hL1
                  · rcases hand _ _ hL0 with ⟨ha, hch⟩; rcases hand _ _ ha with ⟨hb, hv7⟩
                    rcases hand _ _ hb with ⟨hc, hv3⟩; rcases hand _ _ hc with ⟨hk, hh3⟩
                    have hk' : leafKey mask v3Fixed4 v7Fixed2 = 740 := eq_of_beq hk
                    have hch' : chosen = [23, 17, 13, 11, 3] := eq_of_beq hch
                    have hv3' : v3Fixed4 = false := by cases v3Fixed4 <;> simp_all
                    have hv7' : v7Fixed2 = false := by cases v7Fixed2 <;> simp_all
                    rw [hk', hch', hh3, hv3', hv7']; exact leaf0_ok
                  · rcases hand _ _ hL1 with ⟨ha, hch⟩; rcases hand _ _ ha with ⟨hb, hv7⟩
                    rcases hand _ _ hb with ⟨hc, hv3⟩; rcases hand _ _ hc with ⟨hk, hh3⟩
                    have hk' : leafKey mask v3Fixed4 v7Fixed2 = 868 := eq_of_beq hk
                    have hch' : chosen = [23, 19, 13, 11, 3] := eq_of_beq hch
                    have hv3' : v3Fixed4 = false := by cases v3Fixed4 <;> simp_all
                    have hv7' : v7Fixed2 = false := by cases v7Fixed2 <;> simp_all
                    rw [hk', hch', hh3, hv3', hv7']; exact leaf1_ok
                · rcases hand _ _ hL2 with ⟨ha, hch⟩; rcases hand _ _ ha with ⟨hb, hv7⟩
                  rcases hand _ _ hb with ⟨hc, hv3⟩; rcases hand _ _ hc with ⟨hk, hh3⟩
                  have hk' : leafKey mask v3Fixed4 v7Fixed2 = 932 := eq_of_beq hk
                  have hch' : chosen = [23, 19, 17, 11, 3] := eq_of_beq hch
                  have hv3' : v3Fixed4 = false := by cases v3Fixed4 <;> simp_all
                  have hv7' : v7Fixed2 = false := by cases v7Fixed2 <;> simp_all
                  rw [hk', hch', hh3, hv3', hv7']; exact leaf2_ok
              · rcases hand _ _ hL3 with ⟨ha, hch⟩; rcases hand _ _ ha with ⟨hb, hv7⟩
                rcases hand _ _ hb with ⟨hc, hv3⟩; rcases hand _ _ hc with ⟨hk, hh3⟩
                have hk' : leafKey mask v3Fixed4 v7Fixed2 = 964 := eq_of_beq hk
                have hch' : chosen = [23, 19, 17, 13, 3] := eq_of_beq hch
                have hv3' : v3Fixed4 = false := by cases v3Fixed4 <;> simp_all
                have hv7' : v7Fixed2 = false := by cases v7Fixed2 <;> simp_all
                rw [hk', hch', hh3, hv3', hv7']; exact leaf3_ok
            · simp only [cond_true]
          · simp only [cond_true]
        · simp only [cond_true]
      · simp only [cond_true]
    | cons p ps =>
      dsimp only at h ⊢
      cases h1 : isEulerCeilingExceeded5 has3 (!has3 && Nat.blt 3 41 && Nat.blt 3 p)
          (!has5 && Nat.blt 5 41 && Nat.blt 5 p) (!has7 && Nat.blt 7 41 && Nat.blt 7 p) has11 has19 eNum eDen
      · simp only [h1, cond_false] at h ⊢
        cases h2 : Nat.ble (Nat.mul 299833 (Nat.mul uNum sufNum)) (Nat.mul 571200 (Nat.mul uDen sufDen))
        · simp only [h2, cond_false] at h ⊢
          cases h3 : (cond has3
            (cond (true && (!has5 && Nat.blt 5 41 && Nat.blt 5 p)) (Nat.blt (Nat.add (Nat.add count remLen) 3) 8)
              (Nat.blt (Nat.add (Nat.add count remLen) 3) UALBF.Manifest.BASELINE_MIN_PRIME_FACTORS_PROOF_BOUND))
            (cond (!has3 && Nat.blt 3 41 && Nat.blt 3 p)
              (cond (!has5 && Nat.blt 5 41 && Nat.blt 5 p) (Nat.blt (Nat.add (Nat.add count remLen) 3) UALBF.Manifest.PRASAD_SUNITHA_PROOF_BOUND)
                (Nat.blt (Nat.add (Nat.add count remLen) 3) UALBF.Manifest.DIV_5_COPRIME_3_PROOF_BOUND))
              false))
          · simp only [h3, cond_false] at h ⊢
            cases h4 : isSmallCofactorOverflow lNum lDen
            · simp only [h4, cond_false] at h ⊢
              cases hp3 : Nat.beq p 3 with
              | true =>
                simp only [hp3, cond_true] at h ⊢
                rcases hand _ _ h with ⟨h12, h3'⟩; rcases hand _ _ h12 with ⟨h1', h2'⟩
                rw [skel_imp_dfs ps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1',
                    skel_imp_dfs ps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h2',
                    skel_imp_dfs ps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h3']; rfl
              | false =>
                simp only [hp3, cond_false] at h ⊢
                cases hp7 : (Nat.beq p 7 && !has3) with
                | true =>
                  simp only [hp7, cond_true] at h ⊢
                  rcases hand _ _ h with ⟨h12, h3'⟩; rcases hand _ _ h12 with ⟨h1', h2'⟩
                  rw [skel_imp_dfs ps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1',
                      skel_imp_dfs ps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h2',
                      skel_imp_dfs ps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h3']; rfl
                | false =>
                  simp only [hp7, cond_false] at h ⊢
                  rcases hand _ _ h with ⟨hinc, hexc⟩
                  rw [skel_imp_dfs ps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hexc]
                  cases hforb : ((Nat.beq p 11 && v3Fixed4) || (Nat.beq p 19 && v7Fixed2)) with
                  | true => simp only [hforb, cond_true] at hinc ⊢; rfl
                  | false =>
                    simp only [hforb, cond_false] at hinc ⊢
                    rw [skel_imp_dfs ps _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hinc]; rfl
            · simp only [cond_true]
          · simp only [cond_true]
        · simp only [cond_true]
      · simp only [cond_true]

private theorem skel_ok : checkSkelDFS fourthLargest29Primes (prodList fourthLargest29Primes)
    (prodPredList fourthLargest29Primes) fourthLargest29Primes.length []
    false false false false false false false 0 1 1 1 1 1 1 0 1 = true := rfl

theorem fourthLargest29DFS_ok :
    checkThreePrimeBound 41 571200 299833 true fourthLargest29Primes 16 fourthLargest29Certs = true :=
  skel_imp_dfs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ skel_ok

end UALBF.QPN.SecondLargest.FourthLargest29Cert
