import Quasiperfect.Kernel.HagisCohenVerifier
import QuasiperfectCerts.HagisCohenCert1
import QuasiperfectCerts.HagisCohenCert2
import QuasiperfectCerts.HagisCohenCert3
import QuasiperfectCerts.HagisCohenCert4
import QuasiperfectCerts.HagisCohenCert5
import QuasiperfectCerts.HagisCohenCert6
import QuasiperfectCerts.HagisCohenCert7
import QuasiperfectCerts.HagisCohenCert8
/-!
# Hagis & Cohen (1982) 3-Divisible 7-Factor Bound Assembly

Combines the independently kernel-verified sub-certificates from
`HagisCohenCert1`..`HagisCohenCert8` to prove unconditionally that
every 3-divisible quasiperfect number has at least 7 distinct prime factors.
-/

namespace UALBF.QPN.HagisCohen

private abbrev S := Cert.splitExp
private abbrev B := Cert.branchNext
private abbrev m8 := ExpWitness.mod8
private abbrev m3 := ExpWitness.mod3
private abbrev ct := ExpWitness.cattaneo
private abbrev cp := ExpWitness.coprime

private lemma checkCompOutside_add (allowed : List Nat) (a b start : Nat)
    (ha : checkCompOutside allowed a start = true)
    (hb : checkCompOutside allowed b (start + a) = true) :
    checkCompOutside allowed (a + b) start = true := by
  induction a generalizing start with
  | zero => simpa using hb
  | succ a ih =>
    have h1 : a + 1 + b = (a + b) + 1 := by omega
    rw [h1]
    unfold checkCompOutside at ha ⊢
    generalize hc : cond (memNat start allowed) true (isComposite start) = c at ha ⊢
    cases c with
    | false => cases ha
    | true =>
      simp only [cond_true] at ha ⊢
      have hstart : start + 1 + a = start + (a + 1) := by omega
      exact ih (start + 1) ha (by rw [hstart]; exact hb)

private lemma verifyBranchList_append {f : Cert → List Entry → Nat → Nat → Bool}
    {xs ys : List (Nat × Nat × List (Nat × ExpWitness) × Cert)}
    {es : List Entry} {lastP T rem : Nat}
    (hx : verifyBranchList f xs es lastP T rem = true)
    (hy : verifyBranchList f ys es lastP T rem = true) :
    verifyBranchList f (xs ++ ys) es lastP T rem = true := by
  induction xs with
  | nil => exact hy
  | cons a as ih =>
    rcases a with ⟨p, eInit, wits, child⟩
    simp only [List.cons_append, verifyBranchList, Bool.and_eq_true] at hx ⊢
    exact ⟨hx.1, ih hx.2⟩

private lemma verifyBranchList_cons {f : Cert → List Entry → Nat → Nat → Bool}
    {p eInit : Nat} {wits : List (Nat × ExpWitness)} {child : Cert}
    {rest : List (Nat × Nat × List (Nat × ExpWitness) × Cert)}
    {es : List Entry} {lastP T rem : Nat}
    (hhead : (Nat.blt lastP p && Nat.blt p T &&
      Nat.beq (Nat.mod eInit 2) 0 && Nat.ble 2 eInit &&
      checkEvenRange es p wits (Nat.div (Nat.sub eInit 2) 2) 2) = true)
    (hchild : f child ({ p := p, e := eInit, fixed := false } :: es) p (Nat.sub rem 1) = true)
    (hrest : verifyBranchList f rest es lastP T rem = true) :
    verifyBranchList f ((p, eInit, wits, child) :: rest) es lastP T rem = true := by
  unfold verifyBranchList
  rw [hhead, hchild, hrest]
  rfl

private lemma verifyCert_splitExp_ok {fuel idx eNext : Nat} {wits : List (Nat × ExpWitness)}
    {cEq cGe : Cert} {es : List Entry} {lastP rem : Nat} {x : Entry}
    (hget : es[idx]? = some x)
    (hhead : (!x.fixed && Nat.beq (Nat.mod x.e 2) 0 && Nat.beq (Nat.mod eNext 2) 0 &&
      Nat.blt x.e eNext &&
      checkEvenRange es x.p wits (Nat.sub (Nat.div (Nat.sub eNext x.e) 2) 1) (Nat.add x.e 2)) = true)
    (hEq : verifyCert fuel cEq (updateEntry idx x.e true es) lastP rem = true)
    (hGe : verifyCert fuel cGe (updateEntry idx eNext false es) lastP rem = true) :
    verifyCert (fuel + 1) (Cert.splitExp idx eNext wits cEq cGe) es lastP rem = true := by
  simp only [verifyCert, verifyCertWithCeiling] at hEq hGe ⊢
  rw [hget]
  dsimp only
  rw [hhead, hEq, hGe]
  rfl

private lemma verifyCert_branchNext_ok {fuel T lastP rem : Nat}
    {ps : List (Nat × Nat × List (Nat × ExpWitness) × Cert)}
    {cTail : Cert} {es : List Entry} {primes : List Nat}
    (hmap : ps.map (fun t => t.1) = primes)
    (hhead : (Nat.ble 1 rem && Nat.ble (uNumOf es) (Nat.mul 2 (uDenOf es)) &&
      Nat.blt lastP T) = true)
    (hcomp : checkCompOutside primes (Nat.sub (Nat.sub T lastP) 1) (Nat.add lastP 1) = true)
    (hps : verifyBranchList (verifyCert fuel) ps es lastP T rem = true)
    (htail : verifyCert fuel cTail es (Nat.sub T 1) rem = true) :
    verifyCert (fuel + 1) (Cert.branchNext ps T cTail) es lastP rem = true := by
  simp only [verifyCert, verifyCertWithCeiling] at hps htail ⊢
  have hps' : verifyBranchList (verifyCertWithCeiling 0 0 fuel) ps es lastP T rem = true := hps
  rw [hmap, hhead, hcomp, hps', htail]
  rfl


private lemma map_fst_append {α : Type} {xs ys : List (Nat × α)} {px py : List Nat}
    (hx : xs.map (fun t => t.1) = px) (hy : ys.map (fun t => t.1) = py) :
    (xs ++ ys).map (fun t => t.1) = px ++ py := by
  rw [List.map_append, hx, hy]

private noncomputable def skel_3_ps : List (Nat × Nat × List (Nat × ExpWitness) × Cert) :=
  [(19, 16, [(2, m8), (4, (ct 151)), (6, m8), (8, m3), (10, m8), (12, (ct 599)), (14, m8)], subCert_3), (23, 4, [(2, (ct 7))], subCert_4), (29, 22, [(2, m8), (4, m8), (6, (ct 7)), (8, (ct 13)), (10, m8), (12, m8), (14, (ct 13)), (16, (ct 3911)), (18, m8), (20, m8)], subCert_5), (31, 6, [(2, m3), (4, (cp 5))], subCert_6), (37, 22, [(2, m8), (4, m8), (6, (ct 71)), (8, m3), (10, m8), (12, m8), (14, m3), (16, (ct 613)), (18, m8), (20, m8)], subCert_7), (41, 2, [], subCert_8), ((42 + 1), 4, [(2, m8)], subCert_9), (47, 6, [(2, (ct 37)), (4, (ct 31))], subCert_10), (53, 22, [(2, m8), (4, m8), (6, (ct 29)), (8, (ct 7)), (10, m8), (12, m8), (14, (ct 7)), (16, (ct 647)), (18, m8), (20, m8)], subCert_11), (59, 12, [(2, m8), (4, (ct 151)), (6, m8), (8, (ct 3541)), (10, m8)], subCert_12), (61, 6, [(2, m8), (4, m8)], subCert_13), (67, 4, [(2, m8)], subCert_14), (71, 2, [], subCert_15), (73, 16, [(2, m3), (4, m8), (6, m8), (8, m3), (10, (ct 23)), (12, m8), (14, m8)], subCert_16), (79, 4, [(2, m3)], subCert_17), (83, 4, [(2, m8)], subCert_18), (89, 2, [], subCert_19), (97, 10, [(2, m3), (4, m8), (6, m8), (8, m3)], subCert_20), (101, 14, [(2, m8), (4, m8), (6, (ct 71)), (8, (ct 10303)), (10, m8), (12, m8)], subCert_21), (103, 4, [(2, m3)], subCert_22), (107, 4, [(2, m8)], subCert_23), (109, 6, [(2, m8), (4, m8)], subCert_24), (113, 10, [(2, (ct 13)), (4, m8), (6, m8), (8, (ct 13))], subCert_25), (127, 4, [(2, m3)], subCert_26), (131, 16, [(2, m8), (4, (cp 5)), (6, m8), (8, (ct 17293)), (10, m8), (12, (ct 13)), (14, m8)], subCert_27), (137, 10, [(2, (ct 7)), (4, m8), (6, m8), (8, (ct 7))], subCert_28), (139, 4, [(2, m8)], subCert_29), (149, 6, [(2, m8), (4, m8)], subCert_30), (151, 6, [(2, m3), (4, (cp 5))], subCert_31), (157, 16, [(2, m8), (4, m8), (6, (ct 12503)), (8, m3), (10, m8), (12, m8), (14, m3)], subCert_32), (163, 12, [(2, m8), (4, (ct 31)), (6, m8), (8, m3), (10, m8)], subCert_33), (167, 2, [], subCert_34), (173, 6, [(2, m8), (4, m8)], subCert_35), (179, 4, [(2, m8)], subCert_36), (181, 16, [(2, m8), (4, m8), (6, (ct 29)), (8, m3), (10, m8), (12, m8), (14, m3)], subCert_37), (191, 10, [(2, (ct 7)), (4, (cp 5)), (6, (ct 127)), (8, (ct 7))], subCert_38), (193, 16, [(2, m3), (4, m8), (6, m8), (8, m3), (10, (ct 23)), (12, m8), (14, m8)], subCert_39), (197, 14, [(2, m8), (4, m8), (6, (ct 7)), (8, (ct 37)), (10, m8), (12, m8)], subCert_40), (199, 10, [(2, m3), (4, (ct 71)), (6, (ct 29)), (8, m3)], subCert_41), (211, 12, [(2, m8), (4, (cp 5)), (6, m8), (8, m3), (10, m8)], subCert_42), (223, 12, [(2, m3), (4, (ct 181)), (6, (ct 29)), (8, m3), (10, (ct 23))], subCert_43), (227, 4, [(2, m8)], subCert_44), (229, 6, [(2, m8), (4, m8)], subCert_45), (233, 16, [(2, (ct 7)), (4, m8), (6, m8), (8, (ct 7)), (10, (ct 23)), (12, m8), (14, m8)], subCert_46), (239, 2, [], subCert_47), (241, 16, [(2, m3), (4, m8), (6, m8), (8, m3), (10, (ct 727)), (12, m8), (14, m8)], subCert_48), (251, 12, [(2, m8), (4, (cp 5)), (6, m8), (8, (ct 1471)), (10, m8)], subCert_49), (257, 16, [(2, (ct 61)), (4, m8), (6, m8), (8, (ct 61)), (10, (ct 23)), (12, m8), (14, m8)], subCert_50), (263, 4, [(2, (ct 7))], subCert_51), (269, 14, [(2, m8), (4, m8), (6, (ct 631)), (8, (ct 13)), (10, m8), (12, m8)], subCert_52), (271, 6, [(2, m3), (4, (cp 5))], subCert_53), (277, 16, [(2, m8), (4, m8), (6, (ct 29)), (8, m3), (10, m8), (12, m8), (14, m3)], subCert_54), (281, 10, [(2, (ct 109)), (4, m8), (6, m8), (8, (ct 109))], subCert_55), (283, 12, [(2, m8), (4, (ct 31)), (6, m8), (8, m3), (10, m8)], subCert_56), (293, 6, [(2, m8), (4, m8)], subCert_57), (307, 12, [(2, m8), (4, (ct 1621)), (6, m8), (8, m3), (10, m8)], subCert_58), (311, 2, [], subCert_59), (313, 16, [(2, m3), (4, m8), (6, m8), (8, m3), (10, (ct 199)), (12, m8), (14, m8)], subCert_60), (317, 6, [(2, m8), (4, m8)], subCert_61), (331, 12, [(2, m8), (4, (cp 5)), (6, m8), (8, m3), (10, m8)], subCert_62), (337, 16, [(2, m3), (4, m8), (6, m8), (8, m3), (10, (ct 463)), (12, m8), (14, m8)], subCert_63), (347, 12, [(2, m8), (4, (ct 311)), (6, m8), (8, (ct 7)), (10, m8)], subCert_64), (349, 6, [(2, m8), (4, m8)], subCert_65), (353, 2, [], subCert_66), (359, 4, [(2, (ct 7))], subCert_67), (367, 4, [(2, m3)], subCert_68)]

private def skel_3_primes : List Nat :=
  [19, 23, 29, 31, 37, 41, (42 + 1), 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367]

private theorem skel_3_ps_ok_0 :
    verifyBranchList (verifyCert 28) [(19, 16, [(2, m8), (4, (ct 151)), (6, m8), (8, m3), (10, m8), (12, (ct 599)), (14, m8)], subCert_3), (23, 4, [(2, (ct 7))], subCert_4), (29, 22, [(2, m8), (4, m8), (6, (ct 7)), (8, (ct 13)), (10, m8), (12, m8), (14, (ct 13)), (16, (ct 3911)), (18, m8), (20, m8)], subCert_5), (31, 6, [(2, m3), (4, (cp 5))], subCert_6), (37, 22, [(2, m8), (4, m8), (6, (ct 71)), (8, m3), (10, m8), (12, m8), (14, m3), (16, (ct 613)), (18, m8), (20, m8)], subCert_7), (41, 2, [], subCert_8), ((42 + 1), 4, [(2, m8)], subCert_9), (47, 6, [(2, (ct 37)), (4, (ct 31))], subCert_10), (53, 22, [(2, m8), (4, m8), (6, (ct 29)), (8, (ct 7)), (10, m8), (12, m8), (14, (ct 7)), (16, (ct 647)), (18, m8), (20, m8)], subCert_11), (59, 12, [(2, m8), (4, (ct 151)), (6, m8), (8, (ct 3541)), (10, m8)], subCert_12), (61, 6, [(2, m8), (4, m8)], subCert_13), (67, 4, [(2, m8)], subCert_14), (71, 2, [], subCert_15), (73, 16, [(2, m3), (4, m8), (6, m8), (8, m3), (10, (ct 23)), (12, m8), (14, m8)], subCert_16), (79, 4, [(2, m3)], subCert_17), (83, 4, [(2, m8)], subCert_18), (89, 2, [], subCert_19), (97, 10, [(2, m3), (4, m8), (6, m8), (8, m3)], subCert_20), (101, 14, [(2, m8), (4, m8), (6, (ct 71)), (8, (ct 10303)), (10, m8), (12, m8)], subCert_21), (103, 4, [(2, m3)], subCert_22), (107, 4, [(2, m8)], subCert_23), (109, 6, [(2, m8), (4, m8)], subCert_24), (113, 10, [(2, (ct 13)), (4, m8), (6, m8), (8, (ct 13))], subCert_25), (127, 4, [(2, m3)], subCert_26), (131, 16, [(2, m8), (4, (cp 5)), (6, m8), (8, (ct 17293)), (10, m8), (12, (ct 13)), (14, m8)], subCert_27)] [{ p := 17, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }, { p := 3, e := 4, fixed := true }] 17 373 3 = true :=
  verifyBranchList_cons rfl subCert_3_ok (verifyBranchList_cons rfl subCert_4_ok (verifyBranchList_cons rfl subCert_5_ok (verifyBranchList_cons rfl subCert_6_ok (verifyBranchList_cons rfl subCert_7_ok (verifyBranchList_cons rfl subCert_8_ok (verifyBranchList_cons rfl subCert_9_ok (verifyBranchList_cons rfl subCert_10_ok (verifyBranchList_cons rfl subCert_11_ok (verifyBranchList_cons rfl subCert_12_ok (verifyBranchList_cons rfl subCert_13_ok (verifyBranchList_cons rfl subCert_14_ok (verifyBranchList_cons rfl subCert_15_ok (verifyBranchList_cons rfl subCert_16_ok (verifyBranchList_cons rfl subCert_17_ok (verifyBranchList_cons rfl subCert_18_ok (verifyBranchList_cons rfl subCert_19_ok (verifyBranchList_cons rfl subCert_20_ok (verifyBranchList_cons rfl subCert_21_ok (verifyBranchList_cons rfl subCert_22_ok (verifyBranchList_cons rfl subCert_23_ok (verifyBranchList_cons rfl subCert_24_ok (verifyBranchList_cons rfl subCert_25_ok (verifyBranchList_cons rfl subCert_26_ok (verifyBranchList_cons rfl subCert_27_ok (rfl)))))))))))))))))))))))))

private theorem skel_3_ps_ok_1 :
    verifyBranchList (verifyCert 28) [(137, 10, [(2, (ct 7)), (4, m8), (6, m8), (8, (ct 7))], subCert_28), (139, 4, [(2, m8)], subCert_29), (149, 6, [(2, m8), (4, m8)], subCert_30), (151, 6, [(2, m3), (4, (cp 5))], subCert_31), (157, 16, [(2, m8), (4, m8), (6, (ct 12503)), (8, m3), (10, m8), (12, m8), (14, m3)], subCert_32), (163, 12, [(2, m8), (4, (ct 31)), (6, m8), (8, m3), (10, m8)], subCert_33), (167, 2, [], subCert_34), (173, 6, [(2, m8), (4, m8)], subCert_35), (179, 4, [(2, m8)], subCert_36), (181, 16, [(2, m8), (4, m8), (6, (ct 29)), (8, m3), (10, m8), (12, m8), (14, m3)], subCert_37), (191, 10, [(2, (ct 7)), (4, (cp 5)), (6, (ct 127)), (8, (ct 7))], subCert_38), (193, 16, [(2, m3), (4, m8), (6, m8), (8, m3), (10, (ct 23)), (12, m8), (14, m8)], subCert_39), (197, 14, [(2, m8), (4, m8), (6, (ct 7)), (8, (ct 37)), (10, m8), (12, m8)], subCert_40), (199, 10, [(2, m3), (4, (ct 71)), (6, (ct 29)), (8, m3)], subCert_41), (211, 12, [(2, m8), (4, (cp 5)), (6, m8), (8, m3), (10, m8)], subCert_42), (223, 12, [(2, m3), (4, (ct 181)), (6, (ct 29)), (8, m3), (10, (ct 23))], subCert_43), (227, 4, [(2, m8)], subCert_44), (229, 6, [(2, m8), (4, m8)], subCert_45), (233, 16, [(2, (ct 7)), (4, m8), (6, m8), (8, (ct 7)), (10, (ct 23)), (12, m8), (14, m8)], subCert_46), (239, 2, [], subCert_47), (241, 16, [(2, m3), (4, m8), (6, m8), (8, m3), (10, (ct 727)), (12, m8), (14, m8)], subCert_48), (251, 12, [(2, m8), (4, (cp 5)), (6, m8), (8, (ct 1471)), (10, m8)], subCert_49), (257, 16, [(2, (ct 61)), (4, m8), (6, m8), (8, (ct 61)), (10, (ct 23)), (12, m8), (14, m8)], subCert_50), (263, 4, [(2, (ct 7))], subCert_51), (269, 14, [(2, m8), (4, m8), (6, (ct 631)), (8, (ct 13)), (10, m8), (12, m8)], subCert_52)] [{ p := 17, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }, { p := 3, e := 4, fixed := true }] 17 373 3 = true :=
  verifyBranchList_cons rfl subCert_28_ok (verifyBranchList_cons rfl subCert_29_ok (verifyBranchList_cons rfl subCert_30_ok (verifyBranchList_cons rfl subCert_31_ok (verifyBranchList_cons rfl subCert_32_ok (verifyBranchList_cons rfl subCert_33_ok (verifyBranchList_cons rfl subCert_34_ok (verifyBranchList_cons rfl subCert_35_ok (verifyBranchList_cons rfl subCert_36_ok (verifyBranchList_cons rfl subCert_37_ok (verifyBranchList_cons rfl subCert_38_ok (verifyBranchList_cons rfl subCert_39_ok (verifyBranchList_cons rfl subCert_40_ok (verifyBranchList_cons rfl subCert_41_ok (verifyBranchList_cons rfl subCert_42_ok (verifyBranchList_cons rfl subCert_43_ok (verifyBranchList_cons rfl subCert_44_ok (verifyBranchList_cons rfl subCert_45_ok (verifyBranchList_cons rfl subCert_46_ok (verifyBranchList_cons rfl subCert_47_ok (verifyBranchList_cons rfl subCert_48_ok (verifyBranchList_cons rfl subCert_49_ok (verifyBranchList_cons rfl subCert_50_ok (verifyBranchList_cons rfl subCert_51_ok (verifyBranchList_cons rfl subCert_52_ok (rfl)))))))))))))))))))))))))

private theorem skel_3_ps_ok_2 :
    verifyBranchList (verifyCert 28) [(271, 6, [(2, m3), (4, (cp 5))], subCert_53), (277, 16, [(2, m8), (4, m8), (6, (ct 29)), (8, m3), (10, m8), (12, m8), (14, m3)], subCert_54), (281, 10, [(2, (ct 109)), (4, m8), (6, m8), (8, (ct 109))], subCert_55), (283, 12, [(2, m8), (4, (ct 31)), (6, m8), (8, m3), (10, m8)], subCert_56), (293, 6, [(2, m8), (4, m8)], subCert_57), (307, 12, [(2, m8), (4, (ct 1621)), (6, m8), (8, m3), (10, m8)], subCert_58), (311, 2, [], subCert_59), (313, 16, [(2, m3), (4, m8), (6, m8), (8, m3), (10, (ct 199)), (12, m8), (14, m8)], subCert_60), (317, 6, [(2, m8), (4, m8)], subCert_61), (331, 12, [(2, m8), (4, (cp 5)), (6, m8), (8, m3), (10, m8)], subCert_62), (337, 16, [(2, m3), (4, m8), (6, m8), (8, m3), (10, (ct 463)), (12, m8), (14, m8)], subCert_63), (347, 12, [(2, m8), (4, (ct 311)), (6, m8), (8, (ct 7)), (10, m8)], subCert_64), (349, 6, [(2, m8), (4, m8)], subCert_65), (353, 2, [], subCert_66), (359, 4, [(2, (ct 7))], subCert_67), (367, 4, [(2, m3)], subCert_68)] [{ p := 17, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }, { p := 3, e := 4, fixed := true }] 17 373 3 = true :=
  verifyBranchList_cons rfl subCert_53_ok (verifyBranchList_cons rfl subCert_54_ok (verifyBranchList_cons rfl subCert_55_ok (verifyBranchList_cons rfl subCert_56_ok (verifyBranchList_cons rfl subCert_57_ok (verifyBranchList_cons rfl subCert_58_ok (verifyBranchList_cons rfl subCert_59_ok (verifyBranchList_cons rfl subCert_60_ok (verifyBranchList_cons rfl subCert_61_ok (verifyBranchList_cons rfl subCert_62_ok (verifyBranchList_cons rfl subCert_63_ok (verifyBranchList_cons rfl subCert_64_ok (verifyBranchList_cons rfl subCert_65_ok (verifyBranchList_cons rfl subCert_66_ok (verifyBranchList_cons rfl subCert_67_ok (verifyBranchList_cons rfl subCert_68_ok (rfl))))))))))))))))

private theorem skel_3_comp_0 : checkCompOutside skel_3_primes 30 18 = true := rfl
private theorem skel_3_comp_1 : checkCompOutside skel_3_primes 30 48 = true := rfl
private theorem skel_3_comp_2 : checkCompOutside skel_3_primes 30 78 = true := rfl
private theorem skel_3_comp_3 : checkCompOutside skel_3_primes 30 108 = true := rfl
private theorem skel_3_comp_4 : checkCompOutside skel_3_primes 30 138 = true := rfl
private theorem skel_3_comp_5 : checkCompOutside skel_3_primes 30 168 = true := rfl
private theorem skel_3_comp_6 : checkCompOutside skel_3_primes 30 198 = true := rfl
private theorem skel_3_comp_7 : checkCompOutside skel_3_primes 30 228 = true := rfl
private theorem skel_3_comp_8 : checkCompOutside skel_3_primes 30 258 = true := rfl
private theorem skel_3_comp_9 : checkCompOutside skel_3_primes 30 288 = true := rfl
private theorem skel_3_comp_10 : checkCompOutside skel_3_primes 30 318 = true := rfl
private theorem skel_3_comp_11 : checkCompOutside skel_3_primes 25 348 = true := rfl

private noncomputable def skel_3 : Cert :=
  B skel_3_ps 373 subCert_69

private theorem skel_3_ok :
    verifyCert 29 skel_3 [{ p := 17, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }, { p := 3, e := 4, fixed := true }] 17 3 = true :=
  verifyCert_branchNext_ok (primes := skel_3_primes) rfl rfl (checkCompOutside_add skel_3_primes 30 325 18 skel_3_comp_0 (checkCompOutside_add skel_3_primes 30 295 48 skel_3_comp_1 (checkCompOutside_add skel_3_primes 30 265 78 skel_3_comp_2 (checkCompOutside_add skel_3_primes 30 235 108 skel_3_comp_3 (checkCompOutside_add skel_3_primes 30 205 138 skel_3_comp_4 (checkCompOutside_add skel_3_primes 30 175 168 skel_3_comp_5 (checkCompOutside_add skel_3_primes 30 145 198 skel_3_comp_6 (checkCompOutside_add skel_3_primes 30 115 228 skel_3_comp_7 (checkCompOutside_add skel_3_primes 30 85 258 skel_3_comp_8 (checkCompOutside_add skel_3_primes 30 55 288 skel_3_comp_9 (checkCompOutside_add skel_3_primes 30 25 318 skel_3_comp_10 (skel_3_comp_11)))))))))))) (verifyBranchList_append skel_3_ps_ok_0 (verifyBranchList_append skel_3_ps_ok_1 (skel_3_ps_ok_2))) subCert_69_ok

private noncomputable def skel_2_ps : List (Nat × Nat × List (Nat × ExpWitness) × Cert) :=
  [(7, 4, [(2, m3)], subCert_0), (11, 16, [(2, m8), (4, (cp 5)), (6, m8), (8, (ct 7)), (10, m8), (12, (ct 1093)), (14, m8)], subCert_1), (13, 6, [(2, m8), (4, m8)], subCert_2), (17, 2, [], skel_3), (19, 16, [(2, m8), (4, (ct 151)), (6, m8), (8, m3), (10, m8), (12, (ct 599)), (14, m8)], subCert_70), (23, 4, [(2, (ct 7))], subCert_71), (29, 22, [(2, m8), (4, m8), (6, (ct 7)), (8, (ct 13)), (10, m8), (12, m8), (14, (ct 13)), (16, (ct 3911)), (18, m8), (20, m8)], subCert_72), (31, 6, [(2, m3), (4, (cp 5))], subCert_73), (37, 22, [(2, m8), (4, m8), (6, (ct 71)), (8, m3), (10, m8), (12, m8), (14, m3), (16, (ct 613)), (18, m8), (20, m8)], subCert_74), (41, 2, [], subCert_75), ((42 + 1), 4, [(2, m8)], subCert_76), (47, 6, [(2, (ct 37)), (4, (ct 31))], subCert_77)]

private def skel_2_primes : List Nat :=
  [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, (42 + 1), 47]

private theorem skel_2_ps_ok_0 :
    verifyBranchList (verifyCert 29) [(7, 4, [(2, m3)], subCert_0), (11, 16, [(2, m8), (4, (cp 5)), (6, m8), (8, (ct 7)), (10, m8), (12, (ct 1093)), (14, m8)], subCert_1), (13, 6, [(2, m8), (4, m8)], subCert_2), (17, 2, [], skel_3), (19, 16, [(2, m8), (4, (ct 151)), (6, m8), (8, m3), (10, m8), (12, (ct 599)), (14, m8)], subCert_70), (23, 4, [(2, (ct 7))], subCert_71), (29, 22, [(2, m8), (4, m8), (6, (ct 7)), (8, (ct 13)), (10, m8), (12, m8), (14, (ct 13)), (16, (ct 3911)), (18, m8), (20, m8)], subCert_72), (31, 6, [(2, m3), (4, (cp 5))], subCert_73), (37, 22, [(2, m8), (4, m8), (6, (ct 71)), (8, m3), (10, m8), (12, m8), (14, m3), (16, (ct 613)), (18, m8), (20, m8)], subCert_74), (41, 2, [], subCert_75), ((42 + 1), 4, [(2, m8)], subCert_76), (47, 6, [(2, (ct 37)), (4, (ct 31))], subCert_77)] [{ p := 5, e := 6, fixed := false }, { p := 3, e := 4, fixed := true }] 5 53 4 = true :=
  verifyBranchList_cons rfl subCert_0_ok (verifyBranchList_cons rfl subCert_1_ok (verifyBranchList_cons rfl subCert_2_ok (verifyBranchList_cons rfl skel_3_ok (verifyBranchList_cons rfl subCert_70_ok (verifyBranchList_cons rfl subCert_71_ok (verifyBranchList_cons rfl subCert_72_ok (verifyBranchList_cons rfl subCert_73_ok (verifyBranchList_cons rfl subCert_74_ok (verifyBranchList_cons rfl subCert_75_ok (verifyBranchList_cons rfl subCert_76_ok (verifyBranchList_cons rfl subCert_77_ok (rfl))))))))))))

private theorem skel_2_comp_0 : checkCompOutside skel_2_primes 30 6 = true := rfl
private theorem skel_2_comp_1 : checkCompOutside skel_2_primes 17 36 = true := rfl

private noncomputable def skel_2 : Cert :=
  B skel_2_ps 53 subCert_78

private theorem skel_2_ok :
    verifyCert 30 skel_2 [{ p := 5, e := 6, fixed := false }, { p := 3, e := 4, fixed := true }] 5 4 = true :=
  verifyCert_branchNext_ok (primes := skel_2_primes) rfl rfl (checkCompOutside_add skel_2_primes 30 17 6 skel_2_comp_0 (skel_2_comp_1)) (skel_2_ps_ok_0) subCert_78_ok

private noncomputable def skel_1_ps : List (Nat × Nat × List (Nat × ExpWitness) × Cert) :=
  [(5, 6, [(2, m8), (4, m8)], skel_2), (7, 4, [(2, m3)], subCert_79), (11, 16, [(2, m8), (4, (ct 5)), (6, m8), (8, (ct 7)), (10, m8), (12, (ct 1093)), (14, m8)], subCert_80)]

private def skel_1_primes : List Nat :=
  [5, 7, 11]

private theorem skel_1_ps_ok_0 :
    verifyBranchList (verifyCert 30) [(5, 6, [(2, m8), (4, m8)], skel_2), (7, 4, [(2, m3)], subCert_79), (11, 16, [(2, m8), (4, (ct 5)), (6, m8), (8, (ct 7)), (10, m8), (12, (ct 1093)), (14, m8)], subCert_80)] [{ p := 3, e := 4, fixed := true }] 3 13 5 = true :=
  verifyBranchList_cons rfl skel_2_ok (verifyBranchList_cons rfl subCert_79_ok (verifyBranchList_cons rfl subCert_80_ok (rfl)))

private theorem skel_1_comp_0 : checkCompOutside skel_1_primes 9 4 = true := rfl

private noncomputable def skel_1 : Cert :=
  B skel_1_ps 13 subCert_81

private theorem skel_1_ok :
    verifyCert 31 skel_1 [{ p := 3, e := 4, fixed := true }] 3 5 = true :=
  verifyCert_branchNext_ok (primes := skel_1_primes) rfl rfl (skel_1_comp_0) (skel_1_ps_ok_0) subCert_81_ok

private noncomputable def skel_9 : Cert :=
  S 3 28 [(14, m8), (16, (ct 1871)), (18, m8), (20, (ct 13)), (22, m8), (24, (ct 8951)), (26, m8)] subCert_133 subCert_134

private theorem skel_9_ok :
    verifyCert 26 skel_9 [{ p := 257, e := 16, fixed := false }, { p := 17, e := 8, fixed := false }, { p := 5, e := 6, fixed := true }, { p := 3, e := 12, fixed := false }] 257 2 = true :=
  verifyCert_splitExp_ok (x := { p := 3, e := 12, fixed := false }) rfl rfl subCert_133_ok subCert_134_ok

private noncomputable def skel_11 : Cert :=
  S 1 10 [] subCert_135 subCert_136

private theorem skel_11_ok :
    verifyCert 25 skel_11 [{ p := 257, e := 16, fixed := false }, { p := 17, e := 8, fixed := false }, { p := 5, e := 16, fixed := false }, { p := 3, e := 12, fixed := true }] 257 2 = true :=
  verifyCert_splitExp_ok (x := { p := 17, e := 8, fixed := false }) rfl rfl subCert_135_ok subCert_136_ok

private noncomputable def skel_12 : Cert :=
  S 1 10 [] subCert_137 subCert_138

private theorem skel_12_ok :
    verifyCert 25 skel_12 [{ p := 257, e := 16, fixed := false }, { p := 17, e := 8, fixed := false }, { p := 5, e := 16, fixed := false }, { p := 3, e := 28, fixed := false }] 257 2 = true :=
  verifyCert_splitExp_ok (x := { p := 17, e := 8, fixed := false }) rfl rfl subCert_137_ok subCert_138_ok

private noncomputable def skel_10 : Cert :=
  S 3 28 [(14, m8), (16, (ct 1871)), (18, m8), (20, (ct 13)), (22, m8), (24, (ct 8951)), (26, m8)] skel_11 skel_12

private theorem skel_10_ok :
    verifyCert 26 skel_10 [{ p := 257, e := 16, fixed := false }, { p := 17, e := 8, fixed := false }, { p := 5, e := 16, fixed := false }, { p := 3, e := 12, fixed := false }] 257 2 = true :=
  verifyCert_splitExp_ok (x := { p := 3, e := 12, fixed := false }) rfl rfl skel_11_ok skel_12_ok

private noncomputable def skel_8 : Cert :=
  S 2 16 [(8, (ct 31)), (10, m8), (12, m8), (14, (ct 31))] skel_9 skel_10

private theorem skel_8_ok :
    verifyCert 27 skel_8 [{ p := 257, e := 16, fixed := false }, { p := 17, e := 8, fixed := false }, { p := 5, e := 6, fixed := false }, { p := 3, e := 12, fixed := false }] 257 2 = true :=
  verifyCert_splitExp_ok (x := { p := 5, e := 6, fixed := false }) rfl rfl skel_9_ok skel_10_ok

private noncomputable def skel_7 : Cert :=
  S 1 8 [(4, m8), (6, m8)] subCert_132 skel_8

private theorem skel_7_ok :
    verifyCert 28 skel_7 [{ p := 257, e := 16, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }, { p := 3, e := 12, fixed := false }] 257 2 = true :=
  verifyCert_splitExp_ok (x := { p := 17, e := 2, fixed := false }) rfl rfl subCert_132_ok skel_8_ok

private noncomputable def skel_14 : Cert :=
  S 2 16 [(8, (ct 31)), (10, m8), (12, m8), (14, (ct 31))] subCert_140 subCert_141

private theorem skel_14_ok :
    verifyCert 27 skel_14 [{ p := 263, e := 4, fixed := false }, { p := 17, e := 8, fixed := false }, { p := 5, e := 6, fixed := false }, { p := 3, e := 12, fixed := false }] 263 2 = true :=
  verifyCert_splitExp_ok (x := { p := 5, e := 6, fixed := false }) rfl rfl subCert_140_ok subCert_141_ok

private noncomputable def skel_13 : Cert :=
  S 1 8 [(4, m8), (6, m8)] subCert_139 skel_14

private theorem skel_13_ok :
    verifyCert 28 skel_13 [{ p := 263, e := 4, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }, { p := 3, e := 12, fixed := false }] 263 2 = true :=
  verifyCert_splitExp_ok (x := { p := 17, e := 2, fixed := false }) rfl rfl subCert_139_ok skel_14_ok

private noncomputable def skel_6_ps_0 : List (Nat × Nat × List (Nat × ExpWitness) × Cert) :=
  [(19, 16, [(2, m8), (4, (ct 151)), (6, m8), (8, m3), (10, m8), (12, (ct 599)), (14, m8)], subCert_85), (23, 4, [(2, (ct 7))], subCert_86), (29, 22, [(2, m8), (4, m8), (6, (ct 7)), (8, (ct 13)), (10, m8), (12, m8), (14, (ct 13)), (16, (ct 3911)), (18, m8), (20, m8)], subCert_87), (31, 6, [(2, m3), (4, (cp 5))], subCert_88), (37, 22, [(2, m8), (4, m8), (6, (ct 71)), (8, m3), (10, m8), (12, m8), (14, m3), (16, (ct 613)), (18, m8), (20, m8)], subCert_89), (41, 2, [], subCert_90), ((42 + 1), 4, [(2, m8)], subCert_91), (47, 6, [(2, (ct 37)), (4, (ct 31))], subCert_92), (53, 22, [(2, m8), (4, m8), (6, (ct 29)), (8, (ct 7)), (10, m8), (12, m8), (14, (ct 7)), (16, (ct 647)), (18, m8), (20, m8)], subCert_93), (59, 12, [(2, m8), (4, (ct 151)), (6, m8), (8, (ct 3541)), (10, m8)], subCert_94), (61, 6, [(2, m8), (4, m8)], subCert_95), (67, 4, [(2, m8)], subCert_96), (71, 2, [], subCert_97), (73, 16, [(2, m3), (4, m8), (6, m8), (8, m3), (10, (ct 23)), (12, m8), (14, m8)], subCert_98), (79, 4, [(2, m3)], subCert_99), (83, 4, [(2, m8)], subCert_100), (89, 2, [], subCert_101), (97, 10, [(2, m3), (4, m8), (6, m8), (8, m3)], subCert_102), (101, 14, [(2, m8), (4, m8), (6, (ct 71)), (8, (ct 10303)), (10, m8), (12, m8)], subCert_103), (103, 4, [(2, m3)], subCert_104), (107, 4, [(2, m8)], subCert_105), (109, 6, [(2, m8), (4, m8)], subCert_106), (113, 10, [(2, (ct 13)), (4, m8), (6, m8), (8, (ct 13))], subCert_107), (127, 4, [(2, m3)], subCert_108), (131, 16, [(2, m8), (4, (cp 5)), (6, m8), (8, (ct 17293)), (10, m8), (12, (ct 13)), (14, m8)], subCert_109)]

private noncomputable def skel_6_ps_1 : List (Nat × Nat × List (Nat × ExpWitness) × Cert) :=
  [(137, 10, [(2, (ct 7)), (4, m8), (6, m8), (8, (ct 7))], subCert_110), (139, 4, [(2, m8)], subCert_111), (149, 6, [(2, m8), (4, m8)], subCert_112), (151, 6, [(2, m3), (4, (cp 5))], subCert_113), (157, 16, [(2, m8), (4, m8), (6, (ct 12503)), (8, m3), (10, m8), (12, m8), (14, m3)], subCert_114), (163, 12, [(2, m8), (4, (ct 31)), (6, m8), (8, m3), (10, m8)], subCert_115), (167, 2, [], subCert_116), (173, 6, [(2, m8), (4, m8)], subCert_117), (179, 4, [(2, m8)], subCert_118), (181, 16, [(2, m8), (4, m8), (6, (ct 29)), (8, m3), (10, m8), (12, m8), (14, m3)], subCert_119), (191, 10, [(2, (ct 7)), (4, (cp 5)), (6, (ct 127)), (8, (ct 7))], subCert_120), (193, 16, [(2, m3), (4, m8), (6, m8), (8, m3), (10, (ct 23)), (12, m8), (14, m8)], subCert_121), (197, 14, [(2, m8), (4, m8), (6, (ct 7)), (8, (ct 37)), (10, m8), (12, m8)], subCert_122), (199, 10, [(2, m3), (4, (ct 71)), (6, (ct 29)), (8, m3)], subCert_123), (211, 12, [(2, m8), (4, (cp 5)), (6, m8), (8, m3), (10, m8)], subCert_124), (223, 12, [(2, m3), (4, (ct 181)), (6, (ct 29)), (8, m3), (10, (ct 23))], subCert_125), (227, 4, [(2, m8)], subCert_126), (229, 6, [(2, m8), (4, m8)], subCert_127), (233, 16, [(2, (ct 7)), (4, m8), (6, m8), (8, (ct 7)), (10, (ct 23)), (12, m8), (14, m8)], subCert_128), (239, 2, [], subCert_129), (241, 16, [(2, m3), (4, m8), (6, m8), (8, m3), (10, (ct 727)), (12, m8), (14, m8)], subCert_130), (251, 12, [(2, m8), (4, (cp 5)), (6, m8), (8, (ct 1471)), (10, m8)], subCert_131), (257, 16, [(2, (ct 61)), (4, m8), (6, m8), (8, (ct 61)), (10, (ct 23)), (12, m8), (14, m8)], skel_7), (263, 4, [(2, (ct 7))], skel_13), (269, 14, [(2, m8), (4, m8), (6, (ct 631)), (8, (ct 13)), (10, m8), (12, m8)], subCert_142)]

private noncomputable def skel_6_ps_2 : List (Nat × Nat × List (Nat × ExpWitness) × Cert) :=
  [(271, 6, [(2, m3), (4, (cp 5))], subCert_143), (277, 16, [(2, m8), (4, m8), (6, (ct 29)), (8, m3), (10, m8), (12, m8), (14, m3)], subCert_144), (281, 10, [(2, (ct 109)), (4, m8), (6, m8), (8, (ct 109))], subCert_145), (283, 12, [(2, m8), (4, (ct 31)), (6, m8), (8, m3), (10, m8)], subCert_146), (293, 6, [(2, m8), (4, m8)], subCert_147), (307, 12, [(2, m8), (4, (ct 1621)), (6, m8), (8, m3), (10, m8)], subCert_148), (311, 2, [], subCert_149), (313, 16, [(2, m3), (4, m8), (6, m8), (8, m3), (10, (ct 199)), (12, m8), (14, m8)], subCert_150), (317, 6, [(2, m8), (4, m8)], subCert_151), (331, 12, [(2, m8), (4, (cp 5)), (6, m8), (8, m3), (10, m8)], subCert_152), (337, 16, [(2, m3), (4, m8), (6, m8), (8, m3), (10, (ct 463)), (12, m8), (14, m8)], subCert_153), (347, 12, [(2, m8), (4, (ct 311)), (6, m8), (8, (ct 7)), (10, m8)], subCert_154), (349, 6, [(2, m8), (4, m8)], subCert_155), (353, 2, [], subCert_156), (359, 4, [(2, (ct 7))], subCert_157), (367, 4, [(2, m3)], subCert_158), (373, 16, [(2, m8), (4, m8), (6, (ct 29)), (8, m3), (10, m8), (12, m8), (14, m3)], subCert_159), (379, 4, [(2, m8)], subCert_160), (383, 2, [], subCert_161), (389, 14, [(2, m8), (4, m8), (6, (ct 127)), (8, (ct 7)), (10, m8), (12, m8)], subCert_162), (397, 16, [(2, m8), (4, m8), (6, (ct 29)), (8, m3), (10, m8), (12, m8), (14, m3)], subCert_163), (401, 10, [(2, (ct 7)), (4, m8), (6, m8), (8, (ct 7))], subCert_164), (409, 16, [(2, m3), (4, m8), (6, m8), (8, m3), (10, (ct 23)), (12, m8), (14, m8)], subCert_165), (419, 12, [(2, m8), (4, (ct 31)), (6, m8), (8, (ct 13)), (10, m8)], subCert_166), (421, 16, [(2, m8), (4, m8), (6, (ct 7)), (8, m3), (10, m8), (12, m8), (14, m3)], subCert_167)]

private noncomputable def skel_6_ps_3 : List (Nat × Nat × List (Nat × ExpWitness) × Cert) :=
  [(431, 10, [(2, (ct 7)), (4, (cp 5)), (6, (ct 29)), (8, (ct 7))], subCert_168), (433, 10, [(2, m3), (4, m8), (6, m8), (8, m3)], subCert_169), (439, 4, [(2, m3)], subCert_170), (443, 4, [(2, m8)], subCert_171), (449, 2, [], subCert_172), (457, 16, [(2, m3), (4, m8), (6, m8), (8, m3), (10, (ct 661)), (12, m8), (14, m8)], subCert_173), (461, 6, [(2, m8), (4, m8)], subCert_174), (463, 4, [(2, m3)], subCert_175), (467, 12, [(2, m8), (4, (ct 31)), (6, m8), (8, (ct 613)), (10, m8)], subCert_176), (479, 2, [], subCert_177), (487, 12, [(2, m3), (4, (ct 181)), (6, (ct 29)), (8, m3), (10, (ct 23))], subCert_178), (491, 12, [(2, m8), (4, (cp 5)), (6, m8), (8, (ct 37)), (10, m8)], subCert_179), (499, 12, [(2, m8), (4, (ct 101)), (6, m8), (8, m3), (10, m8)], subCert_180), (503, 4, [(2, (ct 13))], subCert_181), (509, 14, [(2, m8), (4, m8), (6, (ct 29)), (8, (ct 6037)), (10, m8), (12, m8)], subCert_182), (521, 10, [(2, (ct 31)), (4, m8), (6, m8), (8, (ct 31))], subCert_183), (523, 4, [(2, m8)], subCert_184), (541, 6, [(2, m8), (4, m8)], subCert_185), (547, 12, [(2, m8), (4, (ct 431)), (6, m8), (8, m3), (10, m8)], subCert_186), (557, 6, [(2, m8), (4, m8)], subCert_187), (563, 4, [(2, m8)], subCert_188), (569, 10, [(2, (ct 7)), (4, m8), (6, m8), (8, (ct 7))], subCert_189), (571, 12, [(2, m8), (4, (cp 5)), (6, m8), (8, m3), (10, m8)], subCert_190), (577, 10, [(2, m3), (4, m8), (6, m8), (8, m3)], subCert_191), (587, 4, [(2, m8)], subCert_192)]

private noncomputable def skel_6_ps_4 : List (Nat × Nat × List (Nat × ExpWitness) × Cert) :=
  [(593, 2, [], subCert_193), (599, 6, [(2, (ct 7)), (4, (ct 2221))], subCert_194), (601, 10, [(2, m3), (4, m8), (6, m8), (8, m3)], subCert_195), (607, 6, [(2, m3), (4, (ct 61))], subCert_196), (613, 16, [(2, m8), (4, m8), (6, (ct 71)), (8, m3), (10, m8), (12, m8), (14, m3)], subCert_197), (617, 2, [], subCert_198), (619, 12, [(2, m8), (4, (ct 61)), (6, m8), (8, m3), (10, m8)], subCert_199), (631, 10, [(2, m3), (4, (cp 5)), (6, (ct 7)), (8, m3)], subCert_200), (641, 10, [(2, (ct 7)), (4, m8), (6, m8), (8, (ct 7))], subCert_201), (643, 4, [(2, m8)], subCert_202), (647, 2, [], subCert_203), (653, 6, [(2, m8), (4, m8)], subCert_204), (659, 12, [(2, m8), (4, (ct 31)), (6, m8), (8, (ct 13)), (10, m8)], subCert_205), (661, 16, [(2, m8), (4, m8), (6, (ct 29)), (8, m3), (10, m8), (12, m8), (14, m3)], subCert_206), (673, 10, [(2, m3), (4, m8), (6, m8), (8, m3)], subCert_207), (677, 6, [(2, m8), (4, m8)], subCert_208), (683, 12, [(2, m8), (4, (ct 1151)), (6, m8), (8, (ct 7)), (10, m8)], subCert_209), (691, 12, [(2, m8), (4, (cp 5)), (6, m8), (8, m3), (10, m8)], subCert_210), (701, 14, [(2, m8), (4, m8), (6, (ct 7)), (8, (ct 397)), (10, m8), (12, m8)], subCert_211), (709, 6, [(2, m8), (4, m8)], subCert_212), (719, 4, [(2, (ct 487))], subCert_213), (727, 4, [(2, m3)], subCert_214), (733, 6, [(2, m8), (4, m8)], subCert_215), (739, 12, [(2, m8), (4, (ct 1861)), (6, m8), (8, m3), (10, m8)], subCert_216), (743, 2, [], subCert_217)]

private noncomputable def skel_6_ps_5 : List (Nat × Nat × List (Nat × ExpWitness) × Cert) :=
  [(751, 6, [(2, m3), (4, (cp 5))], subCert_218), (757, 16, [(2, m8), (4, m8), (6, (ct 7)), (8, m3), (10, m8), (12, m8), (14, m3)], subCert_219)]

private noncomputable def skel_6_ps : List (Nat × Nat × List (Nat × ExpWitness) × Cert) :=
  skel_6_ps_0 ++ (skel_6_ps_1 ++ (skel_6_ps_2 ++ (skel_6_ps_3 ++ (skel_6_ps_4 ++ skel_6_ps_5))))

private def skel_6_primes_0 : List Nat :=
  [19, 23, 29, 31, 37, 41, (42 + 1), 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131]

private def skel_6_primes_1 : List Nat :=
  [137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269]

private def skel_6_primes_2 : List Nat :=
  [271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421]

private def skel_6_primes_3 : List Nat :=
  [431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587]

private def skel_6_primes_4 : List Nat :=
  [593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743]

private def skel_6_primes_5 : List Nat :=
  [751, 757]

private def skel_6_primes : List Nat :=
  skel_6_primes_0 ++ (skel_6_primes_1 ++ (skel_6_primes_2 ++ (skel_6_primes_3 ++ (skel_6_primes_4 ++ skel_6_primes_5))))

private theorem skel_6_map_0 : skel_6_ps_0.map (fun t => t.1) = skel_6_primes_0 := rfl

private theorem skel_6_map_1 : skel_6_ps_1.map (fun t => t.1) = skel_6_primes_1 := rfl

private theorem skel_6_map_2 : skel_6_ps_2.map (fun t => t.1) = skel_6_primes_2 := rfl

private theorem skel_6_map_3 : skel_6_ps_3.map (fun t => t.1) = skel_6_primes_3 := rfl

private theorem skel_6_map_4 : skel_6_ps_4.map (fun t => t.1) = skel_6_primes_4 := rfl

private theorem skel_6_map_5 : skel_6_ps_5.map (fun t => t.1) = skel_6_primes_5 := rfl

private theorem skel_6_map : skel_6_ps.map (fun t => t.1) = skel_6_primes :=
  map_fst_append skel_6_map_0 (map_fst_append skel_6_map_1 (map_fst_append skel_6_map_2 (map_fst_append skel_6_map_3 (map_fst_append skel_6_map_4 skel_6_map_5))))

private theorem skel_6_ps_ok_0 :
    verifyBranchList (verifyCert 28) skel_6_ps_0 [{ p := 17, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }, { p := 3, e := 12, fixed := false }] 17 761 3 = true :=
  verifyBranchList_cons rfl subCert_85_ok (verifyBranchList_cons rfl subCert_86_ok (verifyBranchList_cons rfl subCert_87_ok (verifyBranchList_cons rfl subCert_88_ok (verifyBranchList_cons rfl subCert_89_ok (verifyBranchList_cons rfl subCert_90_ok (verifyBranchList_cons rfl subCert_91_ok (verifyBranchList_cons rfl subCert_92_ok (verifyBranchList_cons rfl subCert_93_ok (verifyBranchList_cons rfl subCert_94_ok (verifyBranchList_cons rfl subCert_95_ok (verifyBranchList_cons rfl subCert_96_ok (verifyBranchList_cons rfl subCert_97_ok (verifyBranchList_cons rfl subCert_98_ok (verifyBranchList_cons rfl subCert_99_ok (verifyBranchList_cons rfl subCert_100_ok (verifyBranchList_cons rfl subCert_101_ok (verifyBranchList_cons rfl subCert_102_ok (verifyBranchList_cons rfl subCert_103_ok (verifyBranchList_cons rfl subCert_104_ok (verifyBranchList_cons rfl subCert_105_ok (verifyBranchList_cons rfl subCert_106_ok (verifyBranchList_cons rfl subCert_107_ok (verifyBranchList_cons rfl subCert_108_ok (verifyBranchList_cons rfl subCert_109_ok (rfl)))))))))))))))))))))))))

private theorem skel_6_ps_ok_1 :
    verifyBranchList (verifyCert 28) skel_6_ps_1 [{ p := 17, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }, { p := 3, e := 12, fixed := false }] 17 761 3 = true :=
  verifyBranchList_cons rfl subCert_110_ok (verifyBranchList_cons rfl subCert_111_ok (verifyBranchList_cons rfl subCert_112_ok (verifyBranchList_cons rfl subCert_113_ok (verifyBranchList_cons rfl subCert_114_ok (verifyBranchList_cons rfl subCert_115_ok (verifyBranchList_cons rfl subCert_116_ok (verifyBranchList_cons rfl subCert_117_ok (verifyBranchList_cons rfl subCert_118_ok (verifyBranchList_cons rfl subCert_119_ok (verifyBranchList_cons rfl subCert_120_ok (verifyBranchList_cons rfl subCert_121_ok (verifyBranchList_cons rfl subCert_122_ok (verifyBranchList_cons rfl subCert_123_ok (verifyBranchList_cons rfl subCert_124_ok (verifyBranchList_cons rfl subCert_125_ok (verifyBranchList_cons rfl subCert_126_ok (verifyBranchList_cons rfl subCert_127_ok (verifyBranchList_cons rfl subCert_128_ok (verifyBranchList_cons rfl subCert_129_ok (verifyBranchList_cons rfl subCert_130_ok (verifyBranchList_cons rfl subCert_131_ok (verifyBranchList_cons rfl skel_7_ok (verifyBranchList_cons rfl skel_13_ok (verifyBranchList_cons rfl subCert_142_ok (rfl)))))))))))))))))))))))))

private theorem skel_6_ps_ok_2 :
    verifyBranchList (verifyCert 28) skel_6_ps_2 [{ p := 17, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }, { p := 3, e := 12, fixed := false }] 17 761 3 = true :=
  verifyBranchList_cons rfl subCert_143_ok (verifyBranchList_cons rfl subCert_144_ok (verifyBranchList_cons rfl subCert_145_ok (verifyBranchList_cons rfl subCert_146_ok (verifyBranchList_cons rfl subCert_147_ok (verifyBranchList_cons rfl subCert_148_ok (verifyBranchList_cons rfl subCert_149_ok (verifyBranchList_cons rfl subCert_150_ok (verifyBranchList_cons rfl subCert_151_ok (verifyBranchList_cons rfl subCert_152_ok (verifyBranchList_cons rfl subCert_153_ok (verifyBranchList_cons rfl subCert_154_ok (verifyBranchList_cons rfl subCert_155_ok (verifyBranchList_cons rfl subCert_156_ok (verifyBranchList_cons rfl subCert_157_ok (verifyBranchList_cons rfl subCert_158_ok (verifyBranchList_cons rfl subCert_159_ok (verifyBranchList_cons rfl subCert_160_ok (verifyBranchList_cons rfl subCert_161_ok (verifyBranchList_cons rfl subCert_162_ok (verifyBranchList_cons rfl subCert_163_ok (verifyBranchList_cons rfl subCert_164_ok (verifyBranchList_cons rfl subCert_165_ok (verifyBranchList_cons rfl subCert_166_ok (verifyBranchList_cons rfl subCert_167_ok (rfl)))))))))))))))))))))))))

private theorem skel_6_ps_ok_3 :
    verifyBranchList (verifyCert 28) skel_6_ps_3 [{ p := 17, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }, { p := 3, e := 12, fixed := false }] 17 761 3 = true :=
  verifyBranchList_cons rfl subCert_168_ok (verifyBranchList_cons rfl subCert_169_ok (verifyBranchList_cons rfl subCert_170_ok (verifyBranchList_cons rfl subCert_171_ok (verifyBranchList_cons rfl subCert_172_ok (verifyBranchList_cons rfl subCert_173_ok (verifyBranchList_cons rfl subCert_174_ok (verifyBranchList_cons rfl subCert_175_ok (verifyBranchList_cons rfl subCert_176_ok (verifyBranchList_cons rfl subCert_177_ok (verifyBranchList_cons rfl subCert_178_ok (verifyBranchList_cons rfl subCert_179_ok (verifyBranchList_cons rfl subCert_180_ok (verifyBranchList_cons rfl subCert_181_ok (verifyBranchList_cons rfl subCert_182_ok (verifyBranchList_cons rfl subCert_183_ok (verifyBranchList_cons rfl subCert_184_ok (verifyBranchList_cons rfl subCert_185_ok (verifyBranchList_cons rfl subCert_186_ok (verifyBranchList_cons rfl subCert_187_ok (verifyBranchList_cons rfl subCert_188_ok (verifyBranchList_cons rfl subCert_189_ok (verifyBranchList_cons rfl subCert_190_ok (verifyBranchList_cons rfl subCert_191_ok (verifyBranchList_cons rfl subCert_192_ok (rfl)))))))))))))))))))))))))

private theorem skel_6_ps_ok_4 :
    verifyBranchList (verifyCert 28) skel_6_ps_4 [{ p := 17, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }, { p := 3, e := 12, fixed := false }] 17 761 3 = true :=
  verifyBranchList_cons rfl subCert_193_ok (verifyBranchList_cons rfl subCert_194_ok (verifyBranchList_cons rfl subCert_195_ok (verifyBranchList_cons rfl subCert_196_ok (verifyBranchList_cons rfl subCert_197_ok (verifyBranchList_cons rfl subCert_198_ok (verifyBranchList_cons rfl subCert_199_ok (verifyBranchList_cons rfl subCert_200_ok (verifyBranchList_cons rfl subCert_201_ok (verifyBranchList_cons rfl subCert_202_ok (verifyBranchList_cons rfl subCert_203_ok (verifyBranchList_cons rfl subCert_204_ok (verifyBranchList_cons rfl subCert_205_ok (verifyBranchList_cons rfl subCert_206_ok (verifyBranchList_cons rfl subCert_207_ok (verifyBranchList_cons rfl subCert_208_ok (verifyBranchList_cons rfl subCert_209_ok (verifyBranchList_cons rfl subCert_210_ok (verifyBranchList_cons rfl subCert_211_ok (verifyBranchList_cons rfl subCert_212_ok (verifyBranchList_cons rfl subCert_213_ok (verifyBranchList_cons rfl subCert_214_ok (verifyBranchList_cons rfl subCert_215_ok (verifyBranchList_cons rfl subCert_216_ok (verifyBranchList_cons rfl subCert_217_ok (rfl)))))))))))))))))))))))))

private theorem skel_6_ps_ok_5 :
    verifyBranchList (verifyCert 28) skel_6_ps_5 [{ p := 17, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }, { p := 3, e := 12, fixed := false }] 17 761 3 = true :=
  verifyBranchList_cons rfl subCert_218_ok (verifyBranchList_cons rfl subCert_219_ok (rfl))

private theorem skel_6_comp_0 : checkCompOutside skel_6_primes 30 18 = true := rfl
private theorem skel_6_comp_1 : checkCompOutside skel_6_primes 30 48 = true := rfl
private theorem skel_6_comp_2 : checkCompOutside skel_6_primes 30 78 = true := rfl
private theorem skel_6_comp_3 : checkCompOutside skel_6_primes 30 108 = true := rfl
private theorem skel_6_comp_4 : checkCompOutside skel_6_primes 30 138 = true := rfl
private theorem skel_6_comp_5 : checkCompOutside skel_6_primes 30 168 = true := rfl
private theorem skel_6_comp_6 : checkCompOutside skel_6_primes 30 198 = true := rfl
private theorem skel_6_comp_7 : checkCompOutside skel_6_primes 30 228 = true := rfl
private theorem skel_6_comp_8 : checkCompOutside skel_6_primes 30 258 = true := rfl
private theorem skel_6_comp_9 : checkCompOutside skel_6_primes 30 288 = true := rfl
private theorem skel_6_comp_10 : checkCompOutside skel_6_primes 30 318 = true := rfl
private theorem skel_6_comp_11 : checkCompOutside skel_6_primes 30 348 = true := rfl
private theorem skel_6_comp_12 : checkCompOutside skel_6_primes 30 378 = true := rfl
private theorem skel_6_comp_13 : checkCompOutside skel_6_primes 30 408 = true := rfl
private theorem skel_6_comp_14 : checkCompOutside skel_6_primes 30 438 = true := rfl
private theorem skel_6_comp_15 : checkCompOutside skel_6_primes 30 468 = true := rfl
private theorem skel_6_comp_16 : checkCompOutside skel_6_primes 30 498 = true := rfl
private theorem skel_6_comp_17 : checkCompOutside skel_6_primes 30 528 = true := rfl
private theorem skel_6_comp_18 : checkCompOutside skel_6_primes 30 558 = true := rfl
private theorem skel_6_comp_19 : checkCompOutside skel_6_primes 30 588 = true := rfl
private theorem skel_6_comp_20 : checkCompOutside skel_6_primes 30 618 = true := rfl
private theorem skel_6_comp_21 : checkCompOutside skel_6_primes 30 648 = true := rfl
private theorem skel_6_comp_22 : checkCompOutside skel_6_primes 30 678 = true := rfl
private theorem skel_6_comp_23 : checkCompOutside skel_6_primes 30 708 = true := rfl
private theorem skel_6_comp_24 : checkCompOutside skel_6_primes 23 738 = true := rfl

private noncomputable def skel_6 : Cert :=
  B skel_6_ps 761 subCert_220

private theorem skel_6_ok :
    verifyCert 29 skel_6 [{ p := 17, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }, { p := 3, e := 12, fixed := false }] 17 3 = true :=
  verifyCert_branchNext_ok (primes := skel_6_primes) skel_6_map rfl (checkCompOutside_add skel_6_primes 30 713 18 skel_6_comp_0 (checkCompOutside_add skel_6_primes 30 683 48 skel_6_comp_1 (checkCompOutside_add skel_6_primes 30 653 78 skel_6_comp_2 (checkCompOutside_add skel_6_primes 30 623 108 skel_6_comp_3 (checkCompOutside_add skel_6_primes 30 593 138 skel_6_comp_4 (checkCompOutside_add skel_6_primes 30 563 168 skel_6_comp_5 (checkCompOutside_add skel_6_primes 30 533 198 skel_6_comp_6 (checkCompOutside_add skel_6_primes 30 503 228 skel_6_comp_7 (checkCompOutside_add skel_6_primes 30 473 258 skel_6_comp_8 (checkCompOutside_add skel_6_primes 30 443 288 skel_6_comp_9 (checkCompOutside_add skel_6_primes 30 413 318 skel_6_comp_10 (checkCompOutside_add skel_6_primes 30 383 348 skel_6_comp_11 (checkCompOutside_add skel_6_primes 30 353 378 skel_6_comp_12 (checkCompOutside_add skel_6_primes 30 323 408 skel_6_comp_13 (checkCompOutside_add skel_6_primes 30 293 438 skel_6_comp_14 (checkCompOutside_add skel_6_primes 30 263 468 skel_6_comp_15 (checkCompOutside_add skel_6_primes 30 233 498 skel_6_comp_16 (checkCompOutside_add skel_6_primes 30 203 528 skel_6_comp_17 (checkCompOutside_add skel_6_primes 30 173 558 skel_6_comp_18 (checkCompOutside_add skel_6_primes 30 143 588 skel_6_comp_19 (checkCompOutside_add skel_6_primes 30 113 618 skel_6_comp_20 (checkCompOutside_add skel_6_primes 30 83 648 skel_6_comp_21 (checkCompOutside_add skel_6_primes 30 53 678 skel_6_comp_22 (checkCompOutside_add skel_6_primes 30 23 708 skel_6_comp_23 (skel_6_comp_24))))))))))))))))))))))))) (verifyBranchList_append skel_6_ps_ok_0 (verifyBranchList_append skel_6_ps_ok_1 (verifyBranchList_append skel_6_ps_ok_2 (verifyBranchList_append skel_6_ps_ok_3 (verifyBranchList_append skel_6_ps_ok_4 (skel_6_ps_ok_5)))))) subCert_220_ok

private noncomputable def skel_16 : Cert :=
  S 2 16 [(8, (cp 19)), (10, m8), (12, m8), (14, (ct 31))] subCert_237 subCert_238

private theorem skel_16_ok :
    verifyCert 28 skel_16 [{ p := 97, e := 10, fixed := false }, { p := 19, e := 16, fixed := false }, { p := 5, e := 6, fixed := false }, { p := 3, e := 12, fixed := false }] 97 2 = true :=
  verifyCert_splitExp_ok (x := { p := 5, e := 6, fixed := false }) rfl rfl subCert_237_ok subCert_238_ok

private noncomputable def skel_15_ps : List (Nat × Nat × List (Nat × ExpWitness) × Cert) :=
  [(23, 4, [(2, (ct 7))], subCert_221), (29, 22, [(2, m8), (4, m8), (6, (ct 7)), (8, (ct 13)), (10, m8), (12, m8), (14, (ct 13)), (16, (ct 3911)), (18, m8), (20, m8)], subCert_222), (31, 6, [(2, m3), (4, (cp 5))], subCert_223), (37, 22, [(2, m8), (4, m8), (6, (ct 71)), (8, m3), (10, m8), (12, m8), (14, m3), (16, (ct 613)), (18, m8), (20, m8)], subCert_224), (41, 2, [], subCert_225), ((42 + 1), 4, [(2, m8)], subCert_226), (47, 6, [(2, (ct 37)), (4, (ct 31))], subCert_227), (53, 22, [(2, m8), (4, m8), (6, (ct 29)), (8, (ct 7)), (10, m8), (12, m8), (14, (ct 7)), (16, (ct 647)), (18, m8), (20, m8)], subCert_228), (59, 12, [(2, m8), (4, (ct 151)), (6, m8), (8, (ct 3541)), (10, m8)], subCert_229), (61, 6, [(2, m8), (4, m8)], subCert_230), (67, 4, [(2, m8)], subCert_231), (71, 2, [], subCert_232), (73, 16, [(2, m3), (4, m8), (6, m8), (8, m3), (10, (ct 23)), (12, m8), (14, m8)], subCert_233), (79, 4, [(2, m3)], subCert_234), (83, 4, [(2, m8)], subCert_235), (89, 2, [], subCert_236), (97, 10, [(2, m3), (4, m8), (6, m8), (8, m3)], skel_16), (101, 14, [(2, m8), (4, m8), (6, (ct 71)), (8, (cp 19)), (10, m8), (12, m8)], subCert_239), (103, 4, [(2, m3)], subCert_240), (107, 4, [(2, m8)], subCert_241), (109, 6, [(2, m8), (4, m8)], subCert_242), (113, 10, [(2, (ct 13)), (4, m8), (6, m8), (8, (ct 13))], subCert_243), (127, 4, [(2, m3)], subCert_244), (131, 16, [(2, m8), (4, (cp 5)), (6, m8), (8, (cp 19)), (10, m8), (12, (ct 13)), (14, m8)], subCert_245), (137, 10, [(2, (ct 7)), (4, m8), (6, m8), (8, (cp 19))], subCert_246), (139, 4, [(2, m8)], subCert_247), (149, 6, [(2, m8), (4, m8)], subCert_248), (151, 6, [(2, m3), (4, (cp 5))], subCert_249), (157, 16, [(2, m8), (4, m8), (6, (ct 12503)), (8, m3), (10, m8), (12, m8), (14, m3)], subCert_250), (163, 12, [(2, m8), (4, (ct 31)), (6, m8), (8, m3), (10, m8)], subCert_251), (167, 2, [], subCert_252), (173, 6, [(2, m8), (4, m8)], subCert_253), (179, 4, [(2, m8)], subCert_254), (181, 16, [(2, m8), (4, m8), (6, (ct 29)), (8, m3), (10, m8), (12, m8), (14, m3)], subCert_255), (191, 10, [(2, (ct 7)), (4, (cp 5)), (6, (ct 127)), (8, (ct 7))], subCert_256), (193, 16, [(2, m3), (4, m8), (6, m8), (8, m3), (10, (ct 23)), (12, m8), (14, m8)], subCert_257), (197, 14, [(2, m8), (4, m8), (6, (ct 7)), (8, (cp 19)), (10, m8), (12, m8)], subCert_258), (199, 10, [(2, m3), (4, (ct 71)), (6, (ct 29)), (8, m3)], subCert_259), (211, 12, [(2, m8), (4, (cp 5)), (6, m8), (8, m3), (10, m8)], subCert_260), (223, 12, [(2, m3), (4, (ct 181)), (6, (ct 29)), (8, m3), (10, (ct 23))], subCert_261), (227, 4, [(2, m8)], subCert_262), (229, 6, [(2, m8), (4, m8)], subCert_263), (233, 16, [(2, (ct 7)), (4, m8), (6, m8), (8, (cp 19)), (10, (ct 23)), (12, m8), (14, m8)], subCert_264), (239, 4, [(2, (cp 19))], subCert_265), (241, 16, [(2, m3), (4, m8), (6, m8), (8, m3), (10, (ct 727)), (12, m8), (14, m8)], subCert_266), (251, 12, [(2, m8), (4, (cp 5)), (6, m8), (8, (cp 19)), (10, m8)], subCert_267), (257, 16, [(2, (ct 61)), (4, m8), (6, m8), (8, (ct 61)), (10, (ct 23)), (12, m8), (14, m8)], subCert_268), (263, 4, [(2, (ct 7))], subCert_269), (269, 14, [(2, m8), (4, m8), (6, (ct 631)), (8, (ct 13)), (10, m8), (12, m8)], subCert_270), (271, 6, [(2, m3), (4, (cp 5))], subCert_271), (277, 16, [(2, m8), (4, m8), (6, (ct 29)), (8, m3), (10, m8), (12, m8), (14, m3)], subCert_272), (281, 10, [(2, (ct 109)), (4, m8), (6, m8), (8, (ct 109))], subCert_273)]

private def skel_15_primes : List Nat :=
  [23, 29, 31, 37, 41, (42 + 1), 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281]

private theorem skel_15_ps_ok_0 :
    verifyBranchList (verifyCert 28) [(23, 4, [(2, (ct 7))], subCert_221), (29, 22, [(2, m8), (4, m8), (6, (ct 7)), (8, (ct 13)), (10, m8), (12, m8), (14, (ct 13)), (16, (ct 3911)), (18, m8), (20, m8)], subCert_222), (31, 6, [(2, m3), (4, (cp 5))], subCert_223), (37, 22, [(2, m8), (4, m8), (6, (ct 71)), (8, m3), (10, m8), (12, m8), (14, m3), (16, (ct 613)), (18, m8), (20, m8)], subCert_224), (41, 2, [], subCert_225), ((42 + 1), 4, [(2, m8)], subCert_226), (47, 6, [(2, (ct 37)), (4, (ct 31))], subCert_227), (53, 22, [(2, m8), (4, m8), (6, (ct 29)), (8, (ct 7)), (10, m8), (12, m8), (14, (ct 7)), (16, (ct 647)), (18, m8), (20, m8)], subCert_228), (59, 12, [(2, m8), (4, (ct 151)), (6, m8), (8, (ct 3541)), (10, m8)], subCert_229), (61, 6, [(2, m8), (4, m8)], subCert_230), (67, 4, [(2, m8)], subCert_231), (71, 2, [], subCert_232), (73, 16, [(2, m3), (4, m8), (6, m8), (8, m3), (10, (ct 23)), (12, m8), (14, m8)], subCert_233), (79, 4, [(2, m3)], subCert_234), (83, 4, [(2, m8)], subCert_235), (89, 2, [], subCert_236), (97, 10, [(2, m3), (4, m8), (6, m8), (8, m3)], skel_16), (101, 14, [(2, m8), (4, m8), (6, (ct 71)), (8, (cp 19)), (10, m8), (12, m8)], subCert_239), (103, 4, [(2, m3)], subCert_240), (107, 4, [(2, m8)], subCert_241), (109, 6, [(2, m8), (4, m8)], subCert_242), (113, 10, [(2, (ct 13)), (4, m8), (6, m8), (8, (ct 13))], subCert_243), (127, 4, [(2, m3)], subCert_244), (131, 16, [(2, m8), (4, (cp 5)), (6, m8), (8, (cp 19)), (10, m8), (12, (ct 13)), (14, m8)], subCert_245), (137, 10, [(2, (ct 7)), (4, m8), (6, m8), (8, (cp 19))], subCert_246)] [{ p := 19, e := 16, fixed := false }, { p := 5, e := 6, fixed := false }, { p := 3, e := 12, fixed := false }] 19 283 3 = true :=
  verifyBranchList_cons rfl subCert_221_ok (verifyBranchList_cons rfl subCert_222_ok (verifyBranchList_cons rfl subCert_223_ok (verifyBranchList_cons rfl subCert_224_ok (verifyBranchList_cons rfl subCert_225_ok (verifyBranchList_cons rfl subCert_226_ok (verifyBranchList_cons rfl subCert_227_ok (verifyBranchList_cons rfl subCert_228_ok (verifyBranchList_cons rfl subCert_229_ok (verifyBranchList_cons rfl subCert_230_ok (verifyBranchList_cons rfl subCert_231_ok (verifyBranchList_cons rfl subCert_232_ok (verifyBranchList_cons rfl subCert_233_ok (verifyBranchList_cons rfl subCert_234_ok (verifyBranchList_cons rfl subCert_235_ok (verifyBranchList_cons rfl subCert_236_ok (verifyBranchList_cons rfl skel_16_ok (verifyBranchList_cons rfl subCert_239_ok (verifyBranchList_cons rfl subCert_240_ok (verifyBranchList_cons rfl subCert_241_ok (verifyBranchList_cons rfl subCert_242_ok (verifyBranchList_cons rfl subCert_243_ok (verifyBranchList_cons rfl subCert_244_ok (verifyBranchList_cons rfl subCert_245_ok (verifyBranchList_cons rfl subCert_246_ok (rfl)))))))))))))))))))))))))

private theorem skel_15_ps_ok_1 :
    verifyBranchList (verifyCert 28) [(139, 4, [(2, m8)], subCert_247), (149, 6, [(2, m8), (4, m8)], subCert_248), (151, 6, [(2, m3), (4, (cp 5))], subCert_249), (157, 16, [(2, m8), (4, m8), (6, (ct 12503)), (8, m3), (10, m8), (12, m8), (14, m3)], subCert_250), (163, 12, [(2, m8), (4, (ct 31)), (6, m8), (8, m3), (10, m8)], subCert_251), (167, 2, [], subCert_252), (173, 6, [(2, m8), (4, m8)], subCert_253), (179, 4, [(2, m8)], subCert_254), (181, 16, [(2, m8), (4, m8), (6, (ct 29)), (8, m3), (10, m8), (12, m8), (14, m3)], subCert_255), (191, 10, [(2, (ct 7)), (4, (cp 5)), (6, (ct 127)), (8, (ct 7))], subCert_256), (193, 16, [(2, m3), (4, m8), (6, m8), (8, m3), (10, (ct 23)), (12, m8), (14, m8)], subCert_257), (197, 14, [(2, m8), (4, m8), (6, (ct 7)), (8, (cp 19)), (10, m8), (12, m8)], subCert_258), (199, 10, [(2, m3), (4, (ct 71)), (6, (ct 29)), (8, m3)], subCert_259), (211, 12, [(2, m8), (4, (cp 5)), (6, m8), (8, m3), (10, m8)], subCert_260), (223, 12, [(2, m3), (4, (ct 181)), (6, (ct 29)), (8, m3), (10, (ct 23))], subCert_261), (227, 4, [(2, m8)], subCert_262), (229, 6, [(2, m8), (4, m8)], subCert_263), (233, 16, [(2, (ct 7)), (4, m8), (6, m8), (8, (cp 19)), (10, (ct 23)), (12, m8), (14, m8)], subCert_264), (239, 4, [(2, (cp 19))], subCert_265), (241, 16, [(2, m3), (4, m8), (6, m8), (8, m3), (10, (ct 727)), (12, m8), (14, m8)], subCert_266), (251, 12, [(2, m8), (4, (cp 5)), (6, m8), (8, (cp 19)), (10, m8)], subCert_267), (257, 16, [(2, (ct 61)), (4, m8), (6, m8), (8, (ct 61)), (10, (ct 23)), (12, m8), (14, m8)], subCert_268), (263, 4, [(2, (ct 7))], subCert_269), (269, 14, [(2, m8), (4, m8), (6, (ct 631)), (8, (ct 13)), (10, m8), (12, m8)], subCert_270), (271, 6, [(2, m3), (4, (cp 5))], subCert_271)] [{ p := 19, e := 16, fixed := false }, { p := 5, e := 6, fixed := false }, { p := 3, e := 12, fixed := false }] 19 283 3 = true :=
  verifyBranchList_cons rfl subCert_247_ok (verifyBranchList_cons rfl subCert_248_ok (verifyBranchList_cons rfl subCert_249_ok (verifyBranchList_cons rfl subCert_250_ok (verifyBranchList_cons rfl subCert_251_ok (verifyBranchList_cons rfl subCert_252_ok (verifyBranchList_cons rfl subCert_253_ok (verifyBranchList_cons rfl subCert_254_ok (verifyBranchList_cons rfl subCert_255_ok (verifyBranchList_cons rfl subCert_256_ok (verifyBranchList_cons rfl subCert_257_ok (verifyBranchList_cons rfl subCert_258_ok (verifyBranchList_cons rfl subCert_259_ok (verifyBranchList_cons rfl subCert_260_ok (verifyBranchList_cons rfl subCert_261_ok (verifyBranchList_cons rfl subCert_262_ok (verifyBranchList_cons rfl subCert_263_ok (verifyBranchList_cons rfl subCert_264_ok (verifyBranchList_cons rfl subCert_265_ok (verifyBranchList_cons rfl subCert_266_ok (verifyBranchList_cons rfl subCert_267_ok (verifyBranchList_cons rfl subCert_268_ok (verifyBranchList_cons rfl subCert_269_ok (verifyBranchList_cons rfl subCert_270_ok (verifyBranchList_cons rfl subCert_271_ok (rfl)))))))))))))))))))))))))

private theorem skel_15_ps_ok_2 :
    verifyBranchList (verifyCert 28) [(277, 16, [(2, m8), (4, m8), (6, (ct 29)), (8, m3), (10, m8), (12, m8), (14, m3)], subCert_272), (281, 10, [(2, (ct 109)), (4, m8), (6, m8), (8, (ct 109))], subCert_273)] [{ p := 19, e := 16, fixed := false }, { p := 5, e := 6, fixed := false }, { p := 3, e := 12, fixed := false }] 19 283 3 = true :=
  verifyBranchList_cons rfl subCert_272_ok (verifyBranchList_cons rfl subCert_273_ok (rfl))

private theorem skel_15_comp_0 : checkCompOutside skel_15_primes 30 20 = true := rfl
private theorem skel_15_comp_1 : checkCompOutside skel_15_primes 30 50 = true := rfl
private theorem skel_15_comp_2 : checkCompOutside skel_15_primes 30 80 = true := rfl
private theorem skel_15_comp_3 : checkCompOutside skel_15_primes 30 110 = true := rfl
private theorem skel_15_comp_4 : checkCompOutside skel_15_primes 30 140 = true := rfl
private theorem skel_15_comp_5 : checkCompOutside skel_15_primes 30 170 = true := rfl
private theorem skel_15_comp_6 : checkCompOutside skel_15_primes 30 200 = true := rfl
private theorem skel_15_comp_7 : checkCompOutside skel_15_primes 30 230 = true := rfl
private theorem skel_15_comp_8 : checkCompOutside skel_15_primes 23 260 = true := rfl

private noncomputable def skel_15 : Cert :=
  B skel_15_ps 283 subCert_274

private theorem skel_15_ok :
    verifyCert 29 skel_15 [{ p := 19, e := 16, fixed := false }, { p := 5, e := 6, fixed := false }, { p := 3, e := 12, fixed := false }] 19 3 = true :=
  verifyCert_branchNext_ok (primes := skel_15_primes) rfl rfl (checkCompOutside_add skel_15_primes 30 233 20 skel_15_comp_0 (checkCompOutside_add skel_15_primes 30 203 50 skel_15_comp_1 (checkCompOutside_add skel_15_primes 30 173 80 skel_15_comp_2 (checkCompOutside_add skel_15_primes 30 143 110 skel_15_comp_3 (checkCompOutside_add skel_15_primes 30 113 140 skel_15_comp_4 (checkCompOutside_add skel_15_primes 30 83 170 skel_15_comp_5 (checkCompOutside_add skel_15_primes 30 53 200 skel_15_comp_6 (checkCompOutside_add skel_15_primes 30 23 230 skel_15_comp_7 (skel_15_comp_8))))))))) (verifyBranchList_append skel_15_ps_ok_0 (verifyBranchList_append skel_15_ps_ok_1 (skel_15_ps_ok_2))) subCert_274_ok

private noncomputable def skel_5_ps : List (Nat × Nat × List (Nat × ExpWitness) × Cert) :=
  [(7, 4, [(2, m3)], subCert_82), (11, 16, [(2, m8), (4, (cp 5)), (6, m8), (8, (ct 7)), (10, m8), (12, (ct 1093)), (14, m8)], subCert_83), (13, 6, [(2, m8), (4, m8)], subCert_84), (17, 2, [], skel_6), (19, 16, [(2, m8), (4, (ct 151)), (6, m8), (8, m3), (10, m8), (12, (ct 599)), (14, m8)], skel_15), (23, 4, [(2, (ct 7))], subCert_275), (29, 22, [(2, m8), (4, m8), (6, (ct 7)), (8, (ct 13)), (10, m8), (12, m8), (14, (ct 13)), (16, (ct 3911)), (18, m8), (20, m8)], subCert_276), (31, 6, [(2, m3), (4, (cp 5))], subCert_277), (37, 22, [(2, m8), (4, m8), (6, (ct 71)), (8, m3), (10, m8), (12, m8), (14, m3), (16, (ct 613)), (18, m8), (20, m8)], subCert_278), (41, 2, [], subCert_279), ((42 + 1), 4, [(2, m8)], subCert_280), (47, 6, [(2, (ct 37)), (4, (ct 31))], subCert_281), (53, 22, [(2, m8), (4, m8), (6, (ct 29)), (8, (ct 7)), (10, m8), (12, m8), (14, (ct 7)), (16, (ct 647)), (18, m8), (20, m8)], subCert_282)]

private def skel_5_primes : List Nat :=
  [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, (42 + 1), 47, 53]

private theorem skel_5_ps_ok_0 :
    verifyBranchList (verifyCert 29) [(7, 4, [(2, m3)], subCert_82), (11, 16, [(2, m8), (4, (cp 5)), (6, m8), (8, (ct 7)), (10, m8), (12, (ct 1093)), (14, m8)], subCert_83), (13, 6, [(2, m8), (4, m8)], subCert_84), (17, 2, [], skel_6), (19, 16, [(2, m8), (4, (ct 151)), (6, m8), (8, m3), (10, m8), (12, (ct 599)), (14, m8)], skel_15), (23, 4, [(2, (ct 7))], subCert_275), (29, 22, [(2, m8), (4, m8), (6, (ct 7)), (8, (ct 13)), (10, m8), (12, m8), (14, (ct 13)), (16, (ct 3911)), (18, m8), (20, m8)], subCert_276), (31, 6, [(2, m3), (4, (cp 5))], subCert_277), (37, 22, [(2, m8), (4, m8), (6, (ct 71)), (8, m3), (10, m8), (12, m8), (14, m3), (16, (ct 613)), (18, m8), (20, m8)], subCert_278), (41, 2, [], subCert_279), ((42 + 1), 4, [(2, m8)], subCert_280), (47, 6, [(2, (ct 37)), (4, (ct 31))], subCert_281), (53, 22, [(2, m8), (4, m8), (6, (ct 29)), (8, (ct 7)), (10, m8), (12, m8), (14, (ct 7)), (16, (ct 647)), (18, m8), (20, m8)], subCert_282)] [{ p := 5, e := 6, fixed := false }, { p := 3, e := 12, fixed := false }] 5 59 4 = true :=
  verifyBranchList_cons rfl subCert_82_ok (verifyBranchList_cons rfl subCert_83_ok (verifyBranchList_cons rfl subCert_84_ok (verifyBranchList_cons rfl skel_6_ok (verifyBranchList_cons rfl skel_15_ok (verifyBranchList_cons rfl subCert_275_ok (verifyBranchList_cons rfl subCert_276_ok (verifyBranchList_cons rfl subCert_277_ok (verifyBranchList_cons rfl subCert_278_ok (verifyBranchList_cons rfl subCert_279_ok (verifyBranchList_cons rfl subCert_280_ok (verifyBranchList_cons rfl subCert_281_ok (verifyBranchList_cons rfl subCert_282_ok (rfl)))))))))))))

private theorem skel_5_comp_0 : checkCompOutside skel_5_primes 30 6 = true := rfl
private theorem skel_5_comp_1 : checkCompOutside skel_5_primes 23 36 = true := rfl

private noncomputable def skel_5 : Cert :=
  B skel_5_ps 59 subCert_283

private theorem skel_5_ok :
    verifyCert 30 skel_5 [{ p := 5, e := 6, fixed := false }, { p := 3, e := 12, fixed := false }] 5 4 = true :=
  verifyCert_branchNext_ok (primes := skel_5_primes) rfl rfl (checkCompOutside_add skel_5_primes 30 23 6 skel_5_comp_0 (skel_5_comp_1)) (skel_5_ps_ok_0) subCert_283_ok

private noncomputable def skel_4_ps : List (Nat × Nat × List (Nat × ExpWitness) × Cert) :=
  [(5, 6, [(2, m8), (4, m8)], skel_5), (7, 4, [(2, m3)], subCert_284), (11, 16, [(2, m8), (4, (ct 5)), (6, m8), (8, (ct 7)), (10, m8), (12, (ct 1093)), (14, m8)], subCert_285)]

private def skel_4_primes : List Nat :=
  [5, 7, 11]

private theorem skel_4_ps_ok_0 :
    verifyBranchList (verifyCert 30) [(5, 6, [(2, m8), (4, m8)], skel_5), (7, 4, [(2, m3)], subCert_284), (11, 16, [(2, m8), (4, (ct 5)), (6, m8), (8, (ct 7)), (10, m8), (12, (ct 1093)), (14, m8)], subCert_285)] [{ p := 3, e := 12, fixed := false }] 3 13 5 = true :=
  verifyBranchList_cons rfl skel_5_ok (verifyBranchList_cons rfl subCert_284_ok (verifyBranchList_cons rfl subCert_285_ok (rfl)))

private theorem skel_4_comp_0 : checkCompOutside skel_4_primes 9 4 = true := rfl

private noncomputable def skel_4 : Cert :=
  B skel_4_ps 13 subCert_286

private theorem skel_4_ok :
    verifyCert 31 skel_4 [{ p := 3, e := 12, fixed := false }] 3 5 = true :=
  verifyCert_branchNext_ok (primes := skel_4_primes) rfl rfl (skel_4_comp_0) (skel_4_ps_ok_0) subCert_286_ok

private noncomputable def skel_0 : Cert :=
  S 0 12 [(6, m8), (8, (ct 13)), (10, m8)] skel_1 skel_4

private theorem skel_0_ok :
    verifyCert 32 skel_0 [{ p := 3, e := 4, fixed := false }] 3 5 = true :=
  verifyCert_splitExp_ok (x := { p := 3, e := 4, fixed := false }) rfl rfl skel_1_ok skel_4_ok

/-- Unconditional 7-factor lower bound for all 3-divisible quasiperfect numbers.
    Proved purely by kernel reduction of the Hagis-Cohen certificate tree
    with zero axioms, zero `sorry`, and zero `native_decide`. -/
theorem qpn_div_3_omega_bound {N : ℕ} (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N) :
    7 ≤ N.primeFactors.card := by
  by_contra h_lt
  have h_le6 : N.primeFactors.card ≤ 6 := by omega
  exact qpn_div_3_omega_bound_of_cert h_qpn h3 h_le6 32 skel_0 skel_0_ok

end UALBF.QPN.HagisCohen
