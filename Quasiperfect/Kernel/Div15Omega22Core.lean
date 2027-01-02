import NumberTheory.ReflectivePrimitives
import Quasiperfect.Kernel.Div15Omega20Core
import Quasiperfect.Kernel.Div15ConfigBCore
import Quasiperfect.Kernel.Div15ConfigDECore
import Quasiperfect.Kernel.Div15MixedCore
import Quasiperfect.Kernel.RefutationTree.Core
/-!
# Pure-Init Reflective Checker for `15 ∣ N` 8-Prime Profile `(4, 6, 2^6)` (`Ω(N) = 22`)

Contains ONLY pure Lean 4 `Init` (`Nat`/`Bool`/`List`) executable checker
functions with ZERO Mathlib imports.

- `17 ∤ N` is discharged directly in the verifier via the 6-prime Euler product `< 2`.
- `17 ∣ N` (`p_1 = 17`) covers `p_2 ∈ [18, 606]`, `p_3` (with 6 small Cattaneo prime
  witnesses), 59 non-dominant `(p_2, p_3)` triples, and the dominant `(17, 167, 449)`
  prefix (`p_4 ∈ [54311, 161941]`) sharded across balanced sub-intervals using
  `checkTree1680` with the exact `lo = max(p_4, S_6 / A_6)` lower bound.
-/

namespace UALBF.QPN.Div15Omega22

open NumberTheory.ReflectivePrimitives
open UALBF.QPN.Div15Omega20
open UALBF.QPN.Div15ConfigB
open UALBF.QPN.Div15ConfigDE
open UALBF.QPN.Div15Mixed

/-! ### Part 1: Base Constants & Shared Checkers -/

def N5_dom : Nat := Nat.mul (Nat.mul N3 (Nat.mul 167 167)) (Nat.mul 449 449)
def S5_dom : Nat :=
  Nat.mul (Nat.mul S3 (Nat.add (Nat.add (Nat.mul 167 167) 167) 1))
    (Nat.add (Nat.add (Nat.mul 449 449) 449) 1)

/-- Pure-Init 5-prime upper bound check: `S * (hi + 1)^5 ≤ 2 * N * hi^5`. -/
def checkUB5 (N S hi : Nat) : Bool :=
  let h1 := Nat.add hi 1
  let h2 := Nat.mul hi hi
  let h5 := Nat.mul (Nat.mul h2 h2) hi
  let u2 := Nat.mul h1 h1
  let u5 := Nat.mul (Nat.mul u2 u2) h1
  Nat.ble (Nat.mul S u5) (Nat.mul (Nat.mul 2 N) h5)

/-- Pure-Init small Cattaneo prime witness check for `v_p(N) = 2`:
    verifies `q` is prime via `isPrimeBool`, `q % 8 ∈ {5, 7}`, and `q ∣ p^2 + p + 1`. -/
def checkCattaneoSmallWit (p q : Nat) : Bool :=
  isPrimeBool q &&
  (Nat.beq (Nat.mod q 8) 5 || Nat.beq (Nat.mod q 8) 7) &&
  Nat.beq (Nat.mod (Nat.add (Nat.add (Nat.mul p p) p) 1) q) 0

/-- Pure-Init lookup for a Cattaneo witness `(p, q)` in `wits`. -/
def hasCattaneoWit (p : Nat) : List (Nat × Nat) → Bool
  | [] => false
  | (p', q) :: rest =>
    cond (Nat.beq p' p) (checkCattaneoSmallWit p q) (hasCattaneoWit p rest)

/-- Pure-Init 2-prime tail refutation for `(N6, S6, p4)` using the exact lower bound
    `lo = max(p4, S6 / A6)` and mod-1680 wheel sweep `checkTree1680`. -/
def checkTailV2V2_8 (N6 S6 p4 : Nat) : Bool :=
  let twoN6 := Nat.mul 2 N6
  cond (Nat.ble twoN6 S6) true
    (let A6 := Nat.sub twoN6 S6
     let q0 := Nat.div S6 A6
     let lo := cond (Nat.ble p4 q0) q0 p4
     let hi := Nat.add (Nat.div (Nat.mul 2 S6) A6) 2
     let m0 := Nat.div (Nat.add lo 1) 1680
     let m1 := Nat.div hi 1680
     let span := Nat.add (Nat.sub m1 m0) 1
     let depth := Nat.add (Nat.log2 span) 1
     let (t1, t7, t9, t15) := targetsForS6 S6
     checkTree1680 A6 S6 t1 t7 t9 t15 hi depth m0)

/-- Pure-Init range check for `p_4 ∈ [lo, hi]` given `(N5, S5)` and optional Cattaneo witnesses. -/
def checkP4Range (N5 S5 lo hi : Nat) (wits : List (Nat × Nat)) : Bool :=
  let span := Nat.add (Nat.sub hi lo) 1
  let depth := Nat.add (Nat.log2 span) 1
  checkRangeTree
    (fun p4 =>
      cond (isAdmissibleV2 p4)
        (let N6 := Nat.mul N5 (Nat.mul p4 p4)
         let S6 := Nat.mul S5 (Nat.add (Nat.add (Nat.mul p4 p4) p4) 1)
         cond (Nat.ble (Nat.mul 2 N6) S6) true
           (cond (hasCattaneoWit p4 wits) true (checkTailV2V2_8 N6 S6 p4)))
        true)
    hi depth lo

/-- Pure-Init check for a single non-dominant `(p2, p3, hi4)` triple. -/
def checkOtherTriple (p2 p3 hi4 : Nat) : Bool :=
  let N4 := Nat.mul N3 (Nat.mul p2 p2)
  let S4 := Nat.mul S3 (Nat.add (Nat.add (Nat.mul p2 p2) p2) 1)
  let N5 := Nat.mul N4 (Nat.mul p3 p3)
  let S5 := Nat.mul S4 (Nat.add (Nat.add (Nat.mul p3 p3) p3) 1)
  cond (Nat.ble (Nat.mul 2 N5) S5) true
    (checkUB3 N5 S5 hi4 && checkP4Range N5 S5 (Nat.add p3 1) hi4 [])

def checkOtherList : List (Nat × Nat × Nat) → Bool
  | [] => true
  | (p2, p3, hi4) :: rest =>
    cond (checkOtherTriple p2 p3 hi4) (checkOtherList rest) false

/-- Pure-Init check for a dominant `(17, 167, 449)` sub-interval `[lo, hi]` with witnesses. -/
def checkDomRange (lo hi : Nat) (wits : List (Nat × Nat)) : Bool :=
  checkP4Range N5_dom S5_dom lo hi wits

/-! ### Part 2: Certified Tables & Coverage Checkers -/

def p2SpecsO22 : List (Nat × Nat) :=
  [
    (167, 1779), (239, 985), (311, 795), (353, 738), (383, 709), (449, 664), (479, 649), (593, 609)
  ]

def p3WitsO22 : List (Nat × Nat) :=
  [
    (929, 157), (953, 181), (983, 103), (1289, 127), (1553, 397), (1697, 229)
  ]

def otherTriplesO22_0 : List (Nat × Nat × Nat) :=
  [
    (167, 479, 18950)
  ]

def otherTriplesO22_1 : List (Nat × Nat × Nat) :=
  [
    (167, 593, 5353), (167, 617, 4791), (167, 647, 4277), (167, 743, 3328), (167, 761, 3215),
    (167, 839, 2842), (167, 857, 2776), (167, 881, 2697), (167, 911, 2609), (167, 1097, 2245),
    (167, 1151, 2176), (167, 1193, 2128), (167, 1217, 2104), (167, 1223, 2098), (167, 1487, 1904),
    (167, 1559, 1867), (167, 1583, 1856), (239, 311, 3569), (239, 353, 2450), (239, 383, 2074),
    (239, 449, 1638), (239, 479, 1522), (239, 593, 1264), (239, 617, 1230), (239, 647, 1193),
    (239, 743, 1105), (239, 761, 1092), (239, 839, 1046), (239, 857, 1037), (239, 881, 1025),
    (239, 911, 1013), (311, 353, 1366), (311, 383, 1240), (311, 449, 1070), (311, 479, 1019),
    (311, 593, 897), (311, 617, 879), (311, 647, 860), (311, 743, 814), (311, 761, 807),
    (353, 383, 1070), (353, 449, 941), (353, 479, 902), (353, 593, 804), (353, 617, 791),
    (353, 647, 775), (383, 449, 880), (383, 479, 845), (383, 593, 759), (383, 617, 747),
    (383, 647, 733), (449, 479, 762), (449, 593, 692), (449, 617, 681), (449, 647, 670),
    (479, 593, 670), (479, 617, 660), (479, 647, 650)
  ]

def otherTriplesO22 : List (Nat × Nat × Nat) := otherTriplesO22_0 ++ otherTriplesO22_1

def domWitsO22_0 : List (Nat × Nat) :=
  [
    (54311, 487)
  ]

def domWitsO22_1 : List (Nat × Nat) :=
  []

def domWitsO22_2 : List (Nat × Nat) :=
  []

def domWitsO22_3 : List (Nat × Nat) :=
  [
    (54767, 11437)
  ]

def domWitsO22_4 : List (Nat × Nat) :=
  [
    (55079, 1783), (55217, 109), (55343, 223)
  ]

def domWitsO22_5 : List (Nat × Nat) :=
  [
    (55511, 21277), (55529, 709), (55697, 727), (55793, 277), (55817, 7207)
  ]

def domWitsO22_6 : List (Nat × Nat) :=
  [
    (56393, 421), (56519, 7879)
  ]

def domWitsO22_7 : List (Nat × Nat) :=
  [
    (57041, 2887)
  ]

def domWitsO22_8 : List (Nat × Nat) :=
  [
    (57329, 9391), (57839, 103)
  ]

def domWitsO22_9 : List (Nat × Nat) :=
  [
    (58031, 229), (58169, 613), (58313, 34213), (58439, 127), (58511, 181), (58913, 613)
  ]

def domWitsO22_10 : List (Nat × Nat) :=
  [
    (59207, 349), (59417, 22093), (59921, 541), (60161, 1621), (60353, 2143)
  ]

def domWitsO22_11 : List (Nat × Nat) :=
  [
    (60689, 6271), (60761, 44071), (60887, 373), (61151, 19087), (61487, 127), (61673, 4951), (61703, 607), (62081, 487),
    (62639, 1303), (62753, 46687), (63353, 127)
  ]

def domWitsO22_12 : List (Nat × Nat) :=
  [
    (63671, 56527), (63689, 151), (63719, 109), (63929, 7951), (64433, 421), (64937, 14029), (65129, 757), (65519, 991),
    (65609, 367), (65687, 15901), (65777, 1783), (65831, 757), (66191, 223), (66359, 199)
  ]

def domWitsO22_13 : List (Nat × Nat) :=
  [
    (67103, 997), (67511, 103), (67607, 853), (67943, 15349), (68447, 661), (68543, 373), (68687, 127), (68927, 2551)
  ]

def domWitsO22_14 : List (Nat × Nat) :=
  [
    (69833, 28087), (70241, 109), (70841, 39103), (70913, 109), (71039, 4549), (71153, 151), (71777, 18199), (72047, 15877),
    (72161, 6007), (72353, 70351), (72551, 9397), (72617, 1567), (72623, 541), (73079, 1093), (73361, 7351)
  ]

def domWitsO22_15 : List (Nat × Nat) :=
  [
    (75017, 229), (75353, 1669), (75503, 51871), (75743, 1831), (76289, 157), (76679, 18229), (76919, 1087), (77279, 151),
    (77687, 487), (78041, 157), (78167, 919), (78401, 151), (78791, 373)
  ]

def domWitsO22_16 : List (Nat × Nat) :=
  [
    (79847, 13093), (79889, 709), (80489, 103), (80513, 229), (80657, 1789), (80849, 2287), (81017, 10429), (81023, 367),
    (81047, 7591), (81119, 151), (81353, 9973), (81359, 109), (81401, 181), (81527, 2287), (82073, 631), (82193, 11839),
    (82487, 181), (82799, 439), (83537, 277), (83639, 1279), (84017, 8839), (84047, 277), (84143, 709), (84239, 11239),
    (84377, 4447), (85847, 74383), (85889, 541)
  ]

def domWitsO22_17 : List (Nat × Nat) :=
  [
    (86729, 1831), (87281, 39133), (87743, 373), (87881, 3943), (88079, 853), (88919, 127), (89087, 58207), (89633, 229),
    (89753, 76519), (89759, 103), (89783, 10789), (90023, 127), (90089, 181), (90191, 8191), (90263, 463), (91199, 733),
    (91433, 199), (91943, 1399), (91967, 127), (92111, 271), (92567, 367), (92681, 151), (92753, 1093), (92951, 223),
    (93113, 157), (93329, 397), (93383, 8599), (93497, 661), (93887, 1063), (93911, 1303), (94433, 181)
  ]

def domWitsO22_18 : List (Nat × Nat) :=
  [
    (95633, 2311), (95873, 439), (96431, 13327), (96857, 4957), (97649, 2269), (98129, 3847), (98297, 5167), (98327, 45013),
    (98561, 39607), (98873, 541), (98897, 157), (98993, 349), (99023, 151), (99191, 21871), (99497, 223), (99839, 157),
    (100847, 34693), (101111, 127), (101681, 349), (101879, 28183), (101921, 52957), (102329, 277), (102359, 967), (102497, 229),
    (102593, 71983), (102647, 151), (103001, 1039), (103319, 8431), (103409, 373)
  ]

def domWitsO22_19 : List (Nat × Nat) :=
  [
    (103577, 367), (104207, 181), (104417, 157), (104849, 223), (105449, 4903), (105761, 199), (106121, 229), (106433, 157),
    (106487, 151), (106823, 6229), (106961, 1213), (107777, 27631), (107897, 103), (107999, 3319), (108041, 727), (108191, 109),
    (108263, 4783), (108359, 25303), (108863, 223), (109367, 229), (109721, 85669), (109751, 103), (109793, 1327), (109913, 55381),
    (109943, 7207), (110039, 1741), (110129, 277), (110183, 367), (110753, 1999), (111593, 2221), (111623, 271), (112097, 109),
    (112223, 103), (112481, 3919), (112577, 751), (112967, 5557), (113081, 1951), (113111, 77167), (113903, 919), (113921, 709)
  ]

def domWitsO22_20 : List (Nat × Nat) :=
  [
    (114311, 439), (114407, 127), (114479, 103), (114743, 23029), (114761, 1597), (114833, 10399), (115151, 8317), (115361, 2389),
    (115793, 757), (116009, 1093), (116201, 4327), (116537, 4783), (116663, 157), (116927, 2917), (116969, 113149), (117017, 421),
    (117071, 1231), (117239, 181), (117839, 349), (117911, 1447), (118343, 9181), (118457, 367), (119033, 991), (119087, 1951),
    (119489, 157), (119633, 757), (120041, 103), (120401, 463), (120431, 157), (120503, 127), (121271, 109), (121313, 373),
    (121439, 613), (121889, 151), (121967, 2797), (122279, 919), (122321, 2671), (122471, 5869), (122561, 109), (122849, 2239),
    (122921, 41269), (123143, 14221), (123401, 18133), (123527, 45319), (123551, 127), (123593, 709), (123719, 631), (123863, 3301),
    (123887, 109), (123983, 229), (124193, 1021), (124199, 157), (124823, 36469), (125201, 103), (125639, 3511), (125777, 1063),
    (126041, 8317), (126713, 13831), (126839, 103), (127217, 1117), (127583, 421), (129023, 853), (129113, 9967), (129449, 829),
    (129527, 103), (129641, 199), (129953, 1279), (130073, 277), (130409, 109)
  ]

def domWitsO22_21 : List (Nat × Nat) :=
  [
    (131447, 6991), (131519, 2269), (131591, 127), (131969, 4909), (132233, 1789), (132761, 151), (133439, 3733), (133631, 271),
    (134417, 199), (134471, 103), (134777, 4759), (135089, 103), (135119, 28111), (135257, 271), (135353, 7549), (135449, 5077),
    (135479, 151), (135617, 181), (135623, 223), (136337, 44773), (136463, 17431), (136727, 103), (137201, 4789), (137537, 12301),
    (137633, 17623), (137639, 271), (138113, 439), (138449, 127), (139079, 133669), (139121, 1999), (139943, 33829), (140159, 373),
    (140321, 5647), (141161, 733), (141497, 127), (141671, 103), (141959, 31957), (142271, 9679), (142553, 823), (142841, 2719),
    (143249, 48991), (143489, 109), (143513, 751), (143879, 277), (144161, 109), (144311, 85087), (144383, 1933), (144737, 27031),
    (144887, 127), (145361, 27943), (145391, 181), (145823, 463), (146009, 139831), (146639, 271), (146681, 31333), (146777, 109),
    (146807, 157), (147551, 199), (147617, 367), (147881, 157), (148361, 199), (148721, 109), (148793, 1381), (149033, 9277),
    (149351, 1663), (149393, 109), (149759, 151), (150041, 44701), (150401, 14143), (150407, 373), (150743, 87421), (151289, 1063),
    (151343, 349), (151871, 1453), (152039, 3391), (152393, 103), (153089, 1597), (153137, 199), (153719, 23311), (154409, 4903),
    (154769, 271), (155783, 4591), (155849, 23431), (156089, 2143), (156719, 103), (156833, 997), (157247, 32191), (157457, 229),
    (157841, 127), (158129, 151), (158303, 1663), (158927, 34159), (159503, 487), (159671, 32029), (159839, 109), (160313, 349),
    (160649, 1279), (160751, 10663), (161159, 5527), (161561, 9319)
  ]

def domBoundsO22 : List (Nat × Nat) :=
  [
    (53981, 54448), (54449, 54520), (54521, 54616), (54617, 54982), (54983, 55438), (55439, 56086),
    (56087, 56686), (56687, 57118), (57119, 57976), (57977, 58942), (58943, 60496), (60497, 63376),
    (63377, 66862), (66863, 69472), (69473, 74902), (74903, 79816), (79817, 86398), (86399, 94582),
    (94583, 103528), (103529, 114112), (114113, 130438), (130439, 161941)
  ]

def checkP2CoverO22 : Bool :=
  checkUB5 N3 S3 606 &&
  checkRangeTree
    (fun p2 =>
      cond (isAdmissibleV2 p2)
        (cond (Nat.ble (Nat.mul 2 (Nat.mul N3 (Nat.mul p2 p2)))
                       (Nat.mul S3 (Nat.add (Nat.add (Nat.mul p2 p2) p2) 1)))
          true
          (p2SpecsO22.any (fun e => Nat.beq e.1 p2)))
        true)
    606 10 18

def checkP3CoverOne (p2 hi3 : Nat) : Bool :=
  let N4 := Nat.mul N3 (Nat.mul p2 p2)
  let S4 := Nat.mul S3 (Nat.add (Nat.add (Nat.mul p2 p2) p2) 1)
  let lo := Nat.add p2 1
  let span := Nat.add (Nat.sub hi3 lo) 1
  let depth := Nat.add (Nat.log2 span) 1
  checkUB4 N4 S4 hi3 &&
  checkRangeTree
    (fun p3 =>
      cond (isAdmissibleV2 p3)
        (let N5 := Nat.mul N4 (Nat.mul p3 p3)
         let S5 := Nat.mul S4 (Nat.add (Nat.add (Nat.mul p3 p3) p3) 1)
         cond (Nat.ble (Nat.mul 2 N5) S5) true
           (cond (hasCattaneoWit p3 p3WitsO22) true
             (cond (Nat.beq p2 167 && Nat.beq p3 449) true
               (otherTriplesO22.any (fun e => Nat.beq e.1 p2 && Nat.beq e.2.1 p3)))))
        true)
    hi3 depth lo

def checkP3CoverList : List (Nat × Nat) → Bool
  | [] => true
  | (p2, hi3) :: rest => cond (checkP3CoverOne p2 hi3) (checkP3CoverList rest) false

def checkP3CoverO22 : Bool := checkP3CoverList p2SpecsO22

def checkDomUB3 : Bool := checkUB3 N5_dom S5_dom 161941

/-! ### Part 3: RefutationTree Registration & Top-Level Checker -/

/-- Leaf check type for `(4, 6, 2^6)`, instantiating polymorphic `RefutationTree`. -/
inductive Div15Omega22Check where
  | full : Div15Omega22Check
  | omegaCeiling (es : List UALBF.QPN.ReflectiveCertCore.Entry) (rem : Nat) : Div15Omega22Check
  | cofactorPowDvd (es : List UALBF.QPN.ReflectiveCertCore.Entry) (rem idx : Nat) : Div15Omega22Check
  deriving Repr, BEq

/-- Polymorphic `RefutationTree` instantiation for `(4, 6, 2^6)`. -/
abbrev Div15Omega22Tree := UALBF.Kernel.RefutationTree Div15Omega22Check

/-- Top-level pure-Init reflective checker for `(4, 6, 2^6)`. -/
def checkDiv15Omega22 : Div15Omega22Check → Bool
  | .full =>
    checkP2CoverO22 &&
    checkP3CoverO22 &&
    checkDomUB3 &&
    checkOtherList otherTriplesO22_0 &&
    checkOtherList otherTriplesO22_1 &&
    checkDomRange 53981 54448 domWitsO22_0 &&
    checkDomRange 54449 54520 domWitsO22_1 &&
    checkDomRange 54521 54616 domWitsO22_2 &&
    checkDomRange 54617 54982 domWitsO22_3 &&
    checkDomRange 54983 55438 domWitsO22_4 &&
    checkDomRange 55439 56086 domWitsO22_5 &&
    checkDomRange 56087 56686 domWitsO22_6 &&
    checkDomRange 56687 57118 domWitsO22_7 &&
    checkDomRange 57119 57976 domWitsO22_8 &&
    checkDomRange 57977 58942 domWitsO22_9 &&
    checkDomRange 58943 60496 domWitsO22_10 &&
    checkDomRange 60497 63376 domWitsO22_11 &&
    checkDomRange 63377 66862 domWitsO22_12 &&
    checkDomRange 66863 69472 domWitsO22_13 &&
    checkDomRange 69473 74902 domWitsO22_14 &&
    checkDomRange 74903 79816 domWitsO22_15 &&
    checkDomRange 79817 86398 domWitsO22_16 &&
    checkDomRange 86399 94582 domWitsO22_17 &&
    checkDomRange 94583 103528 domWitsO22_18 &&
    checkDomRange 103529 114112 domWitsO22_19 &&
    checkDomRange 114113 130438 domWitsO22_20 &&
    checkDomRange 130439 161941 domWitsO22_21
  | .omegaCeiling es rem => UALBF.QPN.ReflectiveCertCore.checkOmegaCeilingEntries es rem
  | .cofactorPowDvd es rem idx => UALBF.QPN.ReflectiveCertCore.checkCofactorPowDvdEntries es rem idx

end UALBF.QPN.Div15Omega22
