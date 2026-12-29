import Quasiperfect.Kernel.QuadFormNeg2CertCore

/-!
# Zero-Mathlib `QuadFormNeg2Cert` Bottleneck Certificate Definitions (`3^4 * 5^6` Prefixes)

Pure-Init certificate data for all 13 audited `3^4 * 5^6` bottleneck prefixes
(`m₀ = 3² * 5³ = 1125` and its single- and double-prime extensions).
The pure-kernel `decide` sweeps live in `QuasiperfectCerts/QuadFormNeg2BottleneckCertAssembly.lean`.

Zero `sorry`, zero `admit`, zero custom axioms, and zero `native_decide`.
-/

namespace UALBF.Certificate.QuadFormNeg2BottleneckCerts

open NumberTheory.PrimalityCert
open UALBF.Certificate.QuadFormNeg2Cert

/-! ### Part 1: CRT Lower-Bound Certificates (`1125`, `19125`, `46125`, `784125`) -/

/-- CRT lower-bound certificate for `3^4 * 5^6` (`m₀ = 1125`, `D = 2363251`, 4 residues). -/
def certPrefix1125 : QuadFormNeg2Cert :=
  .crtLowerBound 1125 2363251 341027
    { n := 1125, factors := [(3, 2), (5, 3)],
      primeCerts := [.smallPrime 3, .smallPrime 5] }
    { n := 2363251, factors := [(11, 2), (19531, 1)],
      primeCerts := [.smallPrime 11, .smallPrime 19531] }
    [70, 7942]
    1573400
    [264434, 341027, 2022224, 2098817]

/-- CRT lower-bound certificate for `3^4 * 5^6 * 17^2` (`m₀ = 19125`, 8 residues). -/
def certPrefix19125 : QuadFormNeg2Cert :=
  .crtLowerBound 19125 725518057 539675377
    { n := 19125, factors := [(3, 2), (5, 3), (17, 1)],
      primeCerts := [.smallPrime 3, .smallPrime 5, .smallPrime 17] }
    { n := 725518057, factors := [(11, 2), (307, 1), (19531, 1)],
      primeCerts := [.smallPrime 11, .smallPrime 307, .smallPrime 19531] }
    [70, 54, 7942]
    262969473
    [14751120, 119954187, 185842680, 320547987,
     404970070, 539675377, 605563870, 710766937]

/-- CRT lower-bound certificate for `3^4 * 5^6 * 41^2` (`m₀ = 46125`, 8 residues). -/
def certPrefix46125 : QuadFormNeg2Cert :=
  .crtLowerBound 46125 4071881473 205942229
    { n := 46125, factors := [(3, 2), (5, 3), (41, 1)],
      primeCerts := [.smallPrime 3, .smallPrime 5, .smallPrime 41] }
    { n := 4071881473, factors := [(11, 2), (1723, 1), (19531, 1)],
      primeCerts := [.smallPrime 11, .smallPrime 1723, .smallPrime 19531] }
    [70, 534, 7942]
    1022980217
    [205942229, 231532640, 1557043017, 1994517886,
     2077363587, 2514838456, 3840348833, 3865939244]

/-- CRT lower-bound certificate for `3^4 * 5^6 * 17^2 * 41^2` (`m₀ = 784125`, 16 residues). -/
def certPrefix784125 : QuadFormNeg2Cert :=
  .crtLowerBound 784125 1250067612211 109234346701
    { n := 784125, factors := [(3, 2), (5, 3), (17, 1), (41, 1)],
      primeCerts := [.smallPrime 3, .smallPrime 5, .smallPrime 17, .smallPrime 41] }
    { n := 1250067612211, factors := [(11, 2), (307, 1), (1723, 1), (19531, 1)],
      primeCerts := [.smallPrime 11, .smallPrime 307, .smallPrime 1723, .smallPrime 19531] }
    [70, 54, 534, 7942]
    388565572319
    [109234346701, 148412321779, 157592145682, 185481959007,
     196770120760, 224659934085, 491486426468, 530664401546,
     719403210665, 758581185743, 1025407678126, 1053297491451,
     1064585653204, 1092475466529, 1101655290432, 1140833265510]

/-! ### Part 2: Coprimality Obstruction Certificates (`7875`, `34875`) -/

/-- Coprimality obstruction certificate for `3^4 * 5^6 * 7^2` (`m₀ = 7875`, `p = 3`). -/
def certPrefix7875 : QuadFormNeg2Cert :=
  .coprimeObstruction 7875 134705307
    { n := 7875, factors := [(3, 2), (5, 3), (7, 1)],
      primeCerts := [.smallPrime 3, .smallPrime 5, .smallPrime 7] }
    3 (.smallPrime 3)

/-- Coprimality obstruction certificate for `3^4 * 5^6 * 31^2` (`m₀ = 34875`, `p = 3`). -/
def certPrefix34875 : QuadFormNeg2Cert :=
  .coprimeObstruction 34875 2346708243
    { n := 34875, factors := [(3, 2), (5, 3), (31, 1)],
      primeCerts := [.smallPrime 3, .smallPrime 5, .smallPrime 31] }
    3 (.smallPrime 3)

/-! ### Part 3: Mod-8 Obstruction Certificates (`q ∈ {11, 13, 19, 23, 29, 37, 43}`) -/

/-- Mod-8 obstruction certificate for `3^4 * 5^6 * 11^2` (`m₀ = 12375`, `7 ∣ D`). -/
def certPrefix12375 : QuadFormNeg2Cert :=
  .mod8Obstruction 12375 314312383
    { n := 12375, factors := [(3, 2), (5, 3), (11, 1)],
      primeCerts := [.smallPrime 3, .smallPrime 5, .smallPrime 11] }
    7 (.smallPrime 7)

/-- Mod-8 obstruction certificate for `3^4 * 5^6 * 13^2` (`m₀ = 14625`, `61 ∣ D`). -/
def certPrefix14625 : QuadFormNeg2Cert :=
  .mod8Obstruction 14625 432474933
    { n := 14625, factors := [(3, 2), (5, 3), (13, 1)],
      primeCerts := [.smallPrime 3, .smallPrime 5, .smallPrime 13] }
    61 (.smallPrime 61)

/-- Mod-8 obstruction certificate for `3^4 * 5^6 * 19^2` (`m₀ = 21375`, `127 ∣ D`). -/
def certPrefix21375 : QuadFormNeg2Cert :=
  .mod8Obstruction 21375 900398631
    { n := 21375, factors := [(3, 2), (5, 3), (19, 1)],
      primeCerts := [.smallPrime 3, .smallPrime 5, .smallPrime 19] }
    127 (.smallPrime 127)

/-- Mod-8 obstruction certificate for `3^4 * 5^6 * 23^2` (`m₀ = 25875`, `7 ∣ D`). -/
def certPrefix25875 : QuadFormNeg2Cert :=
  .mod8Obstruction 25875 1306877803
    { n := 25875, factors := [(3, 2), (5, 3), (23, 1)],
      primeCerts := [.smallPrime 3, .smallPrime 5, .smallPrime 23] }
    7 (.smallPrime 7)

/-- Mod-8 obstruction certificate for `3^4 * 5^6 * 29^2` (`m₀ = 32625`, `13 ∣ D`). -/
def certPrefix32625 : QuadFormNeg2Cert :=
  .mod8Obstruction 32625 2058391621
    { n := 32625, factors := [(3, 2), (5, 3), (29, 1)],
      primeCerts := [.smallPrime 3, .smallPrime 5, .smallPrime 29] }
    13 (.smallPrime 13)

/-- Mod-8 obstruction certificate for `3^4 * 5^6 * 37^2` (`m₀ = 41625`, `7 ∣ D`). -/
def certPrefix41625 : QuadFormNeg2Cert :=
  .mod8Obstruction 41625 3325094157
    { n := 41625, factors := [(3, 2), (5, 3), (37, 1)],
      primeCerts := [.smallPrime 3, .smallPrime 5, .smallPrime 37] }
    7 (.smallPrime 7)

/-- Mod-8 obstruction certificate for `3^4 * 5^6 * 43^2` (`m₀ = 48375`, `631 ∣ D`). -/
def certPrefix48375 : QuadFormNeg2Cert :=
  .mod8Obstruction 48375 4473634143
    { n := 48375, factors := [(3, 2), (5, 3), (43, 1)],
      primeCerts := [.smallPrime 3, .smallPrime 5, .smallPrime 43] }
    631 (.smallPrime 631)

end UALBF.Certificate.QuadFormNeg2BottleneckCerts
