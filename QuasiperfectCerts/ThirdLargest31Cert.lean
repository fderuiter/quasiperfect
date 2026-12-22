import Quasiperfect.Kernel.SecondLargestCore
/-! Pure-kernel 2-leaf `.p2Interval` certificate establishing `P_3^+(N) ≥ 31`
    for every quasiperfect number `N` (using `P_1 ≥ 97`, `P_2 ≥ 67`, floor `12672 / 6499`).
    Closes both surviving leaves on `S = [3, 13, 17, 19, 23, 29]` (`v_3 = 4` and `v_3 ≥ 12`).
    Zero Mathlib imports; pool and DFS completeness verified strictly by `rfl`. -/

namespace UALBF.QPN.SecondLargest.ThirdLargest31Cert

open UALBF.QPN.SmoothnessStraddle
open UALBF.QPN.SecondLargest

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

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
private abbrev ssp := SecondLargestTree.split
private abbrev bn := @BTree.node SecondLargestSubsetCert
private abbrev be : BTree SecondLargestSubsetCert := BTree.empty

def thirdLargest31Primes : List Nat :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29]

noncomputable def leafV3Fixed4 : SecondLargestSubsetCert :=
  ⟨[(22, []), (4, []), (16, []), (2, []), (6, []), (4, [])],
   p2i 113 [
  pr 4 [] (pi [pc 7, pr 22 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 13, pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pr 2 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 5, pc 3, pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 17, pc 3, pc 5, pr 30 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pr 10 [] (sp 5 10 [m8, m8, (cp 19)] st ov)]),
  pc 3,
  pr 2 [] (pi [pr 28 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 7, pc 17, pc 3, pr 6 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 5, pc 3, pc 13]),
  pr 16 [m3, (cp 23), m8, m8] (pi [pc 3, pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 7, pc 3, pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 5, pc 3]),
  pc 3,
  pc 7,
  pr 4 [] (pi [pc 3, pc 7, pc 5, pc 3, pc 11]),
  pc 3,
  pr 4 [] (pi [pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 5]),
  pc 5,
  pc 3,
  pr 2 [] (pi [pc 5, pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 7]),
  pc 7,
  pc 3,
  pc 5,
  pr 10 [m3] (pi [pr 10 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov)]),
  pc 3,
  pr 30 [] (pi [pc 3, pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov)]),
  pr 4 [] (pi [pc 5, pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3]),
  pc 3,
  pr 4 [] (pi [pc 11, pc 3]),
  pr 6 [] (pi [pc 3, pc 7]),
  pc 3,
  pr 10 [] (pi [pc 5])
]⟩

noncomputable def leafV3Ge12 : SecondLargestSubsetCert :=
  ⟨[(22, []), (4, []), (16, []), (2, []), (6, []), (12, [])],
   p2i 148 [
  pr 4 [] sov,
  pc 3,
  pr 2 [] sov,
  pr 16 [m3, (cp 23), m8, m8] sov,
  pc 3,
  pc 7,
  pr 4 [] (pi [pr 12 [(cp 19), (cy 5 5), (cp 29), (cp 19), (cy 11 463)] (sp 5 10 [m8, m8, (cp 19)] (sp 7 24 [m8, (cy 17 1871), m8, (cp 13), m8] st ov) ov), pr 18 [m3, (cp 23), m8, m8, (cy 17 919)] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 13, pc 19, pc 3, pr 12 [(cy 5 31), m8, (cp 19), m8] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 5, pc 3, pc 7, pr 16 [(cy 5 5), m8, m3, m8, (cp 79), m8] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 5, pc 11, pc 3, pr 16 [(cy 7 71), (pm 37), m8, m8, (pm 5)] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 7, pc 3, pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 29, pc 3, pr 2 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 5, pc 3, pc 11, pr 10 [m3] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 5, pc 17, pc 3, pc 7, pr 16 [(cp 29), m3, m8, m8, m3] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pr 2 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 23, pc 3, pr 4 [(cp 19)] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 5, pc 3, pr 6 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pr 6 [(cy 5 5)] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 5, pr 16 [(cy 7 71), m3, m8, m8, m3] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 17, pc 11, pc 3, pc 29, pr 10 [m3] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 7, pc 5, pc 3, pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 13, pc 3, pc 5, pc 7, pc 3, pc 31, pc 19, pc 3, pr 6 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pr 6 [(cy 5 31)] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pr 12 [(cy 5 71), m8, (cp 13), m8] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 5, pc 3, pr 10 [(cy 3 127), m8, m8, (cp 19)] (sp 5 10 [m8, m8, (cp 19)] st ov), pr 12 [(cy 5 5), m8, m3, m8] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 5, pr 18 [m3, (cp 23), m8, m8, (cy 17 103)] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pr 16 [(cp 29), (cp 19), m8, m8, (cy 3 997)] (sp 5 10 [m8, m8, (cp 19)] st ov), pr 10 [(cy 5 71), (cy 7 7), m3] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pr 12 [(cy 5 101), m8, (cy 3 31), m8] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 7, pc 3, pc 13, pc 5, pc 3, pr 4 [(cp 79)] (sp 5 10 [m8, m8, (cp 19)] st ov), pr 16 [m3, (cy 11 727), m8, m8] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 5, pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 11, pc 31, pc 3, pc 7, pc 13, pc 3, pc 17, pc 5, pc 3, pc 19, pc 7, pc 3, pc 5, pc 23, pc 3, pr 18 [(cp 13), m8, m8, (cp 13), (cp 23), m8, m8, (cp 17)] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 29, pc 3, pr 6 [(cy 3 7), (cy 5 151)] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 37, pc 3, pr 24 [(cy 7 7), (cp 19), m8, m8, (pm 31), (cy 17 103), m8, m8, (cy 23 1013)] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 5, pc 3, pc 7, pr 16 [(cy 7 71), m3, m8, m8, m3] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 5, pc 19, pc 3, pc 13, pc 7, pc 3, pc 11, pr 10 [(cy 5 31), (cp 29), m3] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 23, pc 5, pc 3, pr 16 [(cy 3 7), m8, m8, (cy 3 7), (cp 23), m8, m8] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 17, pc 3, pc 5, pc 13, pc 3, pc 7, pr 10 [(cy 5 61), (cy 7 463), m3] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pr 22 [(cy 7 7), m3, m8, m8, m3, (cp 17), m8, m8] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pr 10 [(cp 13), m8, m8, (cp 13)] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 5, pc 3, pr 4 [(cp 13)] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 11, pc 3, pc 5, pr 6 [(pm 4831)] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pr 12 [(cy 5 5), m8, (cp 19), m8] (sp 5 10 [m8, m8, (cp 19)] st ov), pr 6 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 31, pr 16 [(cy 5 31), m8, m3, m8, (cy 13 53), m8] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 7, pc 5, pc 3, pc 13, pr 12 [(cy 5 5), (cy 7 7), m3, (pm 2333)] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 5, pc 7, pc 3, pr 16 [(cy 3 7), m8, m8, (cy 3 7), (cp 23), m8, m8] (sp 5 10 [m8, m8, (cp 19)] st ov), pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pr 2 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pr 10 [m3] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pr 16 [(cy 7 197), (cp 19), m8, m8, (cp 19)] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 5, pc 3, pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 19, pc 3]),
  pc 3,
  pr 4 [] (pi [pr 16 [m3, (cp 23), m8, m8] (sp 5 10 [m8, m8, (cp 19)] (sp 7 24 [m8, (cy 17 1871), m8, (cp 13), m8] st ov) ov), pc 3, pr 6 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 7, pc 3, pr 28 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 5, pc 3, pc 13, pr 12 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 5, pc 17, pc 3, pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 19, pc 3, pc 7, pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 23, pc 5, pc 3, pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 7, pc 3, pc 5, pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 17, pr 6 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 11, pr 12 [(cy 5 1861), m8, m3, m8] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pr 2 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 5, pc 3, pc 7, pr 6 [(cy 5 5)] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 5, pr 30 [(cy 7 7), m3, m8, m8, m3, (cy 17 239), m8, m8, (cy 23 277), (cy 5 191), m8, m8] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pr 2 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 7, pc 3, pc 13, pr 10 [m3] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pr 6 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 5, pc 3, pc 19]),
  pc 5,
  pc 3,
  pr 2 [] (pi [pr 10 [] ov, pc 3, pc 19, pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 5, pc 3, pr 2 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 11, pc 3, pc 5, pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pr 6 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pr 36 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 7, pc 3, pc 11, pc 5]),
  pc 7,
  pc 3,
  pc 5,
  pr 10 [m3] (pi [pc 3, pr 16 [(cp 19), (cy 5 5), (cy 7 197), (cp 19), (cp 23), (cy 13 53), (cp 19)] (sp 5 10 [m8, m8, (cp 19)] st ov), pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pr 6 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 11, pc 3, pc 17, pc 5, pc 3, pc 7]),
  pc 3,
  pr 30 [] (pi [pc 3, pc 5, pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pr 10 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pr 28 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 7, pc 17]),
  pr 4 [] (pi [pc 3, pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 5, pc 3, pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pr 6 [(cy 5 5)] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3]),
  pc 3,
  pr 4 [] (pi [pc 3, pr 4 [(cp 19)] (sp 5 10 [m8, m8, (cp 19)] st ov), pr 16 [m3, (cy 11 727), m8, m8] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pc 5, pc 13, pc 3]),
  pr 6 [] (pi [pr 6 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3, pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 5, pc 3, pr 4 [(cp 19)] (sp 5 10 [m8, m8, (cp 19)] st ov)]),
  pc 3,
  pr 10 [] (pi [pc 3, pc 5, pc 7, pc 3, pc 13]),
  pc 5,
  pc 3,
  pc 7,
  pc 11,
  pc 3,
  pc 5,
  pr 4 [] (pi [pc 5, pc 3, pr 4 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov)]),
  pc 3,
  pr 16 [] (pi [pc 13, pc 3, pr 16 [] (sp 5 10 [m8, m8, (cp 19)] st ov)]),
  pc 7,
  pc 3,
  pr 10 [] (pi [pc 3, pc 7, pr 12 [] (sp 5 10 [m8, m8, (cp 19)] st ov), pc 3]),
  pr 4 [] (pi [pr 16 [] ov, pc 3, pc 7]),
  pc 3,
  pc 11,
  pc 5,
  pc 3
]⟩

noncomputable def thirdLargest31Certs : BTree SecondLargestSubsetCert :=
  bn 1988 leafV3Ge12 be (bn 1989 leafV3Fixed4 be be)

theorem thirdLargest31Pool_ok : checkOddPrimePool 31 thirdLargest31Primes = true := rfl

theorem thirdLargest31DFS_ok :
    checkMultiPrimeBound 2 67 12672 6499 true thirdLargest31Primes 7 thirdLargest31Certs = true :=
  rfl

end UALBF.QPN.SecondLargest.ThirdLargest31Cert
