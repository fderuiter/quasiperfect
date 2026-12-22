import Quasiperfect.Kernel.SecondLargestCore
/-! Pure-kernel 55-node, 0-leaf certificate establishing `P_4^+(N) ≥ 23`
    for every quasiperfect number `N` (using `P_1 ≥ 97`, `P_2 ≥ 67`, `P_3 ≥ 29`,
    and starvation floor `354816 / 188471`).
    Zero Mathlib imports; pool and DFS completeness verified strictly by `rfl`. -/

namespace UALBF.QPN.SecondLargest.FourthLargest23Cert

open UALBF.QPN.SmoothnessStraddle
open UALBF.QPN.SecondLargest

def fourthLargest23Primes : List Nat :=
  [3, 5, 7, 11, 13, 17, 19]

theorem fourthLargest23Pool_ok : checkOddPrimePool 23 fourthLargest23Primes = true := rfl

theorem fourthLargest23DFS_ok :
    checkMultiPrimeBound 3 29 354816 188471 true fourthLargest23Primes 0 BTree.empty = true := rfl

end UALBF.QPN.SecondLargest.FourthLargest23Cert
