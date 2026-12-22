import Quasiperfect.Kernel.SecondLargestCore
/-! Pure-kernel 55-node, 0-leaf certificate establishing `P_3^+(N) ≥ 29`
    for every quasiperfect number `N` (using `P_1 ≥ 97`, `P_2 ≥ 67`, floor `12672 / 6499`).
    Zero Mathlib imports; pool and DFS completeness verified strictly by `rfl`. -/

namespace UALBF.QPN.SecondLargest.ThirdLargest29Cert

open UALBF.QPN.SmoothnessStraddle
open UALBF.QPN.SecondLargest

def thirdLargest29Primes : List Nat :=
  [3, 5, 7, 11, 13, 17, 19, 23]

theorem thirdLargest29Pool_ok : checkOddPrimePool 29 thirdLargest29Primes = true := rfl

theorem thirdLargest29DFS_ok :
    checkMultiPrimeBound 2 67 12672 6499 true thirdLargest29Primes 0 BTree.empty = true := rfl

end UALBF.QPN.SecondLargest.ThirdLargest29Cert
