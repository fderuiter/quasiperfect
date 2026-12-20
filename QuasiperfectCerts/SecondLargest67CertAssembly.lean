import Quasiperfect.Kernel.SecondLargestCore
import QuasiperfectCerts.SecondLargest67CertShard0
import QuasiperfectCerts.SecondLargest67CertShard1
import QuasiperfectCerts.SecondLargest67CertShard2
import QuasiperfectCerts.SecondLargest67CertShard3
import QuasiperfectCerts.SecondLargest67CertShard4
import QuasiperfectCerts.SecondLargest67CertShard5
import QuasiperfectCerts.SecondLargest67CertShard6
import QuasiperfectCerts.SecondLargest67CertShard7
import QuasiperfectCerts.SecondLargest67CertShard8
import QuasiperfectCerts.SecondLargest67CertShard9
import QuasiperfectCerts.SecondLargest67CertShard10
import QuasiperfectCerts.SecondLargest67CertShard11
import QuasiperfectCerts.SecondLargest67CertShard12
import QuasiperfectCerts.SecondLargest67CertShard13
import QuasiperfectCerts.SecondLargest67CertShard14
import QuasiperfectCerts.SecondLargest67CertShard15
import QuasiperfectCerts.SecondLargest67CertShard16
import QuasiperfectCerts.SecondLargest67CertShard17
import QuasiperfectCerts.SecondLargest67CertShard18
import QuasiperfectCerts.SecondLargest67CertShard19
import QuasiperfectCerts.SecondLargest67CertShard20
import QuasiperfectCerts.SecondLargest67CertShard21
import QuasiperfectCerts.SecondLargest67CertShard22
import QuasiperfectCerts.SecondLargest67CertShard23
import QuasiperfectCerts.SecondLargest67CertShard24
import QuasiperfectCerts.SecondLargest67CertShard25
import QuasiperfectCerts.SecondLargest67CertShard26
import QuasiperfectCerts.SecondLargest67CertShard27
import QuasiperfectCerts.SecondLargest67CertShard28
import QuasiperfectCerts.SecondLargest67CertShard29
import QuasiperfectCerts.SecondLargest67CertShard30
import QuasiperfectCerts.SecondLargest67CertShard31
import QuasiperfectCerts.SecondLargest67CertShard32
import QuasiperfectCerts.SecondLargest67CertShard33
import QuasiperfectCerts.SecondLargest67CertShard34
import QuasiperfectCerts.SecondLargest67CertShard35
import QuasiperfectCerts.SecondLargest67CertShard36
import QuasiperfectCerts.SecondLargest67CertShard37
import QuasiperfectCerts.SecondLargest67CertShard38
import QuasiperfectCerts.SecondLargest67CertShard39
import QuasiperfectCerts.SecondLargest67CertShard40
import QuasiperfectCerts.SecondLargest67CertShard41
import QuasiperfectCerts.SecondLargest67CertShard42
import QuasiperfectCerts.SecondLargest67CertShard43
/-! Pure-kernel assembly for the 44 prefix-sharded second-largest prime factor certificates
    establishing `P_2^+(N) ≥ 67` for every quasiperfect number `N`.
    Zero Mathlib imports; skeleton and pool completeness verified strictly by `rfl`. -/

namespace UALBF.QPN.SecondLargest.SecondLargest67Cert

open UALBF.QPN.SmoothnessStraddle
open UALBF.QPN.SecondLargest

def secondLargest67Primes : List Nat :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]

def secondLargest67Specs : List SmoothnessShardSpec := [
  ⟨0, shard0State⟩,
  ⟨1, shard1State⟩,
  ⟨2, shard2State⟩,
  ⟨3, shard3State⟩,
  ⟨4, shard4State⟩,
  ⟨5, shard5State⟩,
  ⟨6, shard6State⟩,
  ⟨7, shard7State⟩,
  ⟨8, shard8State⟩,
  ⟨9, shard9State⟩,
  ⟨10, shard10State⟩,
  ⟨11, shard11State⟩,
  ⟨12, shard12State⟩,
  ⟨13, shard13State⟩,
  ⟨14, shard14State⟩,
  ⟨15, shard15State⟩,
  ⟨16, shard16State⟩,
  ⟨17, shard17State⟩,
  ⟨18, shard18State⟩,
  ⟨19, shard19State⟩,
  ⟨20, shard20State⟩,
  ⟨21, shard21State⟩,
  ⟨22, shard22State⟩,
  ⟨23, shard23State⟩,
  ⟨24, shard24State⟩,
  ⟨25, shard25State⟩,
  ⟨26, shard26State⟩,
  ⟨27, shard27State⟩,
  ⟨28, shard28State⟩,
  ⟨29, shard29State⟩,
  ⟨30, shard30State⟩,
  ⟨31, shard31State⟩,
  ⟨32, shard32State⟩,
  ⟨33, shard33State⟩,
  ⟨34, shard34State⟩,
  ⟨35, shard35State⟩,
  ⟨36, shard36State⟩,
  ⟨37, shard37State⟩,
  ⟨38, shard38State⟩,
  ⟨39, shard39State⟩,
  ⟨40, shard40State⟩,
  ⟨41, shard41State⟩,
  ⟨42, shard42State⟩,
  ⟨43, shard43State⟩
]

noncomputable def secondLargest67ShardCerts : Nat → BTree SecondLargestSubsetCert
  | 0 => shard0Certs
  | 1 => shard1Certs
  | 2 => shard2Certs
  | 3 => shard3Certs
  | 4 => shard4Certs
  | 5 => shard5Certs
  | 6 => shard6Certs
  | 7 => shard7Certs
  | 8 => shard8Certs
  | 9 => shard9Certs
  | 10 => shard10Certs
  | 11 => shard11Certs
  | 12 => shard12Certs
  | 13 => shard13Certs
  | 14 => shard14Certs
  | 15 => shard15Certs
  | 16 => shard16Certs
  | 17 => shard17Certs
  | 18 => shard18Certs
  | 19 => shard19Certs
  | 20 => shard20Certs
  | 21 => shard21Certs
  | 22 => shard22Certs
  | 23 => shard23Certs
  | 24 => shard24Certs
  | 25 => shard25Certs
  | 26 => shard26Certs
  | 27 => shard27Certs
  | 28 => shard28Certs
  | 29 => shard29Certs
  | 30 => shard30Certs
  | 31 => shard31Certs
  | 32 => shard32Certs
  | 33 => shard33Certs
  | 34 => shard34Certs
  | 35 => shard35Certs
  | 36 => shard36Certs
  | 37 => shard37Certs
  | 38 => shard38Certs
  | 39 => shard39Certs
  | 40 => shard40Certs
  | 41 => shard41Certs
  | 42 => shard42Certs
  | 43 => shard43Certs
  | _ => BTree.empty

theorem secondLargest67Pool_ok : checkOddPrimePool 67 secondLargest67Primes = true := rfl

theorem secondLargest67Skel_ok :
    checkSecondLargestSkeleton 97 192 97 secondLargest67Primes 6 secondLargest67Specs = true := rfl

theorem secondLargest67Shards_ok :
    ∀ sp ∈ secondLargest67Specs,
      checkSecondLargestShard 97 192 97 18 sp.state (secondLargest67ShardCerts sp.shardId) = true := by
  intro sp hsp
  dsimp only [secondLargest67Specs] at hsp
  cases hsp with
  | head => exact shard0_ok
  | tail _ hsp =>
  cases hsp with
  | head => exact shard1_ok
  | tail _ hsp =>
  cases hsp with
  | head => exact shard2_ok
  | tail _ hsp =>
  cases hsp with
  | head => exact shard3_ok
  | tail _ hsp =>
  cases hsp with
  | head => exact shard4_ok
  | tail _ hsp =>
  cases hsp with
  | head => exact shard5_ok
  | tail _ hsp =>
  cases hsp with
  | head => exact shard6_ok
  | tail _ hsp =>
  cases hsp with
  | head => exact shard7_ok
  | tail _ hsp =>
  cases hsp with
  | head => exact shard8_ok
  | tail _ hsp =>
  cases hsp with
  | head => exact shard9_ok
  | tail _ hsp =>
  cases hsp with
  | head => exact shard10_ok
  | tail _ hsp =>
  cases hsp with
  | head => exact shard11_ok
  | tail _ hsp =>
  cases hsp with
  | head => exact shard12_ok
  | tail _ hsp =>
  cases hsp with
  | head => exact shard13_ok
  | tail _ hsp =>
  cases hsp with
  | head => exact shard14_ok
  | tail _ hsp =>
  cases hsp with
  | head => exact shard15_ok
  | tail _ hsp =>
  cases hsp with
  | head => exact shard16_ok
  | tail _ hsp =>
  cases hsp with
  | head => exact shard17_ok
  | tail _ hsp =>
  cases hsp with
  | head => exact shard18_ok
  | tail _ hsp =>
  cases hsp with
  | head => exact shard19_ok
  | tail _ hsp =>
  cases hsp with
  | head => exact shard20_ok
  | tail _ hsp =>
  cases hsp with
  | head => exact shard21_ok
  | tail _ hsp =>
  cases hsp with
  | head => exact shard22_ok
  | tail _ hsp =>
  cases hsp with
  | head => exact shard23_ok
  | tail _ hsp =>
  cases hsp with
  | head => exact shard24_ok
  | tail _ hsp =>
  cases hsp with
  | head => exact shard25_ok
  | tail _ hsp =>
  cases hsp with
  | head => exact shard26_ok
  | tail _ hsp =>
  cases hsp with
  | head => exact shard27_ok
  | tail _ hsp =>
  cases hsp with
  | head => exact shard28_ok
  | tail _ hsp =>
  cases hsp with
  | head => exact shard29_ok
  | tail _ hsp =>
  cases hsp with
  | head => exact shard30_ok
  | tail _ hsp =>
  cases hsp with
  | head => exact shard31_ok
  | tail _ hsp =>
  cases hsp with
  | head => exact shard32_ok
  | tail _ hsp =>
  cases hsp with
  | head => exact shard33_ok
  | tail _ hsp =>
  cases hsp with
  | head => exact shard34_ok
  | tail _ hsp =>
  cases hsp with
  | head => exact shard35_ok
  | tail _ hsp =>
  cases hsp with
  | head => exact shard36_ok
  | tail _ hsp =>
  cases hsp with
  | head => exact shard37_ok
  | tail _ hsp =>
  cases hsp with
  | head => exact shard38_ok
  | tail _ hsp =>
  cases hsp with
  | head => exact shard39_ok
  | tail _ hsp =>
  cases hsp with
  | head => exact shard40_ok
  | tail _ hsp =>
  cases hsp with
  | head => exact shard41_ok
  | tail _ hsp =>
  cases hsp with
  | head => exact shard42_ok
  | tail _ hsp =>
  cases hsp with
  | head => exact shard43_ok
  | tail _ hsp =>
  cases hsp

end UALBF.QPN.SecondLargest.SecondLargest67Cert
