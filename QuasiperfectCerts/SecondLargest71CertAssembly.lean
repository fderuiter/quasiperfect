import Quasiperfect.Kernel.SecondLargestCore
import QuasiperfectCerts.SecondLargest71CertShard0
import QuasiperfectCerts.SecondLargest71CertShard1
import QuasiperfectCerts.SecondLargest71CertShard2
import QuasiperfectCerts.SecondLargest71CertShard3
import QuasiperfectCerts.SecondLargest71CertShard4
import QuasiperfectCerts.SecondLargest71CertShard5
import QuasiperfectCerts.SecondLargest71CertShard6
import QuasiperfectCerts.SecondLargest71CertShard7
import QuasiperfectCerts.SecondLargest71CertShard8
import QuasiperfectCerts.SecondLargest71CertShard9
import QuasiperfectCerts.SecondLargest71CertShard10
import QuasiperfectCerts.SecondLargest71CertShard11
import QuasiperfectCerts.SecondLargest71CertShard12
import QuasiperfectCerts.SecondLargest71CertShard13
import QuasiperfectCerts.SecondLargest71CertShard14
import QuasiperfectCerts.SecondLargest71CertShard15
import QuasiperfectCerts.SecondLargest71CertShard16
import QuasiperfectCerts.SecondLargest71CertShard17
import QuasiperfectCerts.SecondLargest71CertShard18
import QuasiperfectCerts.SecondLargest71CertShard19
import QuasiperfectCerts.SecondLargest71CertShard20
import QuasiperfectCerts.SecondLargest71CertShard21
import QuasiperfectCerts.SecondLargest71CertShard22
import QuasiperfectCerts.SecondLargest71CertShard23
import QuasiperfectCerts.SecondLargest71CertShard24
import QuasiperfectCerts.SecondLargest71CertShard25
import QuasiperfectCerts.SecondLargest71CertShard26
import QuasiperfectCerts.SecondLargest71CertShard27
import QuasiperfectCerts.SecondLargest71CertShard28
import QuasiperfectCerts.SecondLargest71CertShard29
import QuasiperfectCerts.SecondLargest71CertShard30
import QuasiperfectCerts.SecondLargest71CertShard31
import QuasiperfectCerts.SecondLargest71CertShard32
import QuasiperfectCerts.SecondLargest71CertShard33
import QuasiperfectCerts.SecondLargest71CertShard34
import QuasiperfectCerts.SecondLargest71CertShard35
import QuasiperfectCerts.SecondLargest71CertShard36
import QuasiperfectCerts.SecondLargest71CertShard37
import QuasiperfectCerts.SecondLargest71CertShard38
import QuasiperfectCerts.SecondLargest71CertShard39
import QuasiperfectCerts.SecondLargest71CertShard40
import QuasiperfectCerts.SecondLargest71CertShard41
import QuasiperfectCerts.SecondLargest71CertShard42
import QuasiperfectCerts.SecondLargest71CertShard43
import QuasiperfectCerts.SecondLargest71CertShard44
import QuasiperfectCerts.SecondLargest71CertShard45
import QuasiperfectCerts.SecondLargest71CertShard46
import QuasiperfectCerts.SecondLargest71CertShard47
import QuasiperfectCerts.SecondLargest71CertShard48
import QuasiperfectCerts.SecondLargest71CertShard49
import QuasiperfectCerts.SecondLargest71CertShard50
import QuasiperfectCerts.SecondLargest71CertShard51
import QuasiperfectCerts.SecondLargest71CertShard52
import QuasiperfectCerts.SecondLargest71CertShard53
import QuasiperfectCerts.SecondLargest71CertShard54
import QuasiperfectCerts.SecondLargest71CertShard55
import QuasiperfectCerts.SecondLargest71CertShard56
import QuasiperfectCerts.SecondLargest71CertShard57
import QuasiperfectCerts.SecondLargest71CertShard58
import QuasiperfectCerts.SecondLargest71CertShard59
import QuasiperfectCerts.SecondLargest71CertShard60
import QuasiperfectCerts.SecondLargest71CertShard61
import QuasiperfectCerts.SecondLargest71CertShard62
import QuasiperfectCerts.SecondLargest71CertShard63
import QuasiperfectCerts.SecondLargest71CertShard64
import QuasiperfectCerts.SecondLargest71CertShard65
import QuasiperfectCerts.SecondLargest71CertShard66
/-! Pure-kernel assembly for the 67 prefix-sharded second-largest prime factor certificates
    establishing `P_2^+(N) ≥ 71` for every quasiperfect number `N` (using `P_1 ≥ 103`, floor `204 / 103`).
    Zero Mathlib imports; skeleton and pool completeness verified strictly by `rfl`. -/

namespace UALBF.QPN.SecondLargest.SecondLargest71Cert

open UALBF.QPN.SmoothnessStraddle
open UALBF.QPN.SecondLargest

def secondLargest71Primes : List Nat :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67]

def secondLargest71Specs : List SmoothnessShardSpec := [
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
  ⟨43, shard43State⟩,
  ⟨44, shard44State⟩,
  ⟨45, shard45State⟩,
  ⟨46, shard46State⟩,
  ⟨47, shard47State⟩,
  ⟨48, shard48State⟩,
  ⟨49, shard49State⟩,
  ⟨50, shard50State⟩,
  ⟨51, shard51State⟩,
  ⟨52, shard52State⟩,
  ⟨53, shard53State⟩,
  ⟨54, shard54State⟩,
  ⟨55, shard55State⟩,
  ⟨56, shard56State⟩,
  ⟨57, shard57State⟩,
  ⟨58, shard58State⟩,
  ⟨59, shard59State⟩,
  ⟨60, shard60State⟩,
  ⟨61, shard61State⟩,
  ⟨62, shard62State⟩,
  ⟨63, shard63State⟩,
  ⟨64, shard64State⟩,
  ⟨65, shard65State⟩,
  ⟨66, shard66State⟩
]

noncomputable def secondLargest71ShardCerts : Nat → BTree SecondLargestSubsetCert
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
  | 44 => shard44Certs
  | 45 => shard45Certs
  | 46 => shard46Certs
  | 47 => shard47Certs
  | 48 => shard48Certs
  | 49 => shard49Certs
  | 50 => shard50Certs
  | 51 => shard51Certs
  | 52 => shard52Certs
  | 53 => shard53Certs
  | 54 => shard54Certs
  | 55 => shard55Certs
  | 56 => shard56Certs
  | 57 => shard57Certs
  | 58 => shard58Certs
  | 59 => shard59Certs
  | 60 => shard60Certs
  | 61 => shard61Certs
  | 62 => shard62Certs
  | 63 => shard63Certs
  | 64 => shard64Certs
  | 65 => shard65Certs
  | 66 => shard66Certs
  | _ => BTree.empty

theorem secondLargest71Pool_ok : checkOddPrimePool 71 secondLargest71Primes = true := rfl

theorem secondLargest71Skel_ok :
    checkSecondLargestSkeleton 103 204 103 secondLargest71Primes 7 secondLargest71Specs = true := rfl

theorem secondLargest71Shards_ok :
    ∀ sp ∈ secondLargest71Specs,
      checkSecondLargestShard 103 204 103 13 sp.state (secondLargest71ShardCerts sp.shardId) = true := by
  intro sp hsp
  dsimp only [secondLargest71Specs] at hsp
  cases hsp with | head => exact shard0_ok | tail _ hsp =>
  cases hsp with | head => exact shard1_ok | tail _ hsp =>
  cases hsp with | head => exact shard2_ok | tail _ hsp =>
  cases hsp with | head => exact shard3_ok | tail _ hsp =>
  cases hsp with | head => exact shard4_ok | tail _ hsp =>
  cases hsp with | head => exact shard5_ok | tail _ hsp =>
  cases hsp with | head => exact shard6_ok | tail _ hsp =>
  cases hsp with | head => exact shard7_ok | tail _ hsp =>
  cases hsp with | head => exact shard8_ok | tail _ hsp =>
  cases hsp with | head => exact shard9_ok | tail _ hsp =>
  cases hsp with | head => exact shard10_ok | tail _ hsp =>
  cases hsp with | head => exact shard11_ok | tail _ hsp =>
  cases hsp with | head => exact shard12_ok | tail _ hsp =>
  cases hsp with | head => exact shard13_ok | tail _ hsp =>
  cases hsp with | head => exact shard14_ok | tail _ hsp =>
  cases hsp with | head => exact shard15_ok | tail _ hsp =>
  cases hsp with | head => exact shard16_ok | tail _ hsp =>
  cases hsp with | head => exact shard17_ok | tail _ hsp =>
  cases hsp with | head => exact shard18_ok | tail _ hsp =>
  cases hsp with | head => exact shard19_ok | tail _ hsp =>
  cases hsp with | head => exact shard20_ok | tail _ hsp =>
  cases hsp with | head => exact shard21_ok | tail _ hsp =>
  cases hsp with | head => exact shard22_ok | tail _ hsp =>
  cases hsp with | head => exact shard23_ok | tail _ hsp =>
  cases hsp with | head => exact shard24_ok | tail _ hsp =>
  cases hsp with | head => exact shard25_ok | tail _ hsp =>
  cases hsp with | head => exact shard26_ok | tail _ hsp =>
  cases hsp with | head => exact shard27_ok | tail _ hsp =>
  cases hsp with | head => exact shard28_ok | tail _ hsp =>
  cases hsp with | head => exact shard29_ok | tail _ hsp =>
  cases hsp with | head => exact shard30_ok | tail _ hsp =>
  cases hsp with | head => exact shard31_ok | tail _ hsp =>
  cases hsp with | head => exact shard32_ok | tail _ hsp =>
  cases hsp with | head => exact shard33_ok | tail _ hsp =>
  cases hsp with | head => exact shard34_ok | tail _ hsp =>
  cases hsp with | head => exact shard35_ok | tail _ hsp =>
  cases hsp with | head => exact shard36_ok | tail _ hsp =>
  cases hsp with | head => exact shard37_ok | tail _ hsp =>
  cases hsp with | head => exact shard38_ok | tail _ hsp =>
  cases hsp with | head => exact shard39_ok | tail _ hsp =>
  cases hsp with | head => exact shard40_ok | tail _ hsp =>
  cases hsp with | head => exact shard41_ok | tail _ hsp =>
  cases hsp with | head => exact shard42_ok | tail _ hsp =>
  cases hsp with | head => exact shard43_ok | tail _ hsp =>
  cases hsp with | head => exact shard44_ok | tail _ hsp =>
  cases hsp with | head => exact shard45_ok | tail _ hsp =>
  cases hsp with | head => exact shard46_ok | tail _ hsp =>
  cases hsp with | head => exact shard47_ok | tail _ hsp =>
  cases hsp with | head => exact shard48_ok | tail _ hsp =>
  cases hsp with | head => exact shard49_ok | tail _ hsp =>
  cases hsp with | head => exact shard50_ok | tail _ hsp =>
  cases hsp with | head => exact shard51_ok | tail _ hsp =>
  cases hsp with | head => exact shard52_ok | tail _ hsp =>
  cases hsp with | head => exact shard53_ok | tail _ hsp =>
  cases hsp with | head => exact shard54_ok | tail _ hsp =>
  cases hsp with | head => exact shard55_ok | tail _ hsp =>
  cases hsp with | head => exact shard56_ok | tail _ hsp =>
  cases hsp with | head => exact shard57_ok | tail _ hsp =>
  cases hsp with | head => exact shard58_ok | tail _ hsp =>
  cases hsp with | head => exact shard59_ok | tail _ hsp =>
  cases hsp with | head => exact shard60_ok | tail _ hsp =>
  cases hsp with | head => exact shard61_ok | tail _ hsp =>
  cases hsp with | head => exact shard62_ok | tail _ hsp =>
  cases hsp with | head => exact shard63_ok | tail _ hsp =>
  cases hsp with | head => exact shard64_ok | tail _ hsp =>
  cases hsp with | head => exact shard65_ok | tail _ hsp =>
  cases hsp with | head => exact shard66_ok | tail _ hsp =>
  cases hsp

end UALBF.QPN.SecondLargest.SecondLargest71Cert
