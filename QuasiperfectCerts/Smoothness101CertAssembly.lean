import Quasiperfect.Kernel.SmoothnessIncrementalCore
import QuasiperfectCerts.Smoothness101CertShard0
import QuasiperfectCerts.Smoothness101CertShard1
import QuasiperfectCerts.Smoothness101CertShard2
import QuasiperfectCerts.Smoothness101CertShard3
import QuasiperfectCerts.Smoothness101CertShard4
import QuasiperfectCerts.Smoothness101CertShard5
import QuasiperfectCerts.Smoothness101CertShard6
import QuasiperfectCerts.Smoothness101CertShard7
import QuasiperfectCerts.Smoothness101CertShard8
import QuasiperfectCerts.Smoothness101CertShard9
import QuasiperfectCerts.Smoothness101CertShard10
import QuasiperfectCerts.Smoothness101CertShard11
import QuasiperfectCerts.Smoothness101CertShard12
import QuasiperfectCerts.Smoothness101CertShard13
import QuasiperfectCerts.Smoothness101CertShard14
import QuasiperfectCerts.Smoothness101CertShard15
import QuasiperfectCerts.Smoothness101CertShard16
import QuasiperfectCerts.Smoothness101CertShard17
import QuasiperfectCerts.Smoothness101CertShard18
import QuasiperfectCerts.Smoothness101CertShard19
import QuasiperfectCerts.Smoothness101CertShard20
import QuasiperfectCerts.Smoothness101CertShard21
import QuasiperfectCerts.Smoothness101CertShard22
import QuasiperfectCerts.Smoothness101CertShard23
import QuasiperfectCerts.Smoothness101CertShard24
import QuasiperfectCerts.Smoothness101CertShard25
import QuasiperfectCerts.Smoothness101CertShard26
import QuasiperfectCerts.Smoothness101CertShard27
import QuasiperfectCerts.Smoothness101CertShard28
import QuasiperfectCerts.Smoothness101CertShard29
import QuasiperfectCerts.Smoothness101CertShard30
import QuasiperfectCerts.Smoothness101CertShard31
import QuasiperfectCerts.Smoothness101CertShard32
import QuasiperfectCerts.Smoothness101CertShard33
import QuasiperfectCerts.Smoothness101CertShard34
import QuasiperfectCerts.Smoothness101CertShard35
import QuasiperfectCerts.Smoothness101CertShard36
import QuasiperfectCerts.Smoothness101CertShard37
import QuasiperfectCerts.Smoothness101CertShard38
import QuasiperfectCerts.Smoothness101CertShard39
import QuasiperfectCerts.Smoothness101CertShard40
import QuasiperfectCerts.Smoothness101CertShard41
import QuasiperfectCerts.Smoothness101CertShard42
import QuasiperfectCerts.Smoothness101CertShard43
import QuasiperfectCerts.Smoothness101CertShard44
import QuasiperfectCerts.Smoothness101CertShard45
import QuasiperfectCerts.Smoothness101CertShard46
import QuasiperfectCerts.Smoothness101CertShard47
import QuasiperfectCerts.Smoothness101CertShard48
import QuasiperfectCerts.Smoothness101CertShard49
import QuasiperfectCerts.Smoothness101CertShard50
import QuasiperfectCerts.Smoothness101CertShard51
import QuasiperfectCerts.Smoothness101CertShard52
import QuasiperfectCerts.Smoothness101CertShard53
import QuasiperfectCerts.Smoothness101CertShard54
import QuasiperfectCerts.Smoothness101CertShard55
import QuasiperfectCerts.Smoothness101CertShard56
import QuasiperfectCerts.Smoothness101CertShard57
import QuasiperfectCerts.Smoothness101CertShard58
import QuasiperfectCerts.Smoothness101CertShard59
import QuasiperfectCerts.Smoothness101CertShard60
import QuasiperfectCerts.Smoothness101CertShard61
import QuasiperfectCerts.Smoothness101CertShard62
import QuasiperfectCerts.Smoothness101CertShard63
import QuasiperfectCerts.Smoothness101CertShard64
import QuasiperfectCerts.Smoothness101CertShard65
import QuasiperfectCerts.Smoothness101CertShard66
import QuasiperfectCerts.Smoothness101CertShard67
import QuasiperfectCerts.Smoothness101CertShard68
import QuasiperfectCerts.Smoothness101CertShard69
import QuasiperfectCerts.Smoothness101CertShard70
import QuasiperfectCerts.Smoothness101CertShard71
import QuasiperfectCerts.Smoothness101CertShard72
import QuasiperfectCerts.Smoothness101CertShard73
import QuasiperfectCerts.Smoothness101CertShard74
import QuasiperfectCerts.Smoothness101CertShard75
import QuasiperfectCerts.Smoothness101CertShard76
import QuasiperfectCerts.Smoothness101CertShard77
/-! Pure-kernel assembly for the 78 prefix-sharded incremental fixed-max-prime
    certificates refuting `P^+(N) = 97` (given `P^+(N) >= 97` and `P_2^+(N) >= 67`)
    to establish `P^+(N) >= 101` for every quasiperfect number `N`.
    Zero Mathlib imports; skeleton, pool, and composite gap verified strictly by `rfl`. -/

namespace UALBF.QPN.SmoothnessStraddle.Smoothness101Cert

open UALBF.QPN.SmoothnessStraddle

def smoothness101Primes : List Nat :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89]

def smoothness101Specs : List SmoothnessShardSpec := [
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
  ⟨66, shard66State⟩,
  ⟨67, shard67State⟩,
  ⟨68, shard68State⟩,
  ⟨69, shard69State⟩,
  ⟨70, shard70State⟩,
  ⟨71, shard71State⟩,
  ⟨72, shard72State⟩,
  ⟨73, shard73State⟩,
  ⟨74, shard74State⟩,
  ⟨75, shard75State⟩,
  ⟨76, shard76State⟩,
  ⟨77, shard77State⟩
]

noncomputable def smoothness101ShardCerts : Nat → BTree SubsetStraddleCert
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
  | 67 => shard67Certs
  | 68 => shard68Certs
  | 69 => shard69Certs
  | 70 => shard70Certs
  | 71 => shard71Certs
  | 72 => shard72Certs
  | 73 => shard73Certs
  | 74 => shard74Certs
  | 75 => shard75Certs
  | 76 => shard76Certs
  | 77 => shard77Certs
  | _ => BTree.empty

theorem smoothness101Pool_ok : checkOddPrimePool 97 smoothness101Primes = true := rfl

theorem smoothness101Gap_ok : checkNoPrimesBetween 97 101 = true := rfl

theorem smoothness101Skel_ok :
    checkFixedMaxPrimeSkeleton 97 67 smoothness101Primes 7 smoothness101Specs = true := rfl

theorem smoothness101Shards_ok :
    ∀ sp ∈ smoothness101Specs,
      checkFixedMaxPrimeShard 97 67 11 sp.state (smoothness101ShardCerts sp.shardId) = true := by
  intro sp hsp
  dsimp only [smoothness101Specs] at hsp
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
  cases hsp with | head => exact shard67_ok | tail _ hsp =>
  cases hsp with | head => exact shard68_ok | tail _ hsp =>
  cases hsp with | head => exact shard69_ok | tail _ hsp =>
  cases hsp with | head => exact shard70_ok | tail _ hsp =>
  cases hsp with | head => exact shard71_ok | tail _ hsp =>
  cases hsp with | head => exact shard72_ok | tail _ hsp =>
  cases hsp with | head => exact shard73_ok | tail _ hsp =>
  cases hsp with | head => exact shard74_ok | tail _ hsp =>
  cases hsp with | head => exact shard75_ok | tail _ hsp =>
  cases hsp with | head => exact shard76_ok | tail _ hsp =>
  cases hsp with | head => exact shard77_ok | tail _ hsp =>
  cases hsp

end UALBF.QPN.SmoothnessStraddle.Smoothness101Cert
