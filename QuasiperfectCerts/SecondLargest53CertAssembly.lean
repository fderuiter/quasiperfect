import Quasiperfect.Kernel.SecondLargestCore
import QuasiperfectCerts.SecondLargest53CertShard0
import QuasiperfectCerts.SecondLargest53CertShard1
import QuasiperfectCerts.SecondLargest53CertShard2
import QuasiperfectCerts.SecondLargest53CertShard3
import QuasiperfectCerts.SecondLargest53CertShard4
import QuasiperfectCerts.SecondLargest53CertShard5
import QuasiperfectCerts.SecondLargest53CertShard6
import QuasiperfectCerts.SecondLargest53CertShard7
import QuasiperfectCerts.SecondLargest53CertShard8
import QuasiperfectCerts.SecondLargest53CertShard9
import QuasiperfectCerts.SecondLargest53CertShard10
import QuasiperfectCerts.SecondLargest53CertShard11
import QuasiperfectCerts.SecondLargest53CertShard12
/-! Pure-kernel assembly for the 13 prefix-sharded second-largest prime factor certificates
    establishing `P_2^+(N) ≥ 53` for every quasiperfect number `N`.
    Zero Mathlib imports; skeleton and pool completeness verified strictly by `rfl`. -/

namespace UALBF.QPN.SecondLargest.SecondLargest53Cert

open UALBF.QPN.SmoothnessStraddle
open UALBF.QPN.SecondLargest

def secondLargest53Primes : List Nat :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

def secondLargest53Specs : List SmoothnessShardSpec := [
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
  ⟨12, shard12State⟩
]

noncomputable def secondLargest53ShardCerts : Nat → BTree SecondLargestSubsetCert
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
  | _ => BTree.empty

theorem secondLargest53Pool_ok : checkOddPrimePool 53 secondLargest53Primes = true := rfl

theorem secondLargest53Skel_ok :
    checkSecondLargestSkeleton 97 192 97 secondLargest53Primes 4 secondLargest53Specs = true := rfl

theorem secondLargest53Shards_ok :
    ∀ sp ∈ secondLargest53Specs,
      checkSecondLargestShard 97 192 97 14 sp.state (secondLargest53ShardCerts sp.shardId) = true := by
  intro sp hsp
  dsimp only [secondLargest53Specs] at hsp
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
  cases hsp

end UALBF.QPN.SecondLargest.SecondLargest53Cert
