import Quasiperfect.Kernel.SigmaSmoothness139Core
import QuasiperfectCerts.SigmaSmoothness139CertShard0
import QuasiperfectCerts.SigmaSmoothness139CertShard1
import QuasiperfectCerts.SigmaSmoothness139CertShard2
import QuasiperfectCerts.SigmaSmoothness139CertShard3
import QuasiperfectCerts.SigmaSmoothness139CertShard4
import QuasiperfectCerts.SigmaSmoothness139CertShard5
import QuasiperfectCerts.SigmaSmoothness139CertShard6
import QuasiperfectCerts.SigmaSmoothness139CertShard7
import QuasiperfectCerts.SigmaSmoothness139CertShard8
import QuasiperfectCerts.SigmaSmoothness139CertShard9
import QuasiperfectCerts.SigmaSmoothness139CertShard10
import QuasiperfectCerts.SigmaSmoothness139CertShard11
import QuasiperfectCerts.SigmaSmoothness139CertShard12
import QuasiperfectCerts.SigmaSmoothness139CertShard13
import QuasiperfectCerts.SigmaSmoothness139CertShard14
import QuasiperfectCerts.SigmaSmoothness139CertShard15
import QuasiperfectCerts.SigmaSmoothness139CertShard16
import QuasiperfectCerts.SigmaSmoothness139CertShard17
import QuasiperfectCerts.SigmaSmoothness139CertShard18
import QuasiperfectCerts.SigmaSmoothness139CertShard19
import QuasiperfectCerts.SigmaSmoothness139CertShard20
import QuasiperfectCerts.SigmaSmoothness139CertShard21
import QuasiperfectCerts.SigmaSmoothness139CertShard22
import QuasiperfectCerts.SigmaSmoothness139CertShard23
import QuasiperfectCerts.SigmaSmoothness139CertShard24
import QuasiperfectCerts.SigmaSmoothness139CertShard25
import QuasiperfectCerts.SigmaSmoothness139CertShard26
import QuasiperfectCerts.SigmaSmoothness139CertShard27
import QuasiperfectCerts.SigmaSmoothness139CertShard28
import QuasiperfectCerts.SigmaSmoothness139CertShard29
import QuasiperfectCerts.SigmaSmoothness139CertShard30
import QuasiperfectCerts.SigmaSmoothness139CertShard31
/-! Pure-kernel assembly of the 32 sharded smoothness-exclusion certificates
    covering all 32,768 odd integers `3 ≤ p < 65539` (including all 6,542 odd
    primes `p ≤ 65538`). Zero Mathlib imports; zero `sorry`; zero `native_decide`. -/

namespace UALBF.QPN.SigmaSmoothness139

private theorem checkOddTree_step (lo d : Nat)
    (h1 : checkOddTree lo d = true)
    (h2 : checkOddTree (Nat.add lo (Nat.shiftLeft 1 (Nat.add d 1))) d = true) :
    checkOddTree lo (d + 1) = true := by
  unfold checkOddTree
  rw [h1, h2]
  rfl

private theorem tree11_0_ok : checkOddTree 3 11 = true :=
  checkOddTree_step 3 10 shard0_ok shard1_ok
private theorem tree11_1_ok : checkOddTree 4099 11 = true :=
  checkOddTree_step 4099 10 shard2_ok shard3_ok
private theorem tree11_2_ok : checkOddTree 8195 11 = true :=
  checkOddTree_step 8195 10 shard4_ok shard5_ok
private theorem tree11_3_ok : checkOddTree 12291 11 = true :=
  checkOddTree_step 12291 10 shard6_ok shard7_ok
private theorem tree11_4_ok : checkOddTree 16387 11 = true :=
  checkOddTree_step 16387 10 shard8_ok shard9_ok
private theorem tree11_5_ok : checkOddTree 20483 11 = true :=
  checkOddTree_step 20483 10 shard10_ok shard11_ok
private theorem tree11_6_ok : checkOddTree 24579 11 = true :=
  checkOddTree_step 24579 10 shard12_ok shard13_ok
private theorem tree11_7_ok : checkOddTree 28675 11 = true :=
  checkOddTree_step 28675 10 shard14_ok shard15_ok
private theorem tree11_8_ok : checkOddTree 32771 11 = true :=
  checkOddTree_step 32771 10 shard16_ok shard17_ok
private theorem tree11_9_ok : checkOddTree 36867 11 = true :=
  checkOddTree_step 36867 10 shard18_ok shard19_ok
private theorem tree11_10_ok : checkOddTree 40963 11 = true :=
  checkOddTree_step 40963 10 shard20_ok shard21_ok
private theorem tree11_11_ok : checkOddTree 45059 11 = true :=
  checkOddTree_step 45059 10 shard22_ok shard23_ok
private theorem tree11_12_ok : checkOddTree 49155 11 = true :=
  checkOddTree_step 49155 10 shard24_ok shard25_ok
private theorem tree11_13_ok : checkOddTree 53251 11 = true :=
  checkOddTree_step 53251 10 shard26_ok shard27_ok
private theorem tree11_14_ok : checkOddTree 57347 11 = true :=
  checkOddTree_step 57347 10 shard28_ok shard29_ok
private theorem tree11_15_ok : checkOddTree 61443 11 = true :=
  checkOddTree_step 61443 10 shard30_ok shard31_ok

private theorem tree12_0_ok : checkOddTree 3 12 = true :=
  checkOddTree_step 3 11 tree11_0_ok tree11_1_ok
private theorem tree12_1_ok : checkOddTree 8195 12 = true :=
  checkOddTree_step 8195 11 tree11_2_ok tree11_3_ok
private theorem tree12_2_ok : checkOddTree 16387 12 = true :=
  checkOddTree_step 16387 11 tree11_4_ok tree11_5_ok
private theorem tree12_3_ok : checkOddTree 24579 12 = true :=
  checkOddTree_step 24579 11 tree11_6_ok tree11_7_ok
private theorem tree12_4_ok : checkOddTree 32771 12 = true :=
  checkOddTree_step 32771 11 tree11_8_ok tree11_9_ok
private theorem tree12_5_ok : checkOddTree 40963 12 = true :=
  checkOddTree_step 40963 11 tree11_10_ok tree11_11_ok
private theorem tree12_6_ok : checkOddTree 49155 12 = true :=
  checkOddTree_step 49155 11 tree11_12_ok tree11_13_ok
private theorem tree12_7_ok : checkOddTree 57347 12 = true :=
  checkOddTree_step 57347 11 tree11_14_ok tree11_15_ok

private theorem tree13_0_ok : checkOddTree 3 13 = true :=
  checkOddTree_step 3 12 tree12_0_ok tree12_1_ok
private theorem tree13_1_ok : checkOddTree 16387 13 = true :=
  checkOddTree_step 16387 12 tree12_2_ok tree12_3_ok
private theorem tree13_2_ok : checkOddTree 32771 13 = true :=
  checkOddTree_step 32771 12 tree12_4_ok tree12_5_ok
private theorem tree13_3_ok : checkOddTree 49155 13 = true :=
  checkOddTree_step 49155 12 tree12_6_ok tree12_7_ok

private theorem tree14_0_ok : checkOddTree 3 14 = true :=
  checkOddTree_step 3 13 tree13_0_ok tree13_1_ok
private theorem tree14_1_ok : checkOddTree 32771 14 = true :=
  checkOddTree_step 32771 13 tree13_2_ok tree13_3_ok

/-- Pure-kernel certificate covering all 32,768 odd integers in `[3, 65539)`. -/
theorem allOddRange_ok : checkOddTree 3 (14 + 1) = true :=
  checkOddTree_step 3 14 tree14_0_ok tree14_1_ok

end UALBF.QPN.SigmaSmoothness139
