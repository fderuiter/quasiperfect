import Quasiperfect.Kernel.HagisCohenCore
import Quasiperfect.Constants
import QuasiperfectCerts.Coprime3Omega10CertShard0
import QuasiperfectCerts.Coprime3Omega10CertShard1
import QuasiperfectCerts.Coprime3Omega10CertShard2
import QuasiperfectCerts.Coprime3Omega10CertShard3
import QuasiperfectCerts.Coprime3Omega10CertShard4
import QuasiperfectCerts.Coprime3Omega10CertShard5
import QuasiperfectCerts.Coprime3Omega10CertShard6
import QuasiperfectCerts.Coprime3Omega10CertShard7
import QuasiperfectCerts.Coprime3Omega10CertShard8
import QuasiperfectCerts.Coprime3Omega10CertShard9
import QuasiperfectCerts.Coprime3Omega10CertShard10
import QuasiperfectCerts.Coprime3Omega10CertShard11
/-!
# Pure-Kernel Coprime-to-3 10-Factor Certificate Assembly

Combines the independently kernel-verified Mathlib-free shards
`Coprime3Omega10CertShard0`..`Coprime3Omega10CertShard11`
into 16 case certificates indexed by `(11 ∣ N, 13 ∣ N, 17 ∣ N, 19 ∣ N)`.
-/

namespace UALBF.QPN.HagisCohen.Coprime3Omega10

open UALBF.QPN.HagisCohen

private abbrev S := Cert.splitExp
private abbrev L := Cert.liftExp
private abbrev B := Cert.branchNext
private abbrev m8 := ExpWitness.mod8
private abbrev cp := ExpWitness.coprime
private abbrev ct := ExpWitness.cattaneo

private theorem verifyBranchList_cons {f : Cert → List Entry → Nat → Nat → Bool}
    {p eInit : Nat} {wits : List (Nat × ExpWitness)} {child : Cert}
    {rest : List (Nat × Nat × List (Nat × ExpWitness) × Cert)}
    {es : List Entry} {lastP T rem : Nat}
    (hhead : (Nat.blt lastP p && Nat.blt p T &&
      Nat.beq (Nat.mod eInit 2) 0 && Nat.ble 2 eInit &&
      checkEvenRange es p wits (Nat.div (Nat.sub eInit 2) 2) 2) = true)
    (hchild : f child ({ p := p, e := eInit, fixed := false } :: es) p (Nat.sub rem 1) = true)
    (hrest : verifyBranchList f rest es lastP T rem = true) :
    verifyBranchList f ((p, eInit, wits, child) :: rest) es lastP T rem = true := by
  unfold verifyBranchList
  rw [hhead, hchild, hrest]
  rfl

private theorem verifyCertWithCeiling_splitExp_ok {cn cd fuel idx eNext : Nat}
    {wits : List (Nat × ExpWitness)} {cEq cGe : Cert} {es : List Entry}
    {lastP rem : Nat} {x : Entry}
    (hget : es[idx]? = some x)
    (hhead : (!x.fixed && Nat.beq (Nat.mod x.e 2) 0 && Nat.beq (Nat.mod eNext 2) 0 &&
      Nat.blt x.e eNext &&
      checkEvenRange es x.p wits (Nat.sub (Nat.div (Nat.sub eNext x.e) 2) 1) (Nat.add x.e 2)) = true)
    (hEq : verifyCertWithCeiling cn cd fuel cEq (updateEntry idx x.e true es) lastP rem = true)
    (hGe : verifyCertWithCeiling cn cd fuel cGe (updateEntry idx eNext false es) lastP rem = true) :
    verifyCertWithCeiling cn cd (fuel + 1) (Cert.splitExp idx eNext wits cEq cGe) es lastP rem = true := by
  simp only [verifyCertWithCeiling]
  rw [hget]
  dsimp only
  rw [hhead, hEq, hGe]
  rfl

private theorem verifyCertWithCeiling_liftExp_ok {cn cd fuel idx eNext : Nat}
    {wits : List (Nat × ExpWitness)} {c : Cert} {es es' : List Entry}
    {lastP rem : Nat}
    (hlift : applyMultilinearLifts [(idx, eNext, wits)] es = some es')
    (hc : verifyCertWithCeiling cn cd fuel c es' lastP rem = true) :
    verifyCertWithCeiling cn cd (fuel + 1) (Cert.liftExp idx eNext wits c) es lastP rem = true := by
  simp only [verifyCertWithCeiling]
  rw [hlift]
  exact hc

private theorem verifyCertWithCeiling_branchNext_ok {cn cd fuel T lastP rem : Nat}
    {ps : List (Nat × Nat × List (Nat × ExpWitness) × Cert)}
    {cTail : Cert} {es : List Entry} {primes : List Nat}
    (hmap : ps.map (fun t => t.1) = primes)
    (hhead : (Nat.ble 1 rem && Nat.ble (uNumOf es) (Nat.mul 2 (uDenOf es)) &&
      Nat.blt lastP T) = true)
    (hcomp : checkCompOutside primes (Nat.sub (Nat.sub T lastP) 1) (Nat.add lastP 1) = true)
    (hps : verifyBranchList (verifyCertWithCeiling cn cd fuel) ps es lastP T rem = true)
    (htail : verifyCertWithCeiling cn cd fuel cTail es (Nat.sub T 1) rem = true) :
    verifyCertWithCeiling cn cd (fuel + 1) (Cert.branchNext ps T cTail) es lastP rem = true := by
  simp only [verifyCertWithCeiling]
  rw [hmap, hhead, hcomp, hps, htail]
  rfl

private noncomputable def skel_0_ps : List (Nat × Nat × List (Nat × ExpWitness) × Cert) :=
  [(23, 4, [(2, (cp 7))], subCert_3), (29, 14, [(2, m8), (4, m8), (6, (cp 7)), (8, (cp 13)), (10,
  m8), (12, m8)], subCert_4)]

private def skel_0_primes : List Nat :=
  [23, 29]

private theorem skel_0_ps_ok :
    verifyBranchList (verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN 18)
      skel_0_ps [{ p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }] 19 31 5 = true :=
  (verifyBranchList_cons rfl subCert_3_ok (verifyBranchList_cons rfl subCert_4_ok rfl))

noncomputable def skel_0 : Cert := B skel_0_ps 31 subCert_5

theorem skel_0_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      19 skel_0 [{ p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }] 19 5 = true :=
  verifyCertWithCeiling_branchNext_ok (primes := skel_0_primes) rfl rfl rfl skel_0_ps_ok subCert_5_ok

noncomputable def skel_1 : Cert :=
  L 3 6 [(2, m8), (4, m8)] skel_0

theorem skel_1_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      20 skel_1 [{ p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 2, fixed := false }] 19 5 = true :=
  verifyCertWithCeiling_liftExp_ok (es' := [{ p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }]) rfl skel_0_ok

noncomputable def skel_2 : Cert :=
  L 1 16 [(2, m8), (4, (cp 5)), (6, m8), (8, (cp 7)), (10, m8), (12, (ct 1093)), (14, m8)] skel_1

theorem skel_2_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      21 skel_2 [{ p := 13, e := 6, fixed := false }, { p := 11, e := 2, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 2, fixed := false }] 19 5 = true :=
  verifyCertWithCeiling_liftExp_ok (es' := [{ p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 2, fixed := false }]) rfl skel_1_ok

noncomputable def skel_3 : Cert :=
  L 0 6 [(2, m8), (4, m8)] skel_2

theorem skel_3_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      22 skel_3 [{ p := 13, e := 2, fixed := false }, { p := 11, e := 2, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 2, fixed := false }] 19 5 = true :=
  verifyCertWithCeiling_liftExp_ok (es' := [{ p := 13, e := 6, fixed := false }, { p := 11, e := 2, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 2, fixed := false }]) rfl skel_2_ok

noncomputable def skel_4 : Cert :=
  S 2 8 [(4, m8), (6, m8)] subCert_9 subCert_10

theorem skel_4_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      15 skel_4 [{ p := 29, e := 18, fixed := false }, { p := 23, e := 4, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := true }, { p := 5, e := 6, fixed := false }] 29 2 = true :=
  verifyCertWithCeiling_splitExp_ok (x := { p := 17, e := 2, fixed := false }) rfl rfl subCert_9_ok subCert_10_ok

noncomputable def skel_5 : Cert :=
  S 5 10 [(6, (cp 29)), (8, (ct 37))] subCert_11 subCert_12

theorem skel_5_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      14 skel_5 [{ p := 29, e := 18, fixed := false }, { p := 23, e := 4, fixed := false }, { p := 17, e := 2, fixed := true }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 4, fixed := false }, { p := 5, e := 6, fixed := false }] 29 2 = true :=
  verifyCertWithCeiling_splitExp_ok (x := { p := 7, e := 4, fixed := false }) rfl rfl subCert_11_ok subCert_12_ok

noncomputable def skel_6 : Cert :=
  S 5 10 [(6, (cp 29)), (8, (ct 37))] subCert_13 subCert_14

theorem skel_6_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      14 skel_6 [{ p := 29, e := 18, fixed := false }, { p := 23, e := 4, fixed := false }, { p := 17, e := 8, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 4, fixed := false }, { p := 5, e := 6, fixed := false }] 29 2 = true :=
  verifyCertWithCeiling_splitExp_ok (x := { p := 7, e := 4, fixed := false }) rfl rfl subCert_13_ok subCert_14_ok

noncomputable def skel_7 : Cert :=
  S 2 8 [(4, m8), (6, m8)] skel_5 skel_6

theorem skel_7_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      15 skel_7 [{ p := 29, e := 18, fixed := false }, { p := 23, e := 4, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 4, fixed := false }, { p := 5, e := 6, fixed := false }] 29 2 = true :=
  verifyCertWithCeiling_splitExp_ok (x := { p := 17, e := 2, fixed := false }) rfl rfl skel_5_ok skel_6_ok

noncomputable def skel_8 : Cert :=
  S 5 4 [] skel_4 skel_7

theorem skel_8_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      16 skel_8 [{ p := 29, e := 18, fixed := false }, { p := 23, e := 4, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }] 29 2 = true :=
  verifyCertWithCeiling_splitExp_ok (x := { p := 7, e := 2, fixed := false }) rfl rfl skel_4_ok skel_7_ok

noncomputable def skel_9 : Cert :=
  L 0 18 [(14, (cp 13)), (16, (ct 3911))] skel_8

theorem skel_9_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      17 skel_9 [{ p := 29, e := 14, fixed := false }, { p := 23, e := 4, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }] 29 2 = true :=
  verifyCertWithCeiling_liftExp_ok (es' := [{ p := 29, e := 18, fixed := false }, { p := 23, e := 4, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }]) rfl skel_8_ok

noncomputable def skel_10 : Cert :=
  S 2 8 [(4, m8), (6, m8)] subCert_15 subCert_16

theorem skel_10_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      16 skel_10 [{ p := 31, e := 2, fixed := false }, { p := 23, e := 4, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := true }, { p := 5, e := 6, fixed := false }] 31 2 = true :=
  verifyCertWithCeiling_splitExp_ok (x := { p := 17, e := 2, fixed := false }) rfl rfl subCert_15_ok subCert_16_ok

noncomputable def skel_11 : Cert :=
  S 0 6 [(4, (cp 11))] subCert_17 subCert_18

theorem skel_11_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      14 skel_11 [{ p := 31, e := 2, fixed := false }, { p := 23, e := 4, fixed := false }, { p := 17, e := 2, fixed := true }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 4, fixed := true }, { p := 5, e := 6, fixed := false }] 31 2 = true :=
  verifyCertWithCeiling_splitExp_ok (x := { p := 31, e := 2, fixed := false }) rfl rfl subCert_17_ok subCert_18_ok

noncomputable def skel_12 : Cert :=
  S 0 6 [(4, (cp 11))] subCert_19 subCert_20

theorem skel_12_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      14 skel_12 [{ p := 31, e := 2, fixed := false }, { p := 23, e := 4, fixed := false }, { p := 17, e := 2, fixed := true }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 10, fixed := false }, { p := 5, e := 6, fixed := false }] 31 2 = true :=
  verifyCertWithCeiling_splitExp_ok (x := { p := 31, e := 2, fixed := false }) rfl rfl subCert_19_ok subCert_20_ok

noncomputable def skel_13 : Cert :=
  S 5 10 [(6, (ct 29)), (8, (ct 37))] skel_11 skel_12

theorem skel_13_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      15 skel_13 [{ p := 31, e := 2, fixed := false }, { p := 23, e := 4, fixed := false }, { p := 17, e := 2, fixed := true }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 4, fixed := false }, { p := 5, e := 6, fixed := false }] 31 2 = true :=
  verifyCertWithCeiling_splitExp_ok (x := { p := 7, e := 4, fixed := false }) rfl rfl skel_11_ok skel_12_ok

noncomputable def skel_14 : Cert :=
  S 0 6 [(4, (cp 11))] subCert_21 subCert_22

theorem skel_14_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      14 skel_14 [{ p := 31, e := 2, fixed := false }, { p := 23, e := 4, fixed := false }, { p := 17, e := 8, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 4, fixed := true }, { p := 5, e := 6, fixed := false }] 31 2 = true :=
  verifyCertWithCeiling_splitExp_ok (x := { p := 31, e := 2, fixed := false }) rfl rfl subCert_21_ok subCert_22_ok

noncomputable def skel_15 : Cert :=
  S 0 6 [(4, (cp 11))] subCert_23 subCert_24

theorem skel_15_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      14 skel_15 [{ p := 31, e := 2, fixed := false }, { p := 23, e := 4, fixed := false }, { p := 17, e := 8, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 10, fixed := false }, { p := 5, e := 6, fixed := false }] 31 2 = true :=
  verifyCertWithCeiling_splitExp_ok (x := { p := 31, e := 2, fixed := false }) rfl rfl subCert_23_ok subCert_24_ok

noncomputable def skel_16 : Cert :=
  S 5 10 [(6, (ct 29)), (8, (ct 37))] skel_14 skel_15

theorem skel_16_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      15 skel_16 [{ p := 31, e := 2, fixed := false }, { p := 23, e := 4, fixed := false }, { p := 17, e := 8, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 4, fixed := false }, { p := 5, e := 6, fixed := false }] 31 2 = true :=
  verifyCertWithCeiling_splitExp_ok (x := { p := 7, e := 4, fixed := false }) rfl rfl skel_14_ok skel_15_ok

noncomputable def skel_17 : Cert :=
  S 2 8 [(4, m8), (6, m8)] skel_13 skel_16

theorem skel_17_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      16 skel_17 [{ p := 31, e := 2, fixed := false }, { p := 23, e := 4, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 4, fixed := false }, { p := 5, e := 6, fixed := false }] 31 2 = true :=
  verifyCertWithCeiling_splitExp_ok (x := { p := 17, e := 2, fixed := false }) rfl rfl skel_13_ok skel_16_ok

noncomputable def skel_18 : Cert :=
  S 5 4 [] skel_10 skel_17

theorem skel_18_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      17 skel_18 [{ p := 31, e := 2, fixed := false }, { p := 23, e := 4, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }] 31 2 = true :=
  verifyCertWithCeiling_splitExp_ok (x := { p := 7, e := 2, fixed := false }) rfl rfl skel_10_ok skel_17_ok

noncomputable def skel_19 : Cert :=
  S 5 4 [] subCert_25 subCert_26

theorem skel_19_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      16 skel_19 [{ p := 37, e := 18, fixed := false }, { p := 23, e := 4, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }] 37 2 = true :=
  verifyCertWithCeiling_splitExp_ok (x := { p := 7, e := 2, fixed := false }) rfl rfl subCert_25_ok subCert_26_ok

noncomputable def skel_20 : Cert :=
  L 0 18 [(14, (cp 11)), (16, (ct 613))] skel_19

theorem skel_20_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      17 skel_20 [{ p := 37, e := 14, fixed := false }, { p := 23, e := 4, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }] 37 2 = true :=
  verifyCertWithCeiling_liftExp_ok (es' := [{ p := 37, e := 18, fixed := false }, { p := 23, e := 4, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }]) rfl skel_19_ok

noncomputable def skel_21 : Cert :=
  S 2 8 [(4, m8), (6, m8)] subCert_28 subCert_29

theorem skel_21_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      16 skel_21 [{ p := 41, e := 2, fixed := false }, { p := 23, e := 4, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 4, fixed := false }, { p := 5, e := 6, fixed := false }] 41 2 = true :=
  verifyCertWithCeiling_splitExp_ok (x := { p := 17, e := 2, fixed := false }) rfl rfl subCert_28_ok subCert_29_ok

noncomputable def skel_22 : Cert :=
  S 5 4 [] subCert_27 skel_21

theorem skel_22_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      17 skel_22 [{ p := 41, e := 2, fixed := false }, { p := 23, e := 4, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }] 41 2 = true :=
  verifyCertWithCeiling_splitExp_ok (x := { p := 7, e := 2, fixed := false }) rfl rfl subCert_27_ok skel_21_ok

noncomputable def skel_23 : Cert :=
  S 5 4 [] subCert_31 subCert_32

theorem skel_23_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      17 skel_23 [{ p := 47, e := 6, fixed := false }, { p := 23, e := 4, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }] 47 2 = true :=
  verifyCertWithCeiling_splitExp_ok (x := { p := 7, e := 2, fixed := false }) rfl rfl subCert_31_ok subCert_32_ok

private noncomputable def skel_24_ps : List (Nat × Nat × List (Nat × ExpWitness) × Cert) :=
  [(29, 14, [(2, m8), (4, m8), (6, (cp 7)), (8, (cp 13)), (10, m8), (12, m8)], skel_9), (31, 2, [],
  skel_18), (37, 14, [(2, m8), (4, m8), (6, (ct 71)), (8, (cp 7)), (10, m8), (12, m8)], skel_20),
  (41, 2, [], skel_22), (43, 4, [(2, m8)], subCert_30), (47, 6, [(2, (ct 37)), (4, (cp 11))],
  skel_23), (53, 14, [(2, m8), (4, m8), (6, (ct 29)), (8, (cp 7)), (10, m8), (12, m8)], subCert_33),
  (59, 12, [(2, m8), (4, (cp 11)), (6, m8), (8, (ct 3541)), (10, m8)], subCert_34), (61, 6, [(2,
  m8), (4, m8)], subCert_35), (67, 4, [(2, m8)], subCert_36), (71, 2, [], subCert_37), (73, 2, [],
  subCert_38), (79, 4, [(2, (cp 7))], subCert_39)]

private def skel_24_primes : List Nat :=
  [29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79]

private theorem skel_24_ps_ok :
    verifyBranchList (verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN 17)
      skel_24_ps [{ p := 23, e := 4, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }] 23 83 3 = true :=
  (verifyBranchList_cons rfl skel_9_ok (verifyBranchList_cons rfl skel_18_ok (verifyBranchList_cons
  rfl skel_20_ok (verifyBranchList_cons rfl skel_22_ok (verifyBranchList_cons rfl subCert_30_ok
  (verifyBranchList_cons rfl skel_23_ok (verifyBranchList_cons rfl subCert_33_ok
  (verifyBranchList_cons rfl subCert_34_ok (verifyBranchList_cons rfl subCert_35_ok
  (verifyBranchList_cons rfl subCert_36_ok (verifyBranchList_cons rfl subCert_37_ok
  (verifyBranchList_cons rfl subCert_38_ok (verifyBranchList_cons rfl subCert_39_ok rfl)))))))))))))

noncomputable def skel_24 : Cert := B skel_24_ps 83 subCert_40

theorem skel_24_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      18 skel_24 [{ p := 23, e := 4, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }] 23 3 = true :=
  verifyCertWithCeiling_branchNext_ok (primes := skel_24_primes) rfl rfl rfl skel_24_ps_ok subCert_40_ok

noncomputable def skel_25 : Cert :=
  S 5 4 [] subCert_41 subCert_42

theorem skel_25_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      16 skel_25 [{ p := 31, e := 2, fixed := false }, { p := 29, e := 18, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }] 31 2 = true :=
  verifyCertWithCeiling_splitExp_ok (x := { p := 7, e := 2, fixed := false }) rfl rfl subCert_41_ok subCert_42_ok

private noncomputable def skel_26_ps : List (Nat × Nat × List (Nat × ExpWitness) × Cert) :=
  [(31, 2, [], skel_25), (37, 14, [(2, m8), (4, m8), (6, (ct 71)), (8, (cp 7)), (10, m8), (12, m8)],
  subCert_43), (41, 2, [], subCert_44), (43, 4, [(2, m8)], subCert_45), (47, 6, [(2, (ct 37)), (4,
  (cp 11))], subCert_46), (53, 14, [(2, m8), (4, m8), (6, (cp 29)), (8, (cp 7)), (10, m8), (12,
  m8)], subCert_47), (59, 12, [(2, m8), (4, (cp 11)), (6, m8), (8, (ct 3541)), (10, m8)],
  subCert_48), (61, 6, [(2, m8), (4, m8)], subCert_49)]

private def skel_26_primes : List Nat :=
  [31, 37, 41, 43, 47, 53, 59, 61]

private theorem skel_26_ps_ok :
    verifyBranchList (verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN 16)
      skel_26_ps [{ p := 29, e := 18, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }] 29 67 3 = true :=
  (verifyBranchList_cons rfl skel_25_ok (verifyBranchList_cons rfl subCert_43_ok
  (verifyBranchList_cons rfl subCert_44_ok (verifyBranchList_cons rfl subCert_45_ok
  (verifyBranchList_cons rfl subCert_46_ok (verifyBranchList_cons rfl subCert_47_ok
  (verifyBranchList_cons rfl subCert_48_ok (verifyBranchList_cons rfl subCert_49_ok rfl))))))))

noncomputable def skel_26 : Cert := B skel_26_ps 67 subCert_50

theorem skel_26_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      17 skel_26 [{ p := 29, e := 18, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }] 29 3 = true :=
  verifyCertWithCeiling_branchNext_ok (primes := skel_26_primes) rfl rfl rfl skel_26_ps_ok subCert_50_ok

noncomputable def skel_27 : Cert :=
  L 0 18 [(14, (cp 13)), (16, (ct 3911))] skel_26

theorem skel_27_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      18 skel_27 [{ p := 29, e := 14, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }] 29 3 = true :=
  verifyCertWithCeiling_liftExp_ok (es' := [{ p := 29, e := 18, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }]) rfl skel_26_ok

private noncomputable def skel_28_ps : List (Nat × Nat × List (Nat × ExpWitness) × Cert) :=
  [(41, 2, [], subCert_51), (43, 4, [(2, m8)], subCert_52), (47, 6, [(2, (cp 37)), (4, (cp 31))],
  subCert_53), (53, 14, [(2, m8), (4, m8), (6, (ct 29)), (8, (cp 37)), (10, m8), (12, m8)],
  subCert_54), (59, 12, [(2, m8), (4, (cp 11)), (6, m8), (8, (ct 3541)), (10, m8)], subCert_55),
  (61, 6, [(2, m8), (4, m8)], subCert_56), (67, 4, [(2, m8)], subCert_57), (71, 2, [], subCert_58),
  (73, 2, [], subCert_59), (79, 4, [(2, (cp 7))], subCert_60), (83, 4, [(2, m8)], subCert_61), (89,
  2, [], subCert_62), (97, 2, [], subCert_63), (101, 8, [(2, m8), (4, m8), (6, (ct 71))],
  subCert_64)]

private def skel_28_primes : List Nat :=
  [41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101]

private theorem skel_28_ps_ok :
    verifyBranchList (verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN 15)
      skel_28_ps [{ p := 37, e := 18, fixed := false }, { p := 31, e := 2, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }] 37 103 2 = true :=
  (verifyBranchList_cons rfl subCert_51_ok (verifyBranchList_cons rfl subCert_52_ok
  (verifyBranchList_cons rfl subCert_53_ok (verifyBranchList_cons rfl subCert_54_ok
  (verifyBranchList_cons rfl subCert_55_ok (verifyBranchList_cons rfl subCert_56_ok
  (verifyBranchList_cons rfl subCert_57_ok (verifyBranchList_cons rfl subCert_58_ok
  (verifyBranchList_cons rfl subCert_59_ok (verifyBranchList_cons rfl subCert_60_ok
  (verifyBranchList_cons rfl subCert_61_ok (verifyBranchList_cons rfl subCert_62_ok
  (verifyBranchList_cons rfl subCert_63_ok (verifyBranchList_cons rfl subCert_64_ok
  rfl))))))))))))))

noncomputable def skel_28 : Cert := B skel_28_ps 103 subCert_65

theorem skel_28_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      16 skel_28 [{ p := 37, e := 18, fixed := false }, { p := 31, e := 2, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }] 37 2 = true :=
  verifyCertWithCeiling_branchNext_ok (primes := skel_28_primes) rfl rfl rfl skel_28_ps_ok subCert_65_ok

noncomputable def skel_29 : Cert :=
  L 0 18 [(14, (cp 11)), (16, (ct 613))] skel_28

theorem skel_29_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      17 skel_29 [{ p := 37, e := 14, fixed := false }, { p := 31, e := 2, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }] 37 2 = true :=
  verifyCertWithCeiling_liftExp_ok (es' := [{ p := 37, e := 18, fixed := false }, { p := 31, e := 2, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }]) rfl skel_28_ok

private noncomputable def skel_30_ps : List (Nat × Nat × List (Nat × ExpWitness) × Cert) :=
  [(43, 4, [(2, m8)], subCert_66), (47, 6, [(2, (ct 37)), (4, (cp 31))], subCert_67), (53, 14, [(2,
  m8), (4, m8), (6, (ct 29)), (8, (cp 7)), (10, m8), (12, m8)], subCert_68), (59, 12, [(2, m8), (4,
  (cp 41)), (6, m8), (8, (ct 3541)), (10, m8)], subCert_69), (61, 6, [(2, m8), (4, m8)],
  subCert_70), (67, 4, [(2, m8)], subCert_71), (71, 2, [], subCert_72), (73, 2, [], subCert_73),
  (79, 4, [(2, (cp 7))], subCert_74), (83, 4, [(2, m8)], subCert_75)]

private def skel_30_primes : List Nat :=
  [43, 47, 53, 59, 61, 67, 71, 73, 79, 83]

private theorem skel_30_ps_ok :
    verifyBranchList (verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN 16)
      skel_30_ps [{ p := 41, e := 2, fixed := false }, { p := 31, e := 2, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }] 41 89 2 = true :=
  (verifyBranchList_cons rfl subCert_66_ok (verifyBranchList_cons rfl subCert_67_ok
  (verifyBranchList_cons rfl subCert_68_ok (verifyBranchList_cons rfl subCert_69_ok
  (verifyBranchList_cons rfl subCert_70_ok (verifyBranchList_cons rfl subCert_71_ok
  (verifyBranchList_cons rfl subCert_72_ok (verifyBranchList_cons rfl subCert_73_ok
  (verifyBranchList_cons rfl subCert_74_ok (verifyBranchList_cons rfl subCert_75_ok rfl))))))))))

noncomputable def skel_30 : Cert := B skel_30_ps 89 subCert_76

theorem skel_30_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      17 skel_30 [{ p := 41, e := 2, fixed := false }, { p := 31, e := 2, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }] 41 2 = true :=
  verifyCertWithCeiling_branchNext_ok (primes := skel_30_primes) rfl rfl rfl skel_30_ps_ok subCert_76_ok

private noncomputable def skel_31_ps : List (Nat × Nat × List (Nat × ExpWitness) × Cert) :=
  [(37, 14, [(2, m8), (4, m8), (6, (ct 71)), (8, (cp 7)), (10, m8), (12, m8)], skel_29), (41, 2, [],
  skel_30), (43, 4, [(2, m8)], subCert_77), (47, 6, [(2, (ct 37)), (4, (cp 31))], subCert_78), (53,
  14, [(2, m8), (4, m8), (6, (ct 29)), (8, (cp 7)), (10, m8), (12, m8)], subCert_79), (59, 12, [(2,
  m8), (4, (cp 11)), (6, m8), (8, (ct 3541)), (10, m8)], subCert_80)]

private def skel_31_primes : List Nat :=
  [37, 41, 43, 47, 53, 59]

private theorem skel_31_ps_ok :
    verifyBranchList (verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN 17)
      skel_31_ps [{ p := 31, e := 2, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }] 31 61 3 = true :=
  (verifyBranchList_cons rfl skel_29_ok (verifyBranchList_cons rfl skel_30_ok (verifyBranchList_cons
  rfl subCert_77_ok (verifyBranchList_cons rfl subCert_78_ok (verifyBranchList_cons rfl
  subCert_79_ok (verifyBranchList_cons rfl subCert_80_ok rfl))))))

noncomputable def skel_31 : Cert := B skel_31_ps 61 subCert_81

theorem skel_31_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      18 skel_31 [{ p := 31, e := 2, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }] 31 3 = true :=
  verifyCertWithCeiling_branchNext_ok (primes := skel_31_primes) rfl rfl rfl skel_31_ps_ok subCert_81_ok

private noncomputable def skel_32_ps : List (Nat × Nat × List (Nat × ExpWitness) × Cert) :=
  [(23, 4, [(2, (cp 7))], skel_24), (29, 14, [(2, m8), (4, m8), (6, (cp 7)), (8, (cp 13)), (10, m8),
  (12, m8)], skel_27), (31, 2, [], skel_31), (37, 14, [(2, m8), (4, m8), (6, (ct 71)), (8, (cp 7)),
  (10, m8), (12, m8)], subCert_82), (41, 2, [], subCert_83), (43, 4, [(2, m8)], subCert_84)]

private def skel_32_primes : List Nat :=
  [23, 29, 31, 37, 41, 43]

private theorem skel_32_ps_ok :
    verifyBranchList (verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN 18)
      skel_32_ps [{ p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }] 19 47 4 = true :=
  (verifyBranchList_cons rfl skel_24_ok (verifyBranchList_cons rfl skel_27_ok (verifyBranchList_cons
  rfl skel_31_ok (verifyBranchList_cons rfl subCert_82_ok (verifyBranchList_cons rfl subCert_83_ok
  (verifyBranchList_cons rfl subCert_84_ok rfl))))))

noncomputable def skel_32 : Cert := B skel_32_ps 47 subCert_85

theorem skel_32_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      19 skel_32 [{ p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }] 19 4 = true :=
  verifyCertWithCeiling_branchNext_ok (primes := skel_32_primes) rfl rfl rfl skel_32_ps_ok subCert_85_ok

noncomputable def skel_33 : Cert :=
  L 4 6 [(2, m8), (4, m8)] skel_32

theorem skel_33_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      20 skel_33 [{ p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 2, fixed := false }] 19 4 = true :=
  verifyCertWithCeiling_liftExp_ok (es' := [{ p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }]) rfl skel_32_ok

noncomputable def skel_34 : Cert :=
  L 2 16 [(2, m8), (4, (cp 5)), (6, m8), (8, (cp 7)), (10, m8), (12, (ct 1093)), (14, m8)] skel_33

theorem skel_34_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      21 skel_34 [{ p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 2, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 2, fixed := false }] 19 4 = true :=
  verifyCertWithCeiling_liftExp_ok (es' := [{ p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 2, fixed := false }]) rfl skel_33_ok

noncomputable def skel_35 : Cert :=
  L 1 6 [(2, m8), (4, m8)] skel_34

theorem skel_35_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      22 skel_35 [{ p := 17, e := 2, fixed := false }, { p := 13, e := 2, fixed := false }, { p := 11, e := 2, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 2, fixed := false }] 19 4 = true :=
  verifyCertWithCeiling_liftExp_ok (es' := [{ p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 2, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 2, fixed := false }]) rfl skel_34_ok

private noncomputable def skel_36_ps : List (Nat × Nat × List (Nat × ExpWitness) × Cert) :=
  [(29, 14, [(2, m8), (4, m8), (6, (cp 7)), (8, (cp 13)), (10, m8), (12, m8)], subCert_89), (31, 2,
  [], subCert_90), (37, 14, [(2, m8), (4, m8), (6, (ct 71)), (8, (cp 7)), (10, m8), (12, m8)],
  subCert_91), (41, 2, [], subCert_92), (43, 4, [(2, m8)], subCert_93), (47, 6, [(2, (ct 37)), (4,
  (cp 11))], subCert_94), (53, 14, [(2, m8), (4, m8), (6, (ct 29)), (8, (cp 7)), (10, m8), (12,
  m8)], subCert_95), (59, 12, [(2, m8), (4, (cp 11)), (6, m8), (8, (ct 3541)), (10, m8)],
  subCert_96), (61, 6, [(2, m8), (4, m8)], subCert_97), (67, 4, [(2, m8)], subCert_98)]

private def skel_36_primes : List Nat :=
  [29, 31, 37, 41, 43, 47, 53, 59, 61, 67]

private theorem skel_36_ps_ok :
    verifyBranchList (verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_NUM UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_DEN 15)
      skel_36_ps [{ p := 23, e := 4, fixed := false }, { p := 19, e := 16, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 4, fixed := false }, { p := 5, e := 6, fixed := false }] 23 71 3 = true :=
  (verifyBranchList_cons rfl subCert_89_ok (verifyBranchList_cons rfl subCert_90_ok
  (verifyBranchList_cons rfl subCert_91_ok (verifyBranchList_cons rfl subCert_92_ok
  (verifyBranchList_cons rfl subCert_93_ok (verifyBranchList_cons rfl subCert_94_ok
  (verifyBranchList_cons rfl subCert_95_ok (verifyBranchList_cons rfl subCert_96_ok
  (verifyBranchList_cons rfl subCert_97_ok (verifyBranchList_cons rfl subCert_98_ok rfl))))))))))

noncomputable def skel_36 : Cert := B skel_36_ps 71 subCert_99

theorem skel_36_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_NUM UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_DEN
      16 skel_36 [{ p := 23, e := 4, fixed := false }, { p := 19, e := 16, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 4, fixed := false }, { p := 5, e := 6, fixed := false }] 23 3 = true :=
  verifyCertWithCeiling_branchNext_ok (primes := skel_36_primes) rfl rfl rfl skel_36_ps_ok subCert_99_ok

private noncomputable def skel_37_ps : List (Nat × Nat × List (Nat × ExpWitness) × Cert) :=
  [(23, 4, [(2, (cp 7))], skel_36), (29, 14, [(2, m8), (4, m8), (6, (cp 7)), (8, (cp 13)), (10, m8),
  (12, m8)], subCert_100), (31, 2, [], subCert_101), (37, 14, [(2, m8), (4, m8), (6, (ct 71)), (8,
  (cp 7)), (10, m8), (12, m8)], subCert_102), (41, 2, [], subCert_103)]

private def skel_37_primes : List Nat :=
  [23, 29, 31, 37, 41]

private theorem skel_37_ps_ok :
    verifyBranchList (verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_NUM UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_DEN 16)
      skel_37_ps [{ p := 19, e := 16, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 4, fixed := false }, { p := 5, e := 6, fixed := false }] 19 43 4 = true :=
  (verifyBranchList_cons rfl skel_36_ok (verifyBranchList_cons rfl subCert_100_ok
  (verifyBranchList_cons rfl subCert_101_ok (verifyBranchList_cons rfl subCert_102_ok
  (verifyBranchList_cons rfl subCert_103_ok rfl)))))

noncomputable def skel_37 : Cert := B skel_37_ps 43 subCert_104

theorem skel_37_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_NUM UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_DEN
      17 skel_37 [{ p := 19, e := 16, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 4, fixed := false }, { p := 5, e := 6, fixed := false }] 19 4 = true :=
  verifyCertWithCeiling_branchNext_ok (primes := skel_37_primes) rfl rfl rfl skel_37_ps_ok subCert_104_ok

noncomputable def skel_38 : Cert :=
  L 4 6 [(2, m8), (4, m8)] skel_37

theorem skel_38_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_NUM UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_DEN
      18 skel_38 [{ p := 19, e := 16, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 4, fixed := false }, { p := 5, e := 2, fixed := false }] 19 4 = true :=
  verifyCertWithCeiling_liftExp_ok (es' := [{ p := 19, e := 16, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 4, fixed := false }, { p := 5, e := 6, fixed := false }]) rfl skel_37_ok

noncomputable def skel_39 : Cert :=
  L 3 4 [(2, (cp 19))] skel_38

theorem skel_39_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_NUM UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_DEN
      19 skel_39 [{ p := 19, e := 16, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 2, fixed := false }] 19 4 = true :=
  verifyCertWithCeiling_liftExp_ok (es' := [{ p := 19, e := 16, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 4, fixed := false }, { p := 5, e := 2, fixed := false }]) rfl skel_38_ok

noncomputable def skel_40 : Cert :=
  L 2 16 [(2, m8), (4, (cp 5)), (6, m8), (8, (cp 19)), (10, m8), (12, (ct 1093)), (14, m8)] skel_39

theorem skel_40_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_NUM UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_DEN
      20 skel_40 [{ p := 19, e := 16, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 2, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 2, fixed := false }] 19 4 = true :=
  verifyCertWithCeiling_liftExp_ok (es' := [{ p := 19, e := 16, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 2, fixed := false }]) rfl skel_39_ok

noncomputable def skel_41 : Cert :=
  L 1 6 [(2, m8), (4, m8)] skel_40

theorem skel_41_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_NUM UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_DEN
      21 skel_41 [{ p := 19, e := 16, fixed := false }, { p := 13, e := 2, fixed := false }, { p := 11, e := 2, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 2, fixed := false }] 19 4 = true :=
  verifyCertWithCeiling_liftExp_ok (es' := [{ p := 19, e := 16, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 2, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 2, fixed := false }]) rfl skel_40_ok

noncomputable def skel_42 : Cert :=
  L 0 16 [(2, m8), (4, (ct 151)), (6, m8), (8, (ct 127)), (10, m8), (12, (ct 599)), (14, m8)] skel_41

theorem skel_42_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_NUM UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_DEN
      22 skel_42 [{ p := 19, e := 2, fixed := false }, { p := 13, e := 2, fixed := false }, { p := 11, e := 2, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 2, fixed := false }] 19 4 = true :=
  verifyCertWithCeiling_liftExp_ok (es' := [{ p := 19, e := 16, fixed := false }, { p := 13, e := 2, fixed := false }, { p := 11, e := 2, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 2, fixed := false }]) rfl skel_41_ok

private noncomputable def skel_43_ps : List (Nat × Nat × List (Nat × ExpWitness) × Cert) :=
  [(29, 14, [(2, m8), (4, m8), (6, (cp 7)), (8, (ct 13)), (10, m8), (12, m8)], subCert_106), (31, 2,
  [], subCert_107), (37, 14, [(2, m8), (4, m8), (6, (ct 71)), (8, (cp 7)), (10, m8), (12, m8)],
  subCert_108), (41, 2, [], subCert_109), (43, 4, [(2, m8)], subCert_110)]

private def skel_43_primes : List Nat :=
  [29, 31, 37, 41, 43]

private theorem skel_43_ps_ok :
    verifyBranchList (verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_NUM UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_DEN 16)
      skel_43_ps [{ p := 23, e := 4, fixed := false }, { p := 19, e := 16, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 4, fixed := false }, { p := 5, e := 6, fixed := false }] 23 47 3 = true :=
  (verifyBranchList_cons rfl subCert_106_ok (verifyBranchList_cons rfl subCert_107_ok
  (verifyBranchList_cons rfl subCert_108_ok (verifyBranchList_cons rfl subCert_109_ok
  (verifyBranchList_cons rfl subCert_110_ok rfl)))))

noncomputable def skel_43 : Cert := B skel_43_ps 47 subCert_111

theorem skel_43_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_NUM UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_DEN
      17 skel_43 [{ p := 23, e := 4, fixed := false }, { p := 19, e := 16, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 4, fixed := false }, { p := 5, e := 6, fixed := false }] 23 3 = true :=
  verifyCertWithCeiling_branchNext_ok (primes := skel_43_primes) rfl rfl rfl skel_43_ps_ok subCert_111_ok

private noncomputable def skel_44_ps : List (Nat × Nat × List (Nat × ExpWitness) × Cert) :=
  [(23, 4, [(2, (cp 7))], skel_43), (29, 14, [(2, m8), (4, m8), (6, (cp 7)), (8, (ct 13)), (10, m8),
  (12, m8)], subCert_112), (31, 2, [], subCert_113)]

private def skel_44_primes : List Nat :=
  [23, 29, 31]

private theorem skel_44_ps_ok :
    verifyBranchList (verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_NUM UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_DEN 17)
      skel_44_ps [{ p := 19, e := 16, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 4, fixed := false }, { p := 5, e := 6, fixed := false }] 19 37 4 = true :=
  (verifyBranchList_cons rfl skel_43_ok (verifyBranchList_cons rfl subCert_112_ok
  (verifyBranchList_cons rfl subCert_113_ok rfl)))

noncomputable def skel_44 : Cert := B skel_44_ps 37 subCert_114

theorem skel_44_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_NUM UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_DEN
      18 skel_44 [{ p := 19, e := 16, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 4, fixed := false }, { p := 5, e := 6, fixed := false }] 19 4 = true :=
  verifyCertWithCeiling_branchNext_ok (primes := skel_44_primes) rfl rfl rfl skel_44_ps_ok subCert_114_ok

noncomputable def skel_45 : Cert :=
  L 4 6 [(2, m8), (4, m8)] skel_44

theorem skel_45_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_NUM UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_DEN
      19 skel_45 [{ p := 19, e := 16, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 4, fixed := false }, { p := 5, e := 2, fixed := false }] 19 4 = true :=
  verifyCertWithCeiling_liftExp_ok (es' := [{ p := 19, e := 16, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 4, fixed := false }, { p := 5, e := 6, fixed := false }]) rfl skel_44_ok

noncomputable def skel_46 : Cert :=
  L 3 4 [(2, (cp 19))] skel_45

theorem skel_46_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_NUM UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_DEN
      20 skel_46 [{ p := 19, e := 16, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 2, fixed := false }] 19 4 = true :=
  verifyCertWithCeiling_liftExp_ok (es' := [{ p := 19, e := 16, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 4, fixed := false }, { p := 5, e := 2, fixed := false }]) rfl skel_45_ok

noncomputable def skel_47 : Cert :=
  L 2 16 [(2, m8), (4, (cp 5)), (6, m8), (8, (cp 19)), (10, m8), (12, (ct 1093)), (14, m8)] skel_46

theorem skel_47_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_NUM UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_DEN
      21 skel_47 [{ p := 19, e := 16, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 11, e := 2, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 2, fixed := false }] 19 4 = true :=
  verifyCertWithCeiling_liftExp_ok (es' := [{ p := 19, e := 16, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 2, fixed := false }]) rfl skel_46_ok

noncomputable def skel_48 : Cert :=
  L 0 16 [(2, m8), (4, (ct 151)), (6, m8), (8, (ct 127)), (10, m8), (12, (ct 599)), (14, m8)] skel_47

theorem skel_48_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_NUM UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_DEN
      22 skel_48 [{ p := 19, e := 2, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 11, e := 2, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 2, fixed := false }] 19 4 = true :=
  verifyCertWithCeiling_liftExp_ok (es' := [{ p := 19, e := 16, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 11, e := 2, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 2, fixed := false }]) rfl skel_47_ok

noncomputable def skel_49 : Cert :=
  S 5 10 [(6, (ct 29)), (8, (cp 19))] subCert_120 subCert_121

theorem skel_49_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_NUM UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_DEN
      15 skel_49 [{ p := 41, e := 2, fixed := false }, { p := 19, e := 16, fixed := false }, { p := 17, e := 2, fixed := true }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 4, fixed := false }, { p := 5, e := 6, fixed := false }] 41 2 = true :=
  verifyCertWithCeiling_splitExp_ok (x := { p := 7, e := 4, fixed := false }) rfl rfl subCert_120_ok subCert_121_ok

noncomputable def skel_50 : Cert :=
  S 5 10 [(6, (ct 29)), (8, (cp 19))] subCert_122 subCert_123

theorem skel_50_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_NUM UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_DEN
      15 skel_50 [{ p := 41, e := 2, fixed := false }, { p := 19, e := 16, fixed := false }, { p := 17, e := 10, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 4, fixed := false }, { p := 5, e := 6, fixed := false }] 41 2 = true :=
  verifyCertWithCeiling_splitExp_ok (x := { p := 7, e := 4, fixed := false }) rfl rfl subCert_122_ok subCert_123_ok

noncomputable def skel_51 : Cert :=
  S 2 10 [(4, m8), (6, m8), (8, (cp 19))] skel_49 skel_50

theorem skel_51_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_NUM UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_DEN
      16 skel_51 [{ p := 41, e := 2, fixed := false }, { p := 19, e := 16, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 4, fixed := false }, { p := 5, e := 6, fixed := false }] 41 2 = true :=
  verifyCertWithCeiling_splitExp_ok (x := { p := 17, e := 2, fixed := false }) rfl rfl skel_49_ok skel_50_ok

noncomputable def skel_52 : Cert :=
  S 5 10 [(6, (ct 29)), (8, (cp 19))] subCert_124 subCert_125

theorem skel_52_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_NUM UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_DEN
      15 skel_52 [{ p := 43, e := 4, fixed := false }, { p := 19, e := 16, fixed := false }, { p := 17, e := 2, fixed := true }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 4, fixed := false }, { p := 5, e := 6, fixed := false }] 43 2 = true :=
  verifyCertWithCeiling_splitExp_ok (x := { p := 7, e := 4, fixed := false }) rfl rfl subCert_124_ok subCert_125_ok

noncomputable def skel_53 : Cert :=
  S 5 10 [(6, (ct 29)), (8, (cp 19))] subCert_126 subCert_127

theorem skel_53_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_NUM UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_DEN
      15 skel_53 [{ p := 43, e := 4, fixed := false }, { p := 19, e := 16, fixed := false }, { p := 17, e := 10, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 4, fixed := false }, { p := 5, e := 6, fixed := false }] 43 2 = true :=
  verifyCertWithCeiling_splitExp_ok (x := { p := 7, e := 4, fixed := false }) rfl rfl subCert_126_ok subCert_127_ok

noncomputable def skel_54 : Cert :=
  S 2 10 [(4, m8), (6, m8), (8, (cp 19))] skel_52 skel_53

theorem skel_54_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_NUM UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_DEN
      16 skel_54 [{ p := 43, e := 4, fixed := false }, { p := 19, e := 16, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 4, fixed := false }, { p := 5, e := 6, fixed := false }] 43 2 = true :=
  verifyCertWithCeiling_splitExp_ok (x := { p := 17, e := 2, fixed := false }) rfl rfl skel_52_ok skel_53_ok

noncomputable def skel_55 : Cert :=
  S 5 10 [(6, (ct 29)), (8, (cp 19))] subCert_128 subCert_129

theorem skel_55_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_NUM UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_DEN
      15 skel_55 [{ p := 47, e := 6, fixed := false }, { p := 19, e := 16, fixed := false }, { p := 17, e := 2, fixed := true }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 4, fixed := false }, { p := 5, e := 6, fixed := false }] 47 2 = true :=
  verifyCertWithCeiling_splitExp_ok (x := { p := 7, e := 4, fixed := false }) rfl rfl subCert_128_ok subCert_129_ok

noncomputable def skel_56 : Cert :=
  S 5 10 [(6, (ct 29)), (8, (cp 19))] subCert_130 subCert_131

theorem skel_56_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_NUM UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_DEN
      15 skel_56 [{ p := 47, e := 6, fixed := false }, { p := 19, e := 16, fixed := false }, { p := 17, e := 10, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 4, fixed := false }, { p := 5, e := 6, fixed := false }] 47 2 = true :=
  verifyCertWithCeiling_splitExp_ok (x := { p := 7, e := 4, fixed := false }) rfl rfl subCert_130_ok subCert_131_ok

noncomputable def skel_57 : Cert :=
  S 2 10 [(4, m8), (6, m8), (8, (cp 19))] skel_55 skel_56

theorem skel_57_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_NUM UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_DEN
      16 skel_57 [{ p := 47, e := 6, fixed := false }, { p := 19, e := 16, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 4, fixed := false }, { p := 5, e := 6, fixed := false }] 47 2 = true :=
  verifyCertWithCeiling_splitExp_ok (x := { p := 17, e := 2, fixed := false }) rfl rfl skel_55_ok skel_56_ok

noncomputable def skel_58 : Cert :=
  S 2 10 [(4, m8), (6, m8), (8, (cp 19))] subCert_132 subCert_133

theorem skel_58_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_NUM UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_DEN
      15 skel_58 [{ p := 53, e := 18, fixed := false }, { p := 19, e := 16, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 4, fixed := false }, { p := 5, e := 6, fixed := false }] 53 2 = true :=
  verifyCertWithCeiling_splitExp_ok (x := { p := 17, e := 2, fixed := false }) rfl rfl subCert_132_ok subCert_133_ok

noncomputable def skel_59 : Cert :=
  L 0 18 [(14, (cp 11)), (16, (ct 647))] skel_58

theorem skel_59_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_NUM UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_DEN
      16 skel_59 [{ p := 53, e := 14, fixed := false }, { p := 19, e := 16, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 4, fixed := false }, { p := 5, e := 6, fixed := false }] 53 2 = true :=
  verifyCertWithCeiling_liftExp_ok (es' := [{ p := 53, e := 18, fixed := false }, { p := 19, e := 16, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 4, fixed := false }, { p := 5, e := 6, fixed := false }]) rfl skel_58_ok

noncomputable def skel_60 : Cert :=
  S 2 10 [(4, m8), (6, m8), (8, (cp 19))] subCert_137 subCert_138

theorem skel_60_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_NUM UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_DEN
      16 skel_60 [{ p := 71, e := 2, fixed := false }, { p := 19, e := 16, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 4, fixed := false }, { p := 5, e := 6, fixed := false }] 71 2 = true :=
  verifyCertWithCeiling_splitExp_ok (x := { p := 17, e := 2, fixed := false }) rfl rfl subCert_137_ok subCert_138_ok

private noncomputable def skel_61_ps : List (Nat × Nat × List (Nat × ExpWitness) × Cert) :=
  [(23, 4, [(2, (cp 7))], subCert_116), (29, 14, [(2, m8), (4, m8), (6, (cp 7)), (8, (cp 13)), (10,
  m8), (12, m8)], subCert_117), (31, 2, [], subCert_118), (37, 14, [(2, m8), (4, m8), (6, (ct 71)),
  (8, (cp 7)), (10, m8), (12, m8)], subCert_119), (41, 2, [], skel_51), (43, 4, [(2, m8)], skel_54),
  (47, 6, [(2, (ct 37)), (4, (cp 11))], skel_57), (53, 14, [(2, m8), (4, m8), (6, (ct 29)), (8, (cp
  7)), (10, m8), (12, m8)], skel_59), (59, 12, [(2, m8), (4, (cp 11)), (6, m8), (8, (ct 3541)), (10,
  m8)], subCert_134), (61, 6, [(2, m8), (4, m8)], subCert_135), (67, 4, [(2, m8)], subCert_136),
  (71, 2, [], skel_60), (73, 2, [], subCert_139), (79, 4, [(2, (cp 7))], subCert_140), (83, 4, [(2,
  m8)], subCert_141), (89, 2, [], subCert_142), (97, 2, [], subCert_143), (101, 14, [(2, m8), (4,
  m8), (6, (ct 71)), (8, (cp 19)), (10, m8), (12, m8)], subCert_144), (103, 2, [], subCert_145),
  (107, 4, [(2, m8)], subCert_146), (109, 6, [(2, m8), (4, m8)], subCert_147)]

private def skel_61_primes : List Nat :=
  [23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109]

private theorem skel_61_ps_ok :
    verifyBranchList (verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_NUM UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_DEN 16)
      skel_61_ps [{ p := 19, e := 16, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 4, fixed := false }, { p := 5, e := 6, fixed := false }] 19 113 3 = true :=
  (verifyBranchList_cons rfl subCert_116_ok (verifyBranchList_cons rfl subCert_117_ok
  (verifyBranchList_cons rfl subCert_118_ok (verifyBranchList_cons rfl subCert_119_ok
  (verifyBranchList_cons rfl skel_51_ok (verifyBranchList_cons rfl skel_54_ok (verifyBranchList_cons
  rfl skel_57_ok (verifyBranchList_cons rfl skel_59_ok (verifyBranchList_cons rfl subCert_134_ok
  (verifyBranchList_cons rfl subCert_135_ok (verifyBranchList_cons rfl subCert_136_ok
  (verifyBranchList_cons rfl skel_60_ok (verifyBranchList_cons rfl subCert_139_ok
  (verifyBranchList_cons rfl subCert_140_ok (verifyBranchList_cons rfl subCert_141_ok
  (verifyBranchList_cons rfl subCert_142_ok (verifyBranchList_cons rfl subCert_143_ok
  (verifyBranchList_cons rfl subCert_144_ok (verifyBranchList_cons rfl subCert_145_ok
  (verifyBranchList_cons rfl subCert_146_ok (verifyBranchList_cons rfl subCert_147_ok
  rfl)))))))))))))))))))))

noncomputable def skel_61 : Cert := B skel_61_ps 113 subCert_148

theorem skel_61_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_NUM UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_DEN
      17 skel_61 [{ p := 19, e := 16, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 4, fixed := false }, { p := 5, e := 6, fixed := false }] 19 3 = true :=
  verifyCertWithCeiling_branchNext_ok (primes := skel_61_primes) rfl rfl rfl skel_61_ps_ok subCert_148_ok

noncomputable def skel_62 : Cert :=
  L 5 6 [(2, m8), (4, m8)] skel_61

theorem skel_62_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_NUM UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_DEN
      18 skel_62 [{ p := 19, e := 16, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 4, fixed := false }, { p := 5, e := 2, fixed := false }] 19 3 = true :=
  verifyCertWithCeiling_liftExp_ok (es' := [{ p := 19, e := 16, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 4, fixed := false }, { p := 5, e := 6, fixed := false }]) rfl skel_61_ok

noncomputable def skel_63 : Cert :=
  L 4 4 [(2, (cp 19))] skel_62

theorem skel_63_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_NUM UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_DEN
      19 skel_63 [{ p := 19, e := 16, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 2, fixed := false }] 19 3 = true :=
  verifyCertWithCeiling_liftExp_ok (es' := [{ p := 19, e := 16, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 4, fixed := false }, { p := 5, e := 2, fixed := false }]) rfl skel_62_ok

noncomputable def skel_64 : Cert :=
  L 3 16 [(2, m8), (4, (cp 5)), (6, m8), (8, (cp 19)), (10, m8), (12, (ct 1093)), (14, m8)] skel_63

theorem skel_64_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_NUM UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_DEN
      20 skel_64 [{ p := 19, e := 16, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 2, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 2, fixed := false }] 19 3 = true :=
  verifyCertWithCeiling_liftExp_ok (es' := [{ p := 19, e := 16, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 2, fixed := false }]) rfl skel_63_ok

noncomputable def skel_65 : Cert :=
  L 2 6 [(2, m8), (4, m8)] skel_64

theorem skel_65_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_NUM UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_DEN
      21 skel_65 [{ p := 19, e := 16, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 2, fixed := false }, { p := 11, e := 2, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 2, fixed := false }] 19 3 = true :=
  verifyCertWithCeiling_liftExp_ok (es' := [{ p := 19, e := 16, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 2, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 2, fixed := false }]) rfl skel_64_ok

noncomputable def skel_66 : Cert :=
  L 0 16 [(2, m8), (4, (ct 151)), (6, m8), (8, (ct 127)), (10, m8), (12, (ct 599)), (14, m8)] skel_65

theorem skel_66_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_NUM UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_DEN
      22 skel_66 [{ p := 19, e := 2, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 2, fixed := false }, { p := 11, e := 2, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 2, fixed := false }] 19 3 = true :=
  verifyCertWithCeiling_liftExp_ok (es' := [{ p := 19, e := 16, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 2, fixed := false }, { p := 11, e := 2, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 2, fixed := false }]) rfl skel_65_ok

noncomputable abbrev case_0_cert : Cert := subCert_0
theorem case_0_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      22 case_0_cert [{ p := 7, e := 2, fixed := false }, { p := 5, e := 2, fixed := false }] 19 7 = true := subCert_0_ok

noncomputable abbrev case_1_cert : Cert := subCert_1
theorem case_1_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      22 case_1_cert [{ p := 11, e := 2, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 2, fixed := false }] 19 6 = true := subCert_1_ok

noncomputable abbrev case_2_cert : Cert := subCert_2
theorem case_2_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      22 case_2_cert [{ p := 13, e := 2, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 2, fixed := false }] 19 6 = true := subCert_2_ok

noncomputable abbrev case_3_cert : Cert := skel_3
theorem case_3_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      22 case_3_cert [{ p := 13, e := 2, fixed := false }, { p := 11, e := 2, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 2, fixed := false }] 19 5 = true := skel_3_ok

noncomputable abbrev case_4_cert : Cert := subCert_6
theorem case_4_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      22 case_4_cert [{ p := 17, e := 2, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 2, fixed := false }] 19 6 = true := subCert_6_ok

noncomputable abbrev case_5_cert : Cert := subCert_7
theorem case_5_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      22 case_5_cert [{ p := 17, e := 2, fixed := false }, { p := 11, e := 2, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 2, fixed := false }] 19 5 = true := subCert_7_ok

noncomputable abbrev case_6_cert : Cert := subCert_8
theorem case_6_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      22 case_6_cert [{ p := 17, e := 2, fixed := false }, { p := 13, e := 2, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 2, fixed := false }] 19 5 = true := subCert_8_ok

noncomputable abbrev case_7_cert : Cert := skel_35
theorem case_7_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      22 case_7_cert [{ p := 17, e := 2, fixed := false }, { p := 13, e := 2, fixed := false }, { p := 11, e := 2, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 2, fixed := false }] 19 4 = true := skel_35_ok

noncomputable abbrev case_8_cert : Cert := subCert_86
theorem case_8_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_NUM UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_DEN
      22 case_8_cert [{ p := 19, e := 2, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 2, fixed := false }] 19 6 = true := subCert_86_ok

noncomputable abbrev case_9_cert : Cert := subCert_87
theorem case_9_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_NUM UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_DEN
      22 case_9_cert [{ p := 19, e := 2, fixed := false }, { p := 11, e := 2, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 2, fixed := false }] 19 5 = true := subCert_87_ok

noncomputable abbrev case_10_cert : Cert := subCert_88
theorem case_10_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_NUM UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_DEN
      22 case_10_cert [{ p := 19, e := 2, fixed := false }, { p := 13, e := 2, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 2, fixed := false }] 19 5 = true := subCert_88_ok

noncomputable abbrev case_11_cert : Cert := skel_42
theorem case_11_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_NUM UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_DEN
      22 case_11_cert [{ p := 19, e := 2, fixed := false }, { p := 13, e := 2, fixed := false }, { p := 11, e := 2, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 2, fixed := false }] 19 4 = true := skel_42_ok

noncomputable abbrev case_12_cert : Cert := subCert_105
theorem case_12_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_NUM UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_DEN
      22 case_12_cert [{ p := 19, e := 2, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 2, fixed := false }] 19 5 = true := subCert_105_ok

noncomputable abbrev case_13_cert : Cert := skel_48
theorem case_13_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_NUM UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_DEN
      22 case_13_cert [{ p := 19, e := 2, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 11, e := 2, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 2, fixed := false }] 19 4 = true := skel_48_ok

noncomputable abbrev case_14_cert : Cert := subCert_115
theorem case_14_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_NUM UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_DEN
      22 case_14_cert [{ p := 19, e := 2, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 2, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 2, fixed := false }] 19 4 = true := subCert_115_ok

noncomputable abbrev case_15_cert : Cert := skel_66
theorem case_15_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_NUM UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_DEN
      22 case_15_cert [{ p := 19, e := 2, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 2, fixed := false }, { p := 11, e := 2, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 2, fixed := false }] 19 3 = true := skel_66_ok

end UALBF.QPN.HagisCohen.Coprime3Omega10
