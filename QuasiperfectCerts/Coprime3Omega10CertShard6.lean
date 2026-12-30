import Quasiperfect.Kernel.HagisCohenCore
import Quasiperfect.Constants
/-!
# Pure-Kernel Coprime-to-3 10-Factor Certificate Shard 6

Mathlib-free pure-kernel `rfl` certificate shard for `qpn_coprime_3_omega_ge_10`.
-/

namespace UALBF.QPN.HagisCohen.Coprime3Omega10

open UALBF.QPN.HagisCohen

private abbrev A := Cert.abundant
private abbrev D := Cert.deficient
private abbrev S := Cert.splitExp
private abbrev L := Cert.liftExp
private abbrev B := Cert.branchNext
private abbrev R := Cert.lastPrimeRange
private abbrev P := Cert.p5Sweep
private abbrev M := Cert.multilinearResolve
private abbrev EC5 := Cert.eulerCeiling
  UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM
  UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
private abbrev EC19 := Cert.eulerCeiling
  UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_NUM
  UALBF.Manifest.EULER_CEILING_COPRIME_3_DIV_19_DEN
private abbrev m8 := ExpWitness.mod8
private abbrev cp := ExpWitness.coprime
private abbrev ct := ExpWitness.cattaneo
private abbrev wC := P6Witness.comp
private abbrev wM := P6Witness.minExp
private abbrev w2 := P6Witness.split2
private abbrev wQ := P6Witness.modM
private abbrev wD := P6Witness.disc
private abbrev E := @BTree.empty (Nat × List (Nat × ExpWitness) × Cert)
private abbrev N := @BTree.node (Nat × List (Nat × ExpWitness) × Cert)

noncomputable def subCert_47 : Cert :=
  (L 0 18 [(14, (cp 11)), (16, (ct 647))] (B [(59, 12, [(2, m8), (4, (cp 11)), (6, m8), (8, (ct 3541)), (10, m8)], (S 6
  4 [] (R 86 86 []) (S 3 8 [(4, m8), (6, m8)] (S 6 10 [(6, (cp 29)), (8, (ct 37))] (R 113 112 []) (R 114 113 [])) (R 116
  116 [])))), (61, 6, [(2, m8), (4, m8)], (S 6 4 [] (R 82 82 []) (S 3 8 [(4, m8), (6, m8)] (R 106 106 []) (S 6 10 [(6,
  (cp 29)), (8, (ct 37))] (R 109 108 []) (S 7 16 [(8, (ct 31)), (10, m8), (12, m8), (14, (cp 11))] (R 109 108 []) (R 110
  109 [])))))), (67, 4, [(2, m8)], (S 6 4 [] (S 3 8 [(4, m8), (6, m8)] (R 73 72 []) (R 74 73 [])) (R 92 93 []))), (71,
  2, [], (S 6 4 [] (D [73] 74) (R 86 87 []))), (73, 2, [], (S 6 4 [] (D [79] 80) (S 3 8 [(4, m8), (6, m8)] (R 83 82 [])
  (R 84 84 []))))] 79 (D [79, 83] 84)))

theorem subCert_47_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      16 subCert_47 [{ p := 53, e := 14, fixed := false }, { p := 29, e := 18, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }] 53 2 = true := by decide

noncomputable def subCert_48 : Cert :=
  (B [(61, 6, [(2, m8), (4, m8)], (S 6 4 [] (S 3 8 [(4, m8), (6, m8)] (R 71 70 []) (R 72 71 [])) (S 3 8 [(4, m8), (6,
  m8)] (R 88 88 []) (R 90 90 [])))), (67, 4, [(2, m8)], (S 6 4 [] (D [71] 72) (S 3 8 [(4, m8), (6, m8)] (R 78 78 []) (R
  80 79 [])))), (71, 2, [], (S 6 4 [] (D [73] 74) (R 74 74 [])))] 73 (D [73, 79] 80))

theorem subCert_48_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      16 subCert_48 [{ p := 59, e := 12, fixed := false }, { p := 29, e := 18, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }] 59 2 = true := by decide

noncomputable def subCert_49 : Cert :=
  (B [(67, 4, [(2, m8)], (S 6 4 [] (D [71] 72) (R 75 76 [])))] 71 (D [71, 73] 74))

theorem subCert_49_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      16 subCert_49 [{ p := 61, e := 6, fixed := false }, { p := 29, e := 18, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }] 61 2 = true := by decide

noncomputable def subCert_50 : Cert :=
  (D [67, 71, 73] 74)

theorem subCert_50_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      16 subCert_50 [{ p := 29, e := 18, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }] 66 3 = true := by decide

noncomputable def subCert_51 : Cert :=
  EC5

theorem subCert_51_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      15 subCert_51 [{ p := 41, e := 2, fixed := false }, { p := 37, e := 18, fixed := false }, { p := 31, e := 2, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }] 41 1 = true := by decide

noncomputable def subCert_52 : Cert :=
  EC5

theorem subCert_52_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      15 subCert_52 [{ p := 43, e := 4, fixed := false }, { p := 37, e := 18, fixed := false }, { p := 31, e := 2, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }] 43 1 = true := by decide

noncomputable def subCert_53 : Cert :=
  (S 6 4 [] (S 3 8 [(4, m8), (6, m8)] (S 2 6 [(4, (cp 11))] (S 7 16 [(8, (cp 31)), (10, m8), (12, m8), (14, (cp 31))] (R
  742 741 []) (R 749 748 [])) (S 7 16 [(8, (cp 31)), (10, m8), (12, m8), (14, (cp 31))] (R 761 760 []) (R 768 767 [])))
  (S 2 6 [(4, (cp 11))] (S 7 16 [(8, (cp 31)), (10, m8), (12, m8), (14, (cp 31))] (R 873 872 []) (R 883 882 [])) (S 7 16
  [(8, (cp 31)), (10, m8), (12, m8), (14, (cp 31))] (R 900 899 []) (R 910 909 [])))) A)

theorem subCert_53_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      15 subCert_53 [{ p := 47, e := 6, fixed := false }, { p := 37, e := 18, fixed := false }, { p := 31, e := 2, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }] 47 1 = true := by decide

noncomputable def subCert_54 : Cert :=
  (S 6 4 [] (S 3 8 [(4, m8), (6, m8)] (R 264 266 []) (S 2 6 [(4, (cp 11))] (R 278 278 []) (S 7 16 [(8, (cp 31)), (10,
  m8), (12, m8), (14, (cp 31))] (R 281 280 []) (R 282 281 [])))) (S 3 8 [(4, m8), (6, m8)] (S 6 10 [(6, (ct 29)), (8,
  (cp 37))] (S 2 6 [(4, (cp 11))] (S 7 16 [(8, (cp 31)), (10, m8), (12, m8), (14, (cp 31))] (R 1056 1055 []) (R 1070
  1069 [])) (S 7 16 [(8, (cp 31)), (10, m8), (12, m8), (14, (cp 31))] (R 1095 1094 []) (R 1110 1109 []))) (S 2 6 [(4,
  (cp 11))] (S 7 16 [(8, (cp 31)), (10, m8), (12, m8), (14, (cp 31))] (R 1127 1126 []) (R 1143 1142 [])) (S 7 16 [(8,
  (cp 31)), (10, m8), (12, m8), (14, (cp 31))] (R 1171 1170 []) (R 1189 1188 [])))) (S 6 10 [(6, (ct 29)), (8, (cp 37))]
  (S 2 6 [(4, (cp 11))] (S 7 16 [(8, (cp 31)), (10, m8), (12, m8), (14, (cp 31))] (R 1344 1344 []) (R 1368 1367 [])) (S
  7 16 [(8, (cp 31)), (10, m8), (12, m8), (14, (cp 31))] (R 1408 1407 []) (R 1434 1433 []))) (S 2 6 [(4, (cp 11))] (S 7
  16 [(8, (cp 31)), (10, m8), (12, m8), (14, (cp 31))] (R 1461 1460 []) (R 1489 1488 [])) (S 7 16 [(8, (cp 31)), (10,
  m8), (12, m8), (14, (cp 31))] (R 1536 1536 []) (R 1567 1566 []))))))

theorem subCert_54_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      15 subCert_54 [{ p := 53, e := 14, fixed := false }, { p := 37, e := 18, fixed := false }, { p := 31, e := 2, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }] 53 1 = true := by decide

noncomputable def subCert_55 : Cert :=
  (S 6 4 [] (S 3 8 [(4, m8), (6, m8)] (R 175 175 []) (S 2 6 [(4, (cp 11))] (R 181 180 []) (R 182 181 []))) (S 3 8 [(4,
  m8), (6, m8)] (S 6 10 [(6, (ct 29)), (8, (cp 37))] (S 2 6 [(4, (cp 11))] (R 346 346 []) (R 350 350 [])) (S 2 6 [(4,
  (cp 11))] (S 7 16 [(8, (cp 31)), (10, m8), (12, m8), (14, (cp 31))] (R 353 352 []) (R 354 353 [])) (R 357 358 []))) (S
  6 10 [(6, (ct 29)), (8, (cp 37))] (S 2 6 [(4, (cp 11))] (R 372 372 []) (R 376 377 [])) (S 2 6 [(4, (cp 11))] (R 380
  381 []) (R 385 386 [])))))

theorem subCert_55_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      15 subCert_55 [{ p := 59, e := 12, fixed := false }, { p := 37, e := 18, fixed := false }, { p := 31, e := 2, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }] 59 1 = true := by decide

noncomputable def subCert_56 : Cert :=
  (S 6 4 [] (S 3 8 [(4, m8), (6, m8)] (R 159 159 []) (R 164 165 [])) (S 3 8 [(4, m8), (6, m8)] (S 6 10 [(6, (ct 29)),
  (8, (cp 37))] (R 289 292 []) (R 294 298 [])) (S 6 10 [(6, (ct 29)), (8, (cp 37))] (S 2 6 [(4, (cp 11))] (S 7 16 [(8,
  (cp 31)), (10, m8), (12, m8), (14, (cp 31))] (R 307 306 []) (R 309 308 [])) (S 7 16 [(8, (cp 31)), (10, m8), (12, m8),
  (14, (cp 31))] (R 311 310 []) (R 312 311 []))) (S 2 6 [(4, (cp 11))] (S 7 16 [(8, (cp 31)), (10, m8), (12, m8), (14,
  (cp 31))] (R 313 312 []) (R 314 313 [])) (S 7 16 [(8, (cp 31)), (10, m8), (12, m8), (14, (cp 31))] (R 316 315 []) (R
  318 317 []))))))

theorem subCert_56_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      15 subCert_56 [{ p := 61, e := 6, fixed := false }, { p := 37, e := 18, fixed := false }, { p := 31, e := 2, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }] 61 1 = true := by decide

noncomputable def subCert_57 : Cert :=
  (S 6 4 [] (S 3 8 [(4, m8), (6, m8)] (R 129 129 []) (R 132 132 [])) (S 3 8 [(4, m8), (6, m8)] (R 203 206 []) (S 6 10
  [(6, (ct 29)), (8, (cp 37))] (S 2 6 [(4, (cp 11))] (S 7 16 [(8, (cp 31)), (10, m8), (12, m8), (14, (cp 31))] (R 211
  210 []) (R 212 211 [])) (R 213 212 [])) (R 214 215 []))))

theorem subCert_57_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      15 subCert_57 [{ p := 67, e := 4, fixed := false }, { p := 37, e := 18, fixed := false }, { p := 31, e := 2, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }] 67 1 = true := by decide

noncomputable def subCert_58 : Cert :=
  (S 6 4 [] (R 116 119 []) (S 3 8 [(4, m8), (6, m8)] (S 6 10 [(6, (ct 29)), (8, (cp 37))] (S 2 6 [(4, (cp 11))] (R 173
  172 []) (R 174 173 [])) (R 175 175 [])) (S 6 10 [(6, (ct 29)), (8, (cp 37))] (S 2 6 [(4, (cp 11))] (S 7 16 [(8, (cp
  31)), (10, m8), (12, m8), (14, (cp 71))] (R 179 178 []) (R 180 179 [])) (R 180 180 [])) (S 2 6 [(4, (cp 11))] (S 7 16
  [(8, (cp 31)), (10, m8), (12, m8), (14, (cp 71))] (R 181 180 []) (R 182 181 [])) (R 182 182 [])))))

theorem subCert_58_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      15 subCert_58 [{ p := 71, e := 2, fixed := false }, { p := 37, e := 18, fixed := false }, { p := 31, e := 2, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }] 71 1 = true := by decide

noncomputable def subCert_59 : Cert :=
  (S 6 4 [] (S 3 8 [(4, m8), (6, m8)] (R 111 111 []) (R 114 113 [])) (S 3 8 [(4, m8), (6, m8)] (S 6 10 [(6, (ct 29)),
  (8, (cp 37))] (R 162 162 []) (R 164 164 [])) (R 168 170 [])))

theorem subCert_59_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      15 subCert_59 [{ p := 73, e := 2, fixed := false }, { p := 37, e := 18, fixed := false }, { p := 31, e := 2, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }] 73 1 = true := by decide

noncomputable def subCert_60 : Cert :=
  (S 6 4 [] (S 3 8 [(4, m8), (6, m8)] (R 100 99 []) (R 102 101 [])) (S 3 8 [(4, m8), (6, m8)] (S 6 10 [(6, (ct 29)), (8,
  (cp 37))] (S 2 6 [(4, (cp 11))] (R 139 138 []) (S 7 16 [(8, (cp 31)), (10, m8), (12, m8), (14, (cp 31))] (R 139 138
  []) (R 140 139 []))) (R 140 140 [])) (R 143 144 [])))

theorem subCert_60_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      15 subCert_60 [{ p := 79, e := 4, fixed := false }, { p := 37, e := 18, fixed := false }, { p := 31, e := 2, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }] 79 1 = true := by decide

noncomputable def subCert_61 : Cert :=
  (S 6 4 [] (R 94 95 []) (S 3 8 [(4, m8), (6, m8)] (R 128 129 []) (S 6 10 [(6, (ct 29)), (8, (cp 37))] (S 2 6 [(4, (cp
  11))] (S 7 16 [(8, (cp 31)), (10, m8), (12, m8), (14, (cp 31))] (R 131 130 []) (R 132 131 [])) (R 132 131 [])) (R 132
  132 []))))

theorem subCert_61_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      15 subCert_61 [{ p := 83, e := 4, fixed := false }, { p := 37, e := 18, fixed := false }, { p := 31, e := 2, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }] 83 1 = true := by decide

noncomputable def subCert_62 : Cert :=
  (S 6 4 [] (D [97] 98) (R 116 119 []))

theorem subCert_62_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      15 subCert_62 [{ p := 89, e := 2, fixed := false }, { p := 37, e := 18, fixed := false }, { p := 31, e := 2, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }] 89 1 = true := by decide

noncomputable def subCert_63 : Cert :=
  (S 6 4 [] (D [101] 102) (S 3 8 [(4, m8), (6, m8)] (R 105 105 []) (S 6 10 [(6, (ct 29)), (8, (cp 37))] (S 2 6 [(4, (cp
  11))] (R 107 106 []) (S 7 16 [(8, (cp 31)), (10, m8), (12, m8), (14, (cp 31))] (R 107 106 []) (R 108 107 []))) (R 108
  107 []))))

theorem subCert_63_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      15 subCert_63 [{ p := 97, e := 2, fixed := false }, { p := 37, e := 18, fixed := false }, { p := 31, e := 2, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }] 97 1 = true := by decide

noncomputable def subCert_64 : Cert :=
  (S 6 4 [] (D [103] 104) (S 3 8 [(4, m8), (6, m8)] (D [103] 104) (S 6 10 [(6, (ct 29)), (8, (cp 37))] (D [103] 104) (S
  2 6 [(4, (cp 11))] (D [103] 104) (R 104 103 [])))))

theorem subCert_64_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      15 subCert_64 [{ p := 101, e := 8, fixed := false }, { p := 37, e := 18, fixed := false }, { p := 31, e := 2, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }] 101 1 = true := by decide

noncomputable def subCert_65 : Cert :=
  (D [103, 107] 108)

theorem subCert_65_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      15 subCert_65 [{ p := 37, e := 18, fixed := false }, { p := 31, e := 2, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }] 102 2 = true := by decide

noncomputable def subCert_66 : Cert :=
  (S 6 4 [] (S 3 8 [(4, m8), (6, m8)] (S 2 6 [(4, (cp 11))] (S 1 14 [(4, m8), (6, m8), (8, (ct 487)), (10, (ct 23)),
  (12, m8)] (S 7 16 [(8, (cp 31)), (10, m8), (12, m8), (14, (cp 31))] (R 490 489 []) (R 493 492 [])) (R 493 495 [])) (S
  1 14 [(4, m8), (6, m8), (8, (ct 487)), (10, (ct 23)), (12, m8)] (S 7 16 [(8, (cp 31)), (10, m8), (12, m8), (14, (cp
  31))] (R 498 497 []) (R 501 500 [])) (S 7 16 [(8, (cp 31)), (10, m8), (12, m8), (14, (cp 31))] (R 501 500 []) (R 505
  504 [])))) (S 2 6 [(4, (cp 11))] (S 1 14 [(4, m8), (6, m8), (8, (ct 487)), (10, (ct 23)), (12, m8)] (R 544 546 []) (R
  548 551 [])) (S 1 14 [(4, m8), (6, m8), (8, (ct 487)), (10, (ct 23)), (12, m8)] (S 7 16 [(8, (cp 31)), (10, m8), (12,
  m8), (14, (cp 31))] (R 554 553 []) (R 558 557 [])) (R 558 561 [])))) A)

theorem subCert_66_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      16 subCert_66 [{ p := 43, e := 4, fixed := false }, { p := 41, e := 2, fixed := false }, { p := 31, e := 2, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }] 43 1 = true := by decide

noncomputable def subCert_67 : Cert :=
  (S 6 4 [] (S 3 8 [(4, m8), (6, m8)] (R 247 249 []) (S 2 6 [(4, (cp 11))] (R 260 260 []) (S 1 14 [(4, m8), (6, m8), (8,
  (ct 487)), (10, (ct 23)), (12, m8)] (R 262 262 []) (S 7 16 [(8, (cp 31)), (10, m8), (12, m8), (14, (cp 31))] (R 263
  262 []) (R 264 263 []))))) (S 3 8 [(4, m8), (6, m8)] (S 6 10 [(6, (ct 29)), (8, (ct 37))] (S 2 6 [(4, (cp 11))] (S 1
  14 [(4, m8), (6, m8), (8, (ct 487)), (10, (ct 23)), (12, m8)] (S 7 16 [(8, (cp 31)), (10, m8), (12, m8), (14, (cp
  31))] (R 827 826 []) (R 836 835 [])) (S 7 16 [(8, (cp 31)), (10, m8), (12, m8), (14, (cp 31))] (R 837 836 []) (R 846
  845 []))) (S 1 14 [(4, m8), (6, m8), (8, (ct 487)), (10, (ct 23)), (12, m8)] (S 7 16 [(8, (cp 31)), (10, m8), (12,
  m8), (14, (cp 31))] (R 850 849 []) (R 860 859 [])) (S 7 16 [(8, (cp 31)), (10, m8), (12, m8), (14, (cp 31))] (R 861
  860 []) (R 871 870 [])))) (S 2 6 [(4, (cp 11))] (S 1 14 [(4, m8), (6, m8), (8, (ct 487)), (10, (ct 23)), (12, m8)] (S
  7 16 [(8, (cp 31)), (10, m8), (12, m8), (14, (cp 31))] (R 870 869 []) (R 879 878 [])) (S 7 16 [(8, (cp 31)), (10, m8),
  (12, m8), (14, (cp 31))] (R 881 880 []) (R 891 890 []))) (S 1 14 [(4, m8), (6, m8), (8, (ct 487)), (10, (ct 23)), (12,
  m8)] (R 896 905 []) (S 7 16 [(8, (cp 31)), (10, m8), (12, m8), (14, (cp 31))] (R 907 906 []) (R 918 917 []))))) (S 6
  10 [(6, (ct 29)), (8, (ct 37))] (S 2 6 [(4, (cp 11))] (S 1 14 [(4, m8), (6, m8), (8, (ct 487)), (10, (ct 23)), (12,
  m8)] (S 7 16 [(8, (cp 31)), (10, m8), (12, m8), (14, (cp 31))] (R 994 993 []) (R 1007 1006 [])) (S 7 16 [(8, (cp 31)),
  (10, m8), (12, m8), (14, (cp 31))] (R 1008 1007 []) (R 1022 1021 []))) (S 1 14 [(4, m8), (6, m8), (8, (ct 487)), (10,
  (ct 23)), (12, m8)] (S 7 16 [(8, (cp 31)), (10, m8), (12, m8), (14, (cp 31))] (R 1028 1027 []) (R 1042 1041 [])) (S 7
  16 [(8, (cp 31)), (10, m8), (12, m8), (14, (cp 31))] (R 1044 1043 []) (R 1058 1057 [])))) (S 2 6 [(4, (cp 11))] (S 1
  14 [(4, m8), (6, m8), (8, (ct 487)), (10, (ct 23)), (12, m8)] (S 7 16 [(8, (cp 31)), (10, m8), (12, m8), (14, (cp
  31))] (R 1056 1055 []) (R 1071 1070 [])) (S 7 16 [(8, (cp 31)), (10, m8), (12, m8), (14, (cp 31))] (R 1073 1072 []) (R
  1088 1087 []))) (S 1 14 [(4, m8), (6, m8), (8, (ct 487)), (10, (ct 23)), (12, m8)] (S 7 16 [(8, (cp 31)), (10, m8),
  (12, m8), (14, (cp 31))] (R 1095 1094 []) (R 1110 1109 [])) (S 7 16 [(8, (cp 31)), (10, m8), (12, m8), (14, (cp 31))]
  (R 1113 1112 []) (R 1129 1128 [])))))))

theorem subCert_67_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      16 subCert_67 [{ p := 47, e := 6, fixed := false }, { p := 41, e := 2, fixed := false }, { p := 31, e := 2, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }] 47 1 = true := by decide

noncomputable def subCert_68 : Cert :=
  (S 6 4 [] (S 3 8 [(4, m8), (6, m8)] (R 154 155 []) (R 159 160 [])) (S 3 8 [(4, m8), (6, m8)] (S 6 10 [(6, (ct 29)),
  (8, (ct 37))] (S 2 6 [(4, (cp 11))] (R 274 275 []) (S 1 14 [(4, m8), (6, m8), (8, (ct 487)), (10, (ct 23)), (12, m8)]
  (R 276 276 []) (S 7 16 [(8, (cp 31)), (10, m8), (12, m8), (14, (cp 31))] (R 277 276 []) (R 278 277 [])))) (S 2 6 [(4,
  (cp 11))] (R 278 279 []) (S 1 14 [(4, m8), (6, m8), (8, (ct 487)), (10, (ct 23)), (12, m8)] (S 7 16 [(8, (cp 31)),
  (10, m8), (12, m8), (14, (cp 31))] (R 281 280 []) (R 282 281 [])) (R 282 282 [])))) (S 6 10 [(6, (ct 29)), (8, (ct
  37))] (S 2 6 [(4, (cp 11))] (R 290 291 []) (S 1 14 [(4, m8), (6, m8), (8, (ct 487)), (10, (ct 23)), (12, m8)] (R 292
  292 []) (R 294 294 []))) (R 295 299 []))))

theorem subCert_68_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      16 subCert_68 [{ p := 53, e := 14, fixed := false }, { p := 41, e := 2, fixed := false }, { p := 31, e := 2, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }] 53 1 = true := by decide

noncomputable def subCert_69 : Cert :=
  (S 6 4 [] (R 119 122 []) (S 3 8 [(4, m8), (6, m8)] (S 6 10 [(6, (ct 29)), (8, (ct 37))] (S 2 6 [(4, (cp 11))] (S 1 14
  [(4, m8), (6, m8), (8, (ct 487)), (10, (ct 23)), (12, m8)] (R 179 178 []) (S 7 16 [(8, (cp 31)), (10, m8), (12, m8),
  (14, (cp 31))] (R 179 178 []) (R 180 179 []))) (R 180 180 [])) (S 2 6 [(4, (cp 11))] (S 1 14 [(4, m8), (6, m8), (8,
  (ct 487)), (10, (ct 23)), (12, m8)] (R 181 180 []) (S 7 16 [(8, (cp 31)), (10, m8), (12, m8), (14, (cp 31))] (R 181
  180 []) (R 182 181 []))) (R 182 182 []))) (R 186 189 [])))

theorem subCert_69_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      16 subCert_69 [{ p := 59, e := 12, fixed := false }, { p := 41, e := 2, fixed := false }, { p := 31, e := 2, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }] 59 1 = true := by decide

noncomputable def subCert_70 : Cert :=
  (S 6 4 [] (S 3 8 [(4, m8), (6, m8)] (R 112 111 []) (R 114 114 [])) (S 3 8 [(4, m8), (6, m8)] (S 6 10 [(6, (ct 29)),
  (8, (ct 37))] (S 2 6 [(4, (cp 11))] (R 163 162 []) (S 1 14 [(4, m8), (6, m8), (8, (ct 487)), (10, (ct 23)), (12, m8)]
  (S 7 16 [(8, (cp 31)), (10, m8), (12, m8), (14, (cp 31))] (R 163 162 []) (R 164 163 [])) (R 164 163 []))) (R 164 165
  [])) (R 168 171 [])))

theorem subCert_70_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      16 subCert_70 [{ p := 61, e := 6, fixed := false }, { p := 41, e := 2, fixed := false }, { p := 31, e := 2, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }] 61 1 = true := by decide

noncomputable def subCert_71 : Cert :=
  (S 6 4 [] (S 3 8 [(4, m8), (6, m8)] (R 96 95 []) (R 98 97 [])) (S 3 8 [(4, m8), (6, m8)] (S 6 10 [(6, (ct 29)), (8,
  (ct 37))] (S 2 6 [(4, (cp 11))] (S 1 14 [(4, m8), (6, m8), (8, (ct 487)), (10, (ct 23)), (12, m8)] (R 131 130 []) (S 7
  16 [(8, (cp 31)), (10, m8), (12, m8), (14, (cp 31))] (R 131 130 []) (R 132 131 []))) (R 132 131 [])) (R 132 132 []))
  (R 135 136 [])))

theorem subCert_71_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      16 subCert_71 [{ p := 67, e := 4, fixed := false }, { p := 41, e := 2, fixed := false }, { p := 31, e := 2, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }] 67 1 = true := by decide

noncomputable def subCert_72 : Cert :=
  (S 6 4 [] (S 3 8 [(4, m8), (6, m8)] (R 89 88 []) (R 90 90 [])) (R 118 122 []))

theorem subCert_72_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      16 subCert_72 [{ p := 71, e := 2, fixed := false }, { p := 41, e := 2, fixed := false }, { p := 31, e := 2, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }] 71 1 = true := by decide

noncomputable def subCert_73 : Cert :=
  (S 6 4 [] (R 86 87 []) (S 3 8 [(4, m8), (6, m8)] (S 6 10 [(6, (ct 29)), (8, (ct 37))] (S 2 6 [(4, (cp 11))] (R 113 112
  []) (S 1 14 [(4, m8), (6, m8), (8, (ct 487)), (10, (ct 23)), (12, m8)] (S 7 16 [(8, (cp 31)), (10, m8), (12, m8), (14,
  (cp 31))] (R 113 112 []) (R 114 113 [])) (R 114 113 []))) (R 114 114 [])) (R 116 116 [])))

theorem subCert_73_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      16 subCert_73 [{ p := 73, e := 2, fixed := false }, { p := 41, e := 2, fixed := false }, { p := 31, e := 2, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }] 73 1 = true := by decide

noncomputable def subCert_74 : Cert :=
  (S 6 4 [] (D [83] 84) (S 3 8 [(4, m8), (6, m8)] (S 6 10 [(6, (ct 29)), (8, (ct 37))] (S 2 6 [(4, (cp 11))] (R 101 100
  []) (R 102 101 [])) (R 102 101 [])) (S 6 10 [(6, (ct 29)), (8, (ct 37))] (S 2 6 [(4, (cp 11))] (S 1 14 [(4, m8), (6,
  m8), (8, (ct 487)), (10, (ct 23)), (12, m8)] (R 103 102 []) (S 7 16 [(8, (cp 31)), (10, m8), (12, m8), (14, (cp 31))]
  (R 103 102 []) (R 104 103 []))) (R 104 103 [])) (R 104 104 []))))

theorem subCert_74_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      16 subCert_74 [{ p := 79, e := 4, fixed := false }, { p := 41, e := 2, fixed := false }, { p := 31, e := 2, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }] 79 1 = true := by decide

noncomputable def subCert_75 : Cert :=
  (S 6 4 [] (D [89] 90) (S 3 8 [(4, m8), (6, m8)] (R 95 95 []) (S 6 10 [(6, (ct 29)), (8, (ct 37))] (S 2 6 [(4, (cp
  11))] (R 97 96 []) (R 98 97 [])) (R 98 97 []))))

theorem subCert_75_ok :
    verifyCertWithCeiling UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_NUM UALBF.Manifest.EULER_CEILING_DIV_5_COPRIME_3_DEN
      16 subCert_75 [{ p := 83, e := 4, fixed := false }, { p := 41, e := 2, fixed := false }, { p := 31, e := 2, fixed := false }, { p := 17, e := 2, fixed := false }, { p := 13, e := 6, fixed := false }, { p := 11, e := 16, fixed := false }, { p := 7, e := 2, fixed := false }, { p := 5, e := 6, fixed := false }] 83 1 = true := by decide

end UALBF.QPN.HagisCohen.Coprime3Omega10
