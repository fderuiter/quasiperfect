import Quasiperfect.Kernel.ValuationOrderVerifier
/-!
# Pure-Kernel Certified 70-Prime Valuation Floor Table

Certifies all 70 improved prime valuation floors in `bounds_manifest.json` via
pure kernel `decide` (zero `native_decide`, zero `sorry`, zero custom axioms)
using the Layer 2 verifier soundness lemmas in
`Quasiperfect/Kernel/ValuationOrderVerifier.lean`, and exports the flagship
unconditional prime floors (`val_11_ge_16`, `val_19_ge_16`, `val_23_ge_4`,
`val_29_ge_22`, `val_37_ge_30`, `val_47_ge_6`).
-/

namespace UALBF.QPN.ValuationOrderCert

open UALBF
open UALBF.QPN.ValuationOrder

/-! ### Pure-Kernel Certification of All 70 Improved Manifest Primes -/

/-- Pure-kernel verification of all 70 improved prime floors in `bounds_manifest.json`
    (zero `native_decide`, zero `sorry`, zero custom axioms). -/
@[ualbf_core_theorem]
theorem improvedPrimeFloorTable_valid :
    checkFloorTable improvedPrimeFloorTable = true := by
  decide

/-- The certified improved floor table covers exactly 70 primes from `bounds_manifest.json`. -/
theorem improvedPrimeFloorTable_length :
    improvedPrimeFloorTable.length = 70 := by
  decide

/-- Master soundness theorem for the 70-prime improved valuation floor table. -/
@[ualbf_core_theorem]
theorem improvedPrimeFloorTable_sound :
    ∀ e ∈ improvedPrimeFloorTable, ∀ {N : ℕ}, IsQuasiperfect N → e.p ∈ N.primeFactors →
      e.floor ≤ N.factorization e.p :=
  checkFloorTable_sound improvedPrimeFloorTable improvedPrimeFloorTable_valid

/-- Lookup soundness for any `(p, floor)` certified in `improvedPrimeFloorTable`. -/
@[ualbf_core_theorem]
theorem hasFloor_improvedPrimeFloorTable_sound {p floor : ℕ}
    (h : hasFloor p floor improvedPrimeFloorTable = true)
    {N : ℕ} (h_qpn : IsQuasiperfect N) (hp : p ∈ N.primeFactors) :
    floor ≤ N.factorization p :=
  hasFloor_improvedPrimeFloorTable_sound_of_valid improvedPrimeFloorTable_valid h h_qpn hp

/-! ### Highlighted Exported Prime Valuation Floors -/

/-- Pure-kernel certified floor for `p = 11`: `11 ∣ N → v_11(N) ≥ 16`. -/
@[ualbf_core_theorem]
theorem val_11_ge_16 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_11 : 11 ∈ N.primeFactors) :
    N.factorization 11 ≥ 16 :=
  hasFloor_improvedPrimeFloorTable_sound (by decide) h_qpn h_11

/-- Pure-kernel certified floor for `p = 19`: `19 ∣ N → v_19(N) ≥ 16`. -/
@[ualbf_core_theorem]
theorem val_19_ge_16 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_19 : 19 ∈ N.primeFactors) :
    N.factorization 19 ≥ 16 :=
  hasFloor_improvedPrimeFloorTable_sound (by decide) h_qpn h_19

/-- Pure-kernel certified floor for `p = 23`: `23 ∣ N → v_23(N) ≥ 4`. -/
@[ualbf_core_theorem]
theorem val_23_ge_4 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_23 : 23 ∈ N.primeFactors) :
    N.factorization 23 ≥ 4 :=
  hasFloor_improvedPrimeFloorTable_sound (by decide) h_qpn h_23

/-- Pure-kernel certified floor for `p = 29`: `29 ∣ N → v_29(N) ≥ 22`. -/
@[ualbf_core_theorem]
theorem val_29_ge_22 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_29 : 29 ∈ N.primeFactors) :
    N.factorization 29 ≥ 22 :=
  hasFloor_improvedPrimeFloorTable_sound (by decide) h_qpn h_29

/-- Pure-kernel certified floor for `p = 37`: `37 ∣ N → v_37(N) ≥ 30`. -/
@[ualbf_core_theorem]
theorem val_37_ge_30 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_37 : 37 ∈ N.primeFactors) :
    N.factorization 37 ≥ 30 :=
  hasFloor_improvedPrimeFloorTable_sound (by decide) h_qpn h_37

/-- Pure-kernel certified floor for `p = 47`: `47 ∣ N → v_47(N) ≥ 6`. -/
@[ualbf_core_theorem]
theorem val_47_ge_6 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_47 : 47 ∈ N.primeFactors) :
    N.factorization 47 ≥ 6 :=
  hasFloor_improvedPrimeFloorTable_sound (by decide) h_qpn h_47

end UALBF.QPN.ValuationOrderCert
