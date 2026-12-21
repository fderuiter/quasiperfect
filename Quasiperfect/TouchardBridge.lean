import Quasiperfect.TouchardQPN

/-!
# Touchard CRT Reachability Soundness Bridge

Exports the mod-24 `reachability_soundness` bridge together with partition-exact
and unconditional lifted Touchard CRT soundness theorems for search engines and
certificate verifiers:
- `reachability_soundness` (mod `24`)
- `reachability_soundness_mod_1296_of_3_dvd` (`3 ∣ N`)
- `reachability_soundness_mod_250000_of_5_dvd` (`5 ∣ N`)
- `reachability_soundness_mod_20250000_of_15_dvd` (`15 ∣ N`)
- `reachability_soundness_mod_3111696_of_21_dvd` (`21 ∣ N`)
- `reachability_soundness_mod_48620250000_of_105_dvd` (`105 ∣ N`)
- `reachability_soundness_mod_33_dvd` (`33 ∣ N`)
- `reachability_soundness_mod_240_of_coprime_15` (`gcd(N, 15) = 1`)
- `reachability_soundness_mod_1296` (unconditional `28 / 1296`)
- `reachability_soundness_mod_20250000` (unconditional `175028 / 20250000`)
-/

namespace UALBF.Engine.TouchardBridge

open UALBF
open NumberTheory.QuadraticObstruction
open UALBF.QPN.TouchardQPN

/-- Base mod-24 Touchard reachability soundness: if no suffix residue `r < 24` can lift
    `sigmaPrefix * r` to `3` or `19 (mod 24)`, then no quasiperfect completion exists. -/
@[ualbf_core_theorem]
theorem reachability_soundness {N sigmaPrefix sigmaSuffix : ℕ}
    (h_qpn : IsQuasiperfect N)
    (h_mul : sigma N = sigmaPrefix * sigmaSuffix)
    (h_unreach : ∀ r < 24, (sigmaPrefix * r) % 24 ≠ 3 ∧ (sigmaPrefix * r) % 24 ≠ 19) :
    False := by
  have h24 := qpn_sigma_mod_24 h_qpn
  have hmod : sigma N % 24 = (sigmaPrefix * (sigmaSuffix % 24)) % 24 := by
    rw [h_mul, Nat.mul_mod]
    simp
  rw [hmod] at h24
  have hbad := h_unreach (sigmaSuffix % 24) (Nat.mod_lt _ (by decide))
  rcases h24 with h3 | h19
  · exact hbad.1 h3
  · exact hbad.2 h19

/-- Partition `3 ∣ N` Touchard CRT reachability soundness modulo `1296`. -/
@[ualbf_core_theorem]
theorem reachability_soundness_mod_1296_of_3_dvd {N sigmaPrefix sigmaSuffix : ℕ}
    (h_qpn : IsQuasiperfect N) (h3 : 3 ∣ N)
    (h_mul : sigma N = sigmaPrefix * sigmaSuffix)
    (h_unreach : ∀ r < 1296, (sigmaPrefix * r) % 1296 ≠ 163) :
    False := by
  have h1296 := (qpn_touchard_mod_1296_of_3_dvd h_qpn h3).2
  have hmod : sigma N % 1296 = (sigmaPrefix * (sigmaSuffix % 1296)) % 1296 := by
    rw [h_mul, Nat.mul_mod]
    simp
  rw [hmod] at h1296
  exact h_unreach (sigmaSuffix % 1296) (Nat.mod_lt _ (by decide)) h1296

/-- Partition `5 ∣ N` Touchard CRT reachability soundness modulo `250000`. -/
@[ualbf_core_theorem]
theorem reachability_soundness_mod_250000_of_5_dvd {N sigmaPrefix sigmaSuffix : ℕ}
    (h_qpn : IsQuasiperfect N) (h5 : 5 ∣ N)
    (h_mul : sigma N = sigmaPrefix * sigmaSuffix)
    (h_unreach : ∀ r < 250000, (sigmaPrefix * r) % 250000 ≠ 31251) :
    False := by
  have h250000 := (qpn_touchard_mod_250000_of_5_dvd h_qpn h5).2
  have hmod : sigma N % 250000 = (sigmaPrefix * (sigmaSuffix % 250000)) % 250000 := by
    rw [h_mul, Nat.mul_mod]
    simp
  rw [hmod] at h250000
  exact h_unreach (sigmaSuffix % 250000) (Nat.mod_lt _ (by decide)) h250000

/-- Partition `15 ∣ N` Touchard CRT reachability soundness modulo `20250000`. -/
@[ualbf_core_theorem]
theorem reachability_soundness_mod_20250000_of_15_dvd {N sigmaPrefix sigmaSuffix : ℕ}
    (h_qpn : IsQuasiperfect N) (h15 : 15 ∣ N)
    (h_mul : sigma N = sigmaPrefix * sigmaSuffix)
    (h_unreach : ∀ r < 20250000, (sigmaPrefix * r) % 20250000 ≠ 2531251) :
    False := by
  have h20250000 := (qpn_touchard_mod_20250000_of_15_dvd h_qpn h15).2
  have hmod : sigma N % 20250000 = (sigmaPrefix * (sigmaSuffix % 20250000)) % 20250000 := by
    rw [h_mul, Nat.mul_mod]
    simp
  rw [hmod] at h20250000
  exact h_unreach (sigmaSuffix % 20250000) (Nat.mod_lt _ (by decide)) h20250000

/-- Partition `21 ∣ N` Touchard CRT reachability soundness modulo `3111696`. -/
@[ualbf_core_theorem]
theorem reachability_soundness_mod_3111696_of_21_dvd {N sigmaPrefix sigmaSuffix : ℕ}
    (h_qpn : IsQuasiperfect N) (h21 : 21 ∣ N)
    (h_mul : sigma N = sigmaPrefix * sigmaSuffix)
    (h_unreach : ∀ r < 3111696, (sigmaPrefix * r) % 3111696 ≠ 388963) :
    False := by
  have h3111696 := (qpn_touchard_mod_3111696_of_21_dvd h_qpn h21).2
  have hmod : sigma N % 3111696 = (sigmaPrefix * (sigmaSuffix % 3111696)) % 3111696 := by
    rw [h_mul, Nat.mul_mod]
    simp
  rw [hmod] at h3111696
  exact h_unreach (sigmaSuffix % 3111696) (Nat.mod_lt _ (by decide)) h3111696

/-- Partition `105 ∣ N` Touchard CRT reachability soundness modulo `48620250000`. -/
@[ualbf_core_theorem]
theorem reachability_soundness_mod_48620250000_of_105_dvd {N sigmaPrefix sigmaSuffix : ℕ}
    (h_qpn : IsQuasiperfect N) (h105 : 105 ∣ N)
    (h_mul : sigma N = sigmaPrefix * sigmaSuffix)
    (h_unreach : ∀ r < 48620250000, (sigmaPrefix * r) % 48620250000 ≠ 6077531251) :
    False := by
  have h486 := (qpn_touchard_mod_48620250000_of_105_dvd h_qpn h105).2
  have hmod : sigma N % 48620250000 = (sigmaPrefix * (sigmaSuffix % 48620250000)) % 48620250000 := by
    rw [h_mul, Nat.mul_mod]
    simp
  rw [hmod] at h486
  exact h_unreach (sigmaSuffix % 48620250000) (Nat.mod_lt _ (by decide)) h486

/-- Partition `33 ∣ N` Touchard CRT reachability soundness modulo `16 * 3^12 * 11^16`. -/
@[ualbf_core_theorem]
theorem reachability_soundness_mod_33_dvd {N sigmaPrefix sigmaSuffix : ℕ}
    (h_qpn : IsQuasiperfect N) (h33 : 33 ∣ N)
    (h_mul : sigma N = sigmaPrefix * sigmaSuffix)
    (h_unreach : ∀ r < 16 * 3 ^ 12 * 11 ^ 16,
      (sigmaPrefix * r) % (16 * 3 ^ 12 * 11 ^ 16) ≠ 2 * (3 ^ 12 * 11 ^ 16) + 1) :
    False := by
  have h33_mod := (qpn_touchard_mod_33_dvd h_qpn h33).2
  have hpos : 0 < 16 * 3 ^ 12 * 11 ^ 16 := by positivity
  have hmod :
      sigma N % (16 * 3 ^ 12 * 11 ^ 16) =
        (sigmaPrefix * (sigmaSuffix % (16 * 3 ^ 12 * 11 ^ 16))) % (16 * 3 ^ 12 * 11 ^ 16) := by
    rw [h_mul, Nat.mul_mod]
    simp
  rw [hmod] at h33_mod
  exact h_unreach (sigmaSuffix % (16 * 3 ^ 12 * 11 ^ 16)) (Nat.mod_lt _ hpos) h33_mod

/-- Partition `gcd(N, 15) = 1` Touchard CRT reachability soundness modulo `240`. -/
@[ualbf_core_theorem]
theorem reachability_soundness_mod_240_of_coprime_15 {N sigmaPrefix sigmaSuffix : ℕ}
    (h_qpn : IsQuasiperfect N) (hcop : Nat.Coprime N 15)
    (h_mul : sigma N = sigmaPrefix * sigmaSuffix)
    (h_unreach : ∀ r < 240, (sigmaPrefix * r) % 240 ≠ 3 ∧ (sigmaPrefix * r) % 240 ≠ 99) :
    False := by
  have h240 := (qpn_touchard_mod_240_of_coprime_15 h_qpn hcop).2
  have hmod : sigma N % 240 = (sigmaPrefix * (sigmaSuffix % 240)) % 240 := by
    rw [h_mul, Nat.mul_mod]
    simp
  rw [hmod] at h240
  have hbad := h_unreach (sigmaSuffix % 240) (Nat.mod_lt _ (by decide))
  rcases h240 with h3 | h99
  · exact hbad.1 h3
  · exact hbad.2 h99

/-- Unconditional Touchard CRT reachability soundness modulo `1296` (`28 / 1296` classes). -/
@[ualbf_core_theorem]
theorem reachability_soundness_mod_1296 {N sigmaPrefix sigmaSuffix : ℕ}
    (h_qpn : IsQuasiperfect N)
    (h_mul : sigma N = sigmaPrefix * sigmaSuffix)
    (h_unreach : ∀ r < 1296,
      ¬ ((sigmaPrefix * r) % 16 = 3 ∧
          ((sigmaPrefix * r) % 81 = 1 ∨ (sigmaPrefix * r) % 3 = 0))) :
    False := by
  have ⟨h16, h81⟩ := qpn_sigma_mod_1296_survival h_qpn
  set r := sigmaSuffix % 1296
  have hr_lt : r < 1296 := Nat.mod_lt _ (by decide)
  have h1296 : sigma N % 1296 = (sigmaPrefix * r) % 1296 := by
    rw [h_mul, Nat.mul_mod]
    simp [r]
  have h16' : (sigmaPrefix * r) % 16 = 3 := by
    rw [← Nat.mod_mod_of_dvd (sigmaPrefix * r) (by decide : 16 ∣ 1296), ← h1296,
      Nat.mod_mod_of_dvd (sigma N) (by decide : 16 ∣ 1296)]
    exact h16
  have h81' : (sigmaPrefix * r) % 81 = 1 ∨ (sigmaPrefix * r) % 3 = 0 := by
    rcases h81 with h1 | h0
    · left
      rw [← Nat.mod_mod_of_dvd (sigmaPrefix * r) (by decide : 81 ∣ 1296), ← h1296,
        Nat.mod_mod_of_dvd (sigma N) (by decide : 81 ∣ 1296)]
      exact h1
    · right
      rw [← Nat.mod_mod_of_dvd (sigmaPrefix * r) (by decide : 3 ∣ 1296), ← h1296,
        Nat.mod_mod_of_dvd (sigma N) (by decide : 3 ∣ 1296)]
      exact h0
  exact h_unreach r hr_lt ⟨h16', h81'⟩

/-- Unconditional Touchard CRT reachability soundness modulo `20250000` (`175028 / 20250000` classes). -/
@[ualbf_core_theorem]
theorem reachability_soundness_mod_20250000 {N sigmaPrefix sigmaSuffix : ℕ}
    (h_qpn : IsQuasiperfect N)
    (h_mul : sigma N = sigmaPrefix * sigmaSuffix)
    (h_unreach : ∀ r < 20250000,
      ¬ ((sigmaPrefix * r) % 16 = 3 ∧
          ((sigmaPrefix * r) % 81 = 1 ∨ (sigmaPrefix * r) % 3 = 0) ∧
          ((sigmaPrefix * r) % 15625 = 1 ∨ (sigmaPrefix * r) % 5 ∈ quadResiduesNonzero 5))) :
    False := by
  have ⟨h16, h81, h15625⟩ := qpn_sigma_mod_20250000_survival h_qpn
  set r := sigmaSuffix % 20250000
  have hr_lt : r < 20250000 := Nat.mod_lt _ (by decide)
  have hM : sigma N % 20250000 = (sigmaPrefix * r) % 20250000 := by
    rw [h_mul, Nat.mul_mod]
    simp [r]
  have h16' : (sigmaPrefix * r) % 16 = 3 := by
    rw [← Nat.mod_mod_of_dvd (sigmaPrefix * r) (by decide : 16 ∣ 20250000), ← hM,
      Nat.mod_mod_of_dvd (sigma N) (by decide : 16 ∣ 20250000)]
    exact h16
  have h81' : (sigmaPrefix * r) % 81 = 1 ∨ (sigmaPrefix * r) % 3 = 0 := by
    rcases h81 with h1 | h0
    · left
      rw [← Nat.mod_mod_of_dvd (sigmaPrefix * r) (by decide : 81 ∣ 20250000), ← hM,
        Nat.mod_mod_of_dvd (sigma N) (by decide : 81 ∣ 20250000)]
      exact h1
    · right
      rw [← Nat.mod_mod_of_dvd (sigmaPrefix * r) (by decide : 3 ∣ 20250000), ← hM,
        Nat.mod_mod_of_dvd (sigma N) (by decide : 3 ∣ 20250000)]
      exact h0
  have h15625' : (sigmaPrefix * r) % 15625 = 1 ∨ (sigmaPrefix * r) % 5 ∈ quadResiduesNonzero 5 := by
    rcases h15625 with h1 | hqr
    · left
      rw [← Nat.mod_mod_of_dvd (sigmaPrefix * r) (by decide : 15625 ∣ 20250000), ← hM,
        Nat.mod_mod_of_dvd (sigma N) (by decide : 15625 ∣ 20250000)]
      exact h1
    · right
      rw [← Nat.mod_mod_of_dvd (sigmaPrefix * r) (by decide : 5 ∣ 20250000), ← hM,
        Nat.mod_mod_of_dvd (sigma N) (by decide : 5 ∣ 20250000)]
      exact hqr
  exact h_unreach r hr_lt ⟨h16', h81', h15625'⟩

end UALBF.Engine.TouchardBridge
