import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Quasiperfect.Kernel.Div3Omega22Core
import Quasiperfect.Kernel.Div15ConfigBVerifier.Helpers
import Quasiperfect.Kernel.Div15ConfigBVerifier.Sweeps
/-!
# Pure-Kernel Refutation of `3 ∣ N, 5 ∤ N, ω(N) = 8, q_2 = 43`

Parameterized soundness bridge for the sole remaining arithmetic configuration in the
`3 ∣ N, 5 ∤ N, ω(N) = 8, Ω(N) = 22` branch
(`N = 3^4 * 7^4 * 43^4 * 17^2 * p_1^2 * p_2^2 * p_3^2 * p_4^2`), accepting
`checkDiv3Omega22 .full = true` evaluated in Layer 3 (`QuasiperfectCerts/Div3Omega22CertAssembly.lean`).

Zero `sorry`, zero custom axioms, zero `native_decide`.
-/

namespace UALBF.QPN.Div3Omega22

open UALBF
open NumberTheory.Arithmetic
open NumberTheory.ReflectivePrimitives hiding cond_eq_ite
open UALBF.QPN.Div15Omega20
open UALBF.QPN.Div15ConfigB

private lemma memP2SpecList_sound {p1 : ℕ} :
    ∀ xs : List (ℕ × ℕ × List ℕ), memP2SpecList p1 xs = true →
      ∃ hi allowed, (p1, hi, allowed) ∈ xs
  | [], h => by simp [memP2SpecList] at h
  | (a, hi, al) :: tl, h => by
    unfold memP2SpecList at h
    simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, Nat.beq_eq] at h
    split at h
    · rename_i heq; subst heq; exact ⟨hi, al, by simp⟩
    · obtain ⟨hi', al', hm⟩ := memP2SpecList_sound tl h
      exact ⟨hi', al', by simp [hm]⟩

private lemma checkP1CoverList_sound :
    ∀ xs : List ℕ, checkP1CoverList xs = true →
      ∀ x ∈ xs, ∃ hi allowed, (x, hi, allowed) ∈ p2Specs
  | [], _, _, hm => by simp at hm
  | hd :: tl, h, x, hm => by
    unfold checkP1CoverList at h; rw [NumberTheory.ReflectivePrimitives.cond_eq_ite] at h
    split at h
    · rename_i hhd
      rcases List.mem_cons.mp hm with rfl | htl
      · exact memP2SpecList_sound p2Specs hhd
      · exact checkP1CoverList_sound tl h x htl
    · simp at h

private lemma checkP2CoverageList_sound {p1 : ℕ} :
    ∀ ys : List ℕ, checkP2CoverageList p1 ys = true →
      ∀ y ∈ ys, ∃ p3_hi, (p1, y, p3_hi) ∈ allPairs
  | [], _, _, hm => by simp at hm
  | hd :: tl, h, y, hm => by
    unfold checkP2CoverageList at h; rw [NumberTheory.ReflectivePrimitives.cond_eq_ite] at h
    split at h
    · rename_i hhd
      rcases List.mem_cons.mp hm with rfl | htl
      · exact (memTripleList_iff allPairs).mp hhd
      · exact checkP2CoverageList_sound tl h y htl
    · simp at h

private lemma checkP2SpecsCover_sound :
    ∀ xs : List (ℕ × ℕ × List ℕ), checkP2SpecsCover xs = true →
      ∀ e ∈ xs, ∀ y ∈ e.2.2, ∃ p3_hi, (e.1, y, p3_hi) ∈ allPairs
  | [], _, _, hm => by simp at hm
  | (p1, hi, p2s) :: tl, h, e, hm => by
    unfold checkP2SpecsCover at h; rw [NumberTheory.ReflectivePrimitives.cond_eq_ite] at h
    split at h
    · rename_i hhd
      rcases List.mem_cons.mp hm with rfl | htl
      · exact checkP2CoverageList_sound p2s hhd
      · exact checkP2SpecsCover_sound tl h e htl
    · simp at h

private lemma checkP1Range_sound {allowed : List ℕ} {hi : ℕ} :
    ∀ steps m0, checkP1Range allowed hi steps m0 = true →
      ∀ m, m0 ≤ m → m < m0 + steps → checkP1Mod24Step allowed hi m = true
  | 0, _, _, _, hlo, hhi => by omega
  | steps + 1, m0, h, m, hlo, hhi => by
    unfold checkP1Range at h
    simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_add_eq] at h
    split at h
    · rename_i hm0
      by_cases hm : m = m0
      · subst hm; exact hm0
      · exact checkP1Range_sound steps (m0 + 1) h m (by omega) (by omega)
    · simp at h

private lemma checkP1Mod24Step_sound {allowed : List ℕ} {hi m p : ℕ}
    (hstep : checkP1Mod24Step allowed hi m = true)
    (hlo : 17 < p) (hhi : p ≤ hi) (hmod : p = 24 * m + 17 ∨ p = 24 * m + 23) :
    checkP1Cand allowed p = true := by
  unfold checkP1Mod24Step at hstep
  simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_mul_eq, nat_add_eq,
    Nat.ble_eq, Nat.blt_eq] at hstep
  rcases hmod with rfl | rfl <;> (split_ifs at hstep <;> omega)

private lemma checkP1UpperBound_sound {p1 p2 p3 p4 hi : ℕ}
    (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (heq : S0 * (p1 * p1 + p1 + 1) * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) * (p4 * p4 + p4 + 1) =
      2 * (N0 * (p1 * p1) * (p2 * p2) * (p3 * p3) * (p4 * p4)) + 1)
    (hchk : checkP1UpperBound hi = true) : p1 ≤ hi := by
  by_contra hgt
  have hu1 : hi + 1 ≤ p1 := by omega
  have hu2 : hi + 1 ≤ p2 := by omega
  have hu3 : hi + 1 ≤ p3 := by omega
  have hu4 : hi + 1 ≤ p4 := by omega
  unfold checkP1UpperBound at hchk
  simp only [nat_add_eq, nat_mul_eq, Nat.ble_eq] at hchk
  set u := hi + 1
  have hu_pos : 0 < (u * u * (u * u)) * (u * u * (u * u)) := by positivity
  have d1 := quad_ratio_decreasing hu1
  have d2 := quad_ratio_decreasing hu2
  have d3 := quad_ratio_decreasing hu3
  have d4 := quad_ratio_decreasing hu4
  have hprod :
      S0 * (p1 * p1 + p1 + 1) * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) * (p4 * p4 + p4 + 1) *
          ((u * u * (u * u)) * (u * u * (u * u))) ≤
        2 * (N0 * (p1 * p1) * (p2 * p2) * (p3 * p3) * (p4 * p4)) *
          ((u * u * (u * u)) * (u * u * (u * u))) := by
    calc S0 * (p1 * p1 + p1 + 1) * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) * (p4 * p4 + p4 + 1) *
            ((u * u * (u * u)) * (u * u * (u * u)))
        = S0 * ((p1 * p1 + p1 + 1) * (u * u)) * ((p2 * p2 + p2 + 1) * (u * u)) *
            ((p3 * p3 + p3 + 1) * (u * u)) * ((p4 * p4 + p4 + 1) * (u * u)) := by ring
      _ ≤ S0 * ((u * u + u + 1) * (p1 * p1)) * ((u * u + u + 1) * (p2 * p2)) *
            ((u * u + u + 1) * (p3 * p3)) * ((u * u + u + 1) * (p4 * p4)) := by gcongr
      _ = (S0 * (((u * u + u + 1) * (u * u + u + 1)) * ((u * u + u + 1) * (u * u + u + 1)))) *
            (p1 * p1 * (p2 * p2) * (p3 * p3) * (p4 * p4)) := by ring
      _ ≤ (2 * N0 * ((u * u * (u * u)) * (u * u * (u * u)))) *
            (p1 * p1 * (p2 * p2) * (p3 * p3) * (p4 * p4)) := Nat.mul_le_mul_right _ hchk
      _ = 2 * (N0 * (p1 * p1) * (p2 * p2) * (p3 * p3) * (p4 * p4)) *
            ((u * u * (u * u)) * (u * u * (u * u))) := by ring
  rw [heq] at hprod; nlinarith

private lemma checkP2SpecsAll_sound :
    ∀ xs : List (ℕ × ℕ × List ℕ), checkP2SpecsAll xs = true → ∀ e ∈ xs, checkP2SpecEntry e = true
  | [], _, _, hm => by simp at hm
  | hd :: tl, h, e, hm => by
    unfold checkP2SpecsAll at h; rw [NumberTheory.ReflectivePrimitives.cond_eq_ite] at h
    split at h
    · rename_i hhd
      rcases List.mem_cons.mp hm with rfl | htl
      · exact hhd
      · exact checkP2SpecsAll_sound tl h e htl
    · simp at h

private lemma checkPairsList_sound :
    ∀ xs : List (ℕ × ℕ × ℕ), checkPairsList xs = true → ∀ e ∈ xs, checkPairFull e = true
  | [], _, _, hm => by simp at hm
  | hd :: tl, h, e, hm => by
    unfold checkPairsList at h; rw [NumberTheory.ReflectivePrimitives.cond_eq_ite] at h
    split at h
    · rename_i hhd
      rcases List.mem_cons.mp hm with rfl | htl
      · exact hhd
      · exact checkPairsList_sound tl h e htl
    · simp at h

/-- Pure-kernel refutation of `N = 3^4 * 7^4 * 43^4 * 17^2 * p_1^2 * p_2^2 * p_3^2 * p_4^2`,
    parameterized by `h_cert : checkDiv3Omega22 .full = true`. -/
theorem div3_omega8_q43_refuted (h_cert : checkDiv3Omega22 .full = true) {p1 p2 p3 p4 : ℕ}
    (hp1_p : p1.Prime) (hp2_p : p2.Prime)
    (hmod1 : p1 % 24 = 17 ∨ p1 % 24 = 23) (hmod2 : p2 % 24 = 17 ∨ p2 % 24 = 23)
    (hmod3 : p3 % 24 = 17 ∨ p3 % 24 = 23)
    (htab1 : isTableExcluded p1 = false) (htab2 : isTableExcluded p2 = false)
    (h17_1 : 17 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (hmain :
      S0 * (p1 * p1 + p1 + 1) * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) * (p4 * p4 + p4 + 1) =
        2 * (N0 * (p1 * p1) * (p2 * p2) * (p3 * p3) * (p4 * p4)) + 1) : False := by
  unfold checkDiv3Omega22 at h_cert
  simp only [Bool.and_eq_true] at h_cert
  obtain ⟨⟨⟨⟨hp1_chk, hp1_cov⟩, hp2_specs⟩, hp2_cov⟩, hpairs⟩ := h_cert
  have hN0_pos : 0 < N0 := by unfold N0; omega
  have hS0_ge2 : 2 ≤ S0 := by unfold S0; omega
  unfold checkP1All at hp1_chk; simp only [Bool.and_eq_true] at hp1_chk
  have hp1_le : p1 ≤ 74 := checkP1UpperBound_sound h12 h23 h34 hmain hp1_chk.1
  have hstep1 := checkP1Range_sound 4 0 hp1_chk.2 (p1 / 24) (by omega) (by omega)
  have hcand1 := checkP1Mod24Step_sound hstep1 h17_1 hp1_le (by omega)
  unfold checkP1Cand at hcand1
  simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_mul_eq, nat_add_eq,
    Nat.ble_eq] at hcand1
  have hnc1 : isComposite p1 = false := by
    cases hc : isComposite p1 <;> [rfl; exact absurd hp1_p (not_prime_of_isComposite hc)]
  simp only [hnc1, htab1, Bool.false_eq_true, ↓reduceIte] at hcand1
  by_cases hov1 : 2 * (N0 * (p1 * p1)) ≤ S0 * (p1 * p1 + p1 + 1)
  · exact overflow_3_contra (Nat.mul_pos hN0_pos (Nat.mul_pos (by omega) (by omega)))
      (by omega) (by omega) (by omega)
      (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos (by omega) (by omega)) hov1 hmain
  · simp only [hov1, ↓reduceIte] at hcand1
    have hp1_mem : p1 ∈ p1Candidates := (memNatList_iff p1Candidates).mp hcand1
    obtain ⟨p2_hi, allowed, hspec_mem⟩ := checkP1CoverList_sound p1Candidates hp1_cov p1 hp1_mem
    have hspec_ok := checkP2SpecsAll_sound p2Specs hp2_specs (p1, p2_hi, allowed) hspec_mem
    unfold checkP2SpecEntry at hspec_ok
    simp only [nat_mul_eq, nat_add_eq, nat_div_eq, nat_sub_eq, Bool.and_eq_true] at hspec_ok
    set N1 := N0 * (p1 * p1); set S1 := S0 * (p1 * p1 + p1 + 1)
    have hp2_le : p2 ≤ p2_hi := checkP3UpperBound_sound h23 h34 hmain hspec_ok.1
    have hstep2 := checkP3Range_sound (p2_hi / 24 - p1 / 24 + 1) (p1 / 24) hspec_ok.2 (p2 / 24)
      (by omega) (by omega)
    have hcand2 := checkP3Mod24Step_sound hstep2 h12 hp2_le (by omega)
    unfold checkP3Cand at hcand2
    simp only [NumberTheory.ReflectivePrimitives.cond_eq_ite, nat_mul_eq, nat_add_eq,
      Nat.ble_eq] at hcand2
    have hnc2 : isComposite p2 = false := by
      cases hc : isComposite p2 <;> [rfl; exact absurd hp2_p (not_prime_of_isComposite hc)]
    simp only [hnc2, htab2, Bool.false_eq_true, ↓reduceIte] at hcand2
    by_cases hov2 : 2 * (N1 * (p2 * p2)) ≤ S1 * (p2 * p2 + p2 + 1)
    · exact overflow_2_contra
        (Nat.mul_pos (Nat.mul_pos hN0_pos (Nat.mul_pos (by omega) (by omega)))
          (Nat.mul_pos (by omega) (by omega)))
        (by omega) (by omega) (Nat.mul_pos (by omega) (by omega)) hov2 hmain
    · simp only [hov2, ↓reduceIte] at hcand2
      have hp2_mem : p2 ∈ allowed := (memNatList_iff allowed).mp hcand2
      obtain ⟨p3_hi, hpair_mem⟩ :=
        checkP2SpecsCover_sound p2Specs hp2_cov (p1, p2_hi, allowed) hspec_mem p2 hp2_mem
      have hfull := checkPairsList_sound allPairs hpairs (p1, p2, p3_hi) hpair_mem
      unfold checkPairFull at hfull
      simp only [nat_mul_eq, nat_add_eq, nat_div_eq, Bool.and_eq_true, Nat.blt_eq] at hfull
      obtain ⟨⟨hspan, hub⟩, htree⟩ := hfull
      set N2' := N1 * (p2 * p2); set S2' := S1 * (p2 * p2 + p2 + 1)
      have hp3_le : p3 ≤ p3_hi := checkP4UpperBound_sound h34 hmain hub
      have hstep3 := checkP4Tree_sound 4 (p2 / 24) htree (p3 / 24) (by omega) (by omega) (by omega)
      have hval := checkP4Mod24Step_sound hstep3 h23 hp3_le (by omega)
      unfold checkP4Val at hval; simp only [nat_mul_eq, nat_add_eq] at hval
      have hN6 : 1 ≤ N2' * (p3 * p3) :=
        Nat.mul_pos
          (Nat.mul_pos (Nat.mul_pos hN0_pos (Nat.mul_pos (by omega) (by omega)))
            (Nat.mul_pos (by omega) (by omega)))
          (Nat.mul_pos (by omega) (by omega))
      have hS6 : 2 ≤ S2' * (p3 * p3 + p3 + 1) := by
        have h1 : 1 ≤ p1 * p1 + p1 + 1 := by omega
        have h2 : 1 ≤ p2 * p2 + p2 + 1 := by omega
        have h3' : 1 ≤ p3 * p3 + p3 + 1 := by omega
        calc 2 ≤ S0 := hS0_ge2
          _ = S0 * 1 * 1 * 1 := by ring
          _ ≤ S0 * (p1 * p1 + p1 + 1) * (p2 * p2 + p2 + 1) * (p3 * p3 + p3 + 1) := by gcongr
      exact checkQuadNoRoot_sound hN6 hS6 (by omega) hmain hval

end UALBF.QPN.Div3Omega22
