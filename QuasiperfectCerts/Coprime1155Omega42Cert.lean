import Quasiperfect.Kernel.HagisCohenVerifier
import QuasiperfectCerts.ValuationOrderCert
import Quasiperfect.BaselineLowerBound
import Quasiperfect.CoprimePartitionOmega

/-!
# Pure-Kernel 42-Factor and Odd-Square Bounds for `gcd(N, 1155) = 1`

Proves unconditionally that every quasiperfect number `N` with `gcd(N, 1155) = 1`
has at least `42` distinct prime factors (`42 ≤ N.primeFactors.card`) and satisfies
the exact 162-digit odd-square magnitude floor (`5.076 × 10^161`), purely by Lean 4
kernel reduction (`rfl` / `decide`) with zero custom axioms, zero `sorry`, and
zero `native_decide`.

For `gcd(N, 1155) = 1` and `ω(N) ≤ 41`, `qpn_coprime_1155_omega_le_41_eq_P41`
forces `N.primeFactors = P_41 = {13, ..., 199}`. Initializing all 41 prime entries
with their certified valuation floors (`improvedPrimeFloorTable_sound` + Cattaneo
mod-8 rules), the 7-node, 3-split certificate (`v_17 = 2`, `v_31 = 2`, `v_41 = 2`
using `ExpWitness.mod8`) refutes all three `v_p = 2` branches by deficiency
(`Cert.deficient [] 200`) and closes the remaining leaf (`v_17 ≥ 8`, `v_31 ≥ 4`,
`v_41 ≥ 8`) by abundancy (`Cert.abundant`, `L = 2.0000085231 > 2`).
-/

namespace UALBF.QPN.HagisCohen

set_option maxRecDepth 2048

open UALBF UALBF.QPN.BasicProperties UALBF.QPN.Valuation
open UALBF.QPN.ValuationOrder UALBF.QPN.ValuationOrderCert
open UALBF.QPN.PrasadSunitha UALBF.QPN.AnalyticalLowerBound

private abbrev A := Cert.abundant
private abbrev D := Cert.deficient
private abbrev S := Cert.splitExp
private abbrev m8 := ExpWitness.mod8

private def mod8Floor (p : ℕ) : ℕ :=
  if p % 8 = 5 then 6 else if p % 8 = 3 then 4 else 2

private def certFloorAux (p : ℕ) : List PrimeFloorEntry → ℕ
  | [] => 2
  | e :: rest => if e.p == p then e.floor else certFloorAux p rest

private def minFloorCop1155 (p : ℕ) : ℕ :=
  Nat.max (mod8Floor p) (certFloorAux p improvedPrimeFloorTable)

private lemma mod8Floor_le_factorization {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) : mod8Floor p ≤ N.factorization p := by
  unfold mod8Floor
  by_cases h5 : p % 8 = 5
  · rw [if_pos h5]
    exact val_ge_6_of_mod8_5 h_qpn hp h5
  · rw [if_neg h5]
    by_cases h3 : p % 8 = 3
    · rw [if_pos h3]
      have hge2 := qpn_factorization_ge_two h_qpn hp
      have hmod4 := qpn_exp_mod8_3 h_qpn hp h3
      omega
    · rw [if_neg h3]
      exact qpn_factorization_ge_two h_qpn hp

private lemma certFloorAux_le_factorization {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) :
    ∀ table : List PrimeFloorEntry,
      (∀ e ∈ table, e.p ∈ N.primeFactors → e.floor ≤ N.factorization e.p) →
      certFloorAux p table ≤ N.factorization p
  | [], _ => qpn_factorization_ge_two h_qpn hp
  | e :: rest, hsound => by
    unfold certFloorAux
    by_cases heq : (e.p == p) = true
    · rw [if_pos heq]
      have hep : e.p = p := beq_iff_eq.mp heq
      rw [← hep]
      exact hsound e (by simp) (hep.symm ▸ hp)
    · rw [if_neg heq]
      exact certFloorAux_le_factorization h_qpn hp rest
        (fun e' he' => hsound e' (by simp [he']))

private lemma minFloorCop1155_le_factorization {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) : minFloorCop1155 p ≤ N.factorization p := by
  unfold minFloorCop1155
  exact Nat.max_le.mpr
    ⟨mod8Floor_le_factorization h_qpn hp,
      certFloorAux_le_factorization h_qpn hp improvedPrimeFloorTable
        (fun e he hmem => improvedPrimeFloorTable_sound e he h_qpn hmem)⟩

/-- Initial entry state for `P_41 = {13, ..., 199}` with certified valuation floors. -/
private def esP41 : List Entry :=
  P41_cop1155.map (fun p => { p := p, e := minFloorCop1155 p, fixed := false })

/-- 7-node, 3-split pure-kernel certificate refuting `N.primeFactors = P_41`
    via `v_17 = 2`, `v_31 = 2`, and `v_41 = 2` (indices `1`, `5`, `7` in `esP41`). -/
private def coprime1155P41Cert : Cert :=
  S 1 8 [(4, m8), (6, m8)]
    (D [] 200)
    (S 5 4 []
      (D [] 200)
      (S 7 8 [(4, m8), (6, m8)]
        (D [] 200)
        A))

private theorem coprime1155P41Cert_ok :
    verifyCert 5 coprime1155P41Cert esP41 199 0 = true := rfl

/-- Unconditional 42-factor lower bound for all quasiperfect numbers coprime to `1155`.
    Proved purely by Lean 4 kernel reduction (`rfl`) via the 7-node, 3-split refutation
    of the unique 41-prime set `P_41 = {13, ..., 199}`. -/
@[ualbf_core_theorem]
theorem qpn_coprime_1155_omega_ge_42 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_cop : N.gcd 1155 = 1) : 42 ≤ N.primeFactors.card := by
  by_contra h_lt
  have h_le41 : N.primeFactors.card ≤ 41 := by omega
  have h_eq : N.primeFactors = P41_cop1155.toFinset :=
    qpn_coprime_1155_omega_le_41_eq_P41 h_qpn h_cop h_le41
  have h_map_p : esP41.map (·.p) = P41_cop1155 := by
    simp [esP41, Function.comp_def]
  have hs : ValidState N esP41 199 0 := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [h_map_p]; decide
    · intro x hx
      simp only [esP41, List.mem_map] at hx
      obtain ⟨p, hp_mem, rfl⟩ := hx
      have hp_fac : p ∈ N.primeFactors := by
        rw [h_eq]; exact List.mem_toFinset.mpr hp_mem
      exact ⟨hp_fac, minFloorCop1155_le_factorization h_qpn hp_fac, fun h => by cases h⟩
    · intro x hx
      simp only [esP41, List.mem_map] at hx
      obtain ⟨p, hp_mem, rfl⟩ := hx
      have h_le : ∀ q ∈ P41_cop1155, q ≤ 199 := by decide
      exact h_le p hp_mem
    · intro p hp
      left
      rw [h_map_p, ← h_eq]
      exact hp
    · rw [h_map_p, h_eq, Finset.sdiff_self]
      simp
  exact verifyCert_sound h_qpn 5 coprime1155P41Cert esP41 199 0 coprime1155P41Cert_ok hs

def P42_cop1155 : List ℕ :=
  [13, 17, 19, 23, 29, 31, 37, 41, (42 + 1), 47, 53, 59, 61, 67, 71, 73, 79, 83,
   89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167,
   173, 179, 181, 191, 193, 197, 199, 211]

/-- Pure odd-square magnitude floor for `gcd(N, 1155) = 1` (`ω(N) ≥ 42`,
    exact 162-digit product `13^2 * 17^2 * ... * 211^2 ≈ 5.076 × 10^161`). -/
@[ualbf_core_theorem]
theorem qpn_lower_bound_coprime_1155_sq {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_cop : N.gcd 1155 = 1) :
    507599838096754343149686384698316617075398560750761770953997594568140764240277734595861423334324981780560184733722252549714215241257395944241736754239053171129721 ≤
      N :=
  le_trans
    (by decide :
      507599838096754343149686384698316617075398560750761770953997594568140764240277734595861423334324981780560184733722252549714215241257395944241736754239053171129721 ≤
        (P42_cop1155.map (· ^ 2)).prod)
    (qpn_prod_sq_ge_of_prime_chain h_qpn P42_cop1155 (by decide)
      (by
        have h42 := qpn_coprime_1155_omega_ge_42 h_qpn h_cop
        have hlen : P42_cop1155.length = 42 := by decide
        omega)
      (qpn_coprime_1155_primes_ge_13 h_qpn h_cop))

end UALBF.QPN.HagisCohen
