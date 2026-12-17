import Mathlib.Data.Nat.Basic
import Quasiperfect.Basic
import NumberTheory.Zsigmondy
import NumberTheory.Cyclotomic
import NumberTheory.Ljunggren
import NumberTheory.BHV
import Quasiperfect.BasicProperties
import Quasiperfect.Obstruction
import Search.SieveSoundness
/-!
# Compositional Cyclotomic Exclusion Graph & Mod-8 Obstruction Framework

Models sound prime exclusion and Legendre-Cattaneo mod-8 obstructions arising from
exact prime-power components `p^(2e) ‖ N` of a quasiperfect number `N`.

Because `gcd(N, σ(N)) = 1`, every prime factor `q ∣ σ(p^(2e))` is **excluded** from
dividing `N` (`q ∤ N`) and must satisfy `q ≡ 1` or `3 (mod 8)`. Any cyclotomic prime
factor `q ∣ |Φ_d(p)|` with `d ∣ (2e + 1)` therefore rules out `p^(2e) ‖ N` whenever
either `q ≡ 5` or `7 (mod 8)` or `q ∣ N`.
-/

namespace UALBF.Engine.CyclotomicGraph

open Polynomial
open UALBF
open NumberTheory.Zsigmondy
open NumberTheory.Cyclotomic
open NumberTheory.Ljunggren
open NumberTheory.BHV
open UALBF.QPN.BasicProperties
open UALBF.QPN.Obstruction

/--
  Local helper lemma that transports a modular condition from n = 2*e+1
  down to a divisor d: given q % n = 1, d ∣ n, 1 < d, and 1 ≤ q,
  conclude q % d = 1.
-/
lemma mod_divisor_transport {q n d : ℕ}
    (hqn : q % n = 1)
    (hdn : d ∣ n)
    (hd1 : 1 < d)
    (hq1 : 1 ≤ q) :
    q % d = 1 := by
  have hn_dvd : n ∣ q - 1 := by
    have hq_eq := Nat.div_add_mod q n
    rw [hqn] at hq_eq
    have : q - 1 = n * (q / n) := by omega
    exact ⟨q / n, this⟩
  have hd_dvd : d ∣ q - 1 := dvd_trans hdn hn_dvd
  obtain ⟨k, hk⟩ := hd_dvd
  have h_q_eq : q = d * k + 1 := by omega
  rw [h_q_eq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

/-- Any divisor of `σ(N)` for a quasiperfect number `N` is not equal to `2`. -/
private lemma qpn_sigma_dvd_ne_two {N q : ℕ}
    (h_qpn : IsQuasiperfect N) (hq_dvd : q ∣ sigma N) : q ≠ 2 := by
  rintro rfl
  obtain ⟨k, hk⟩ := qpn_sigma_odd h_qpn
  obtain ⟨m, hm⟩ := hq_dvd
  omega

/--
  Prime exclusion edge in the cyclotomic exclusion graph:
  exact-valued component `(p, e)` excludes prime `q` if `q` is prime and `q ∣ σ(p^(2e))`.
-/
def CyclotomicExcludes (p e q : ℕ) : Prop :=
  q.Prime ∧ q ∣ sigma (p ^ (2 * e))

/--
  Cyclotomic-factor exclusion witness:
  prime `q` divides `|Φ_d(p)|` for a cyclotomic index `d > 1`.
  A single witness excludes every exponent `2e` with `d ∣ (2e + 1)`.
-/
def CyclotomicFactorExcludes (p d q : ℕ) : Prop :=
  q.Prime ∧ 1 < d ∧ q ∣ (eval (p : ℤ) (cyclotomic d ℤ)).natAbs

/--
  Prefix exclusion relation over a finite set `S` of exact-valued components `(p, e)`:
  `q` is excluded by `S` if some component `(p, e) ∈ S` excludes `q`.
-/
def PrefixExcluded (S : Finset (ℕ × ℕ)) (q : ℕ) : Prop :=
  ∃ pe ∈ S, CyclotomicExcludes pe.1 pe.2 q

/--
  Soundness of prefix exclusion: if every `(p, e) ∈ S` is an exact prime-power
  component of a quasiperfect number `N` and `PrefixExcluded S q`, then `q ∤ N`
  and `q ≡ 1` or `3 (mod 8)`.
-/
@[ualbf_core_theorem]
theorem prefix_exclusion_sound {N q : ℕ} {S : Finset (ℕ × ℕ)}
    (h_qpn : IsQuasiperfect N)
    (hS : ∀ pe ∈ S, pe.1.Prime ∧ ExactValuation pe.1 (2 * pe.2) N)
    (h_excl : PrefixExcluded S q) :
    ¬ (q ∣ N) ∧ (q % 8 = 1 ∨ q % 8 = 3) := by
  obtain ⟨⟨p, e⟩, hmem, hq_prime, hq_dvd_sigma_p⟩ := h_excl
  obtain ⟨hp_prime, h_exact⟩ := hS (p, e) hmem
  have h_not_dvd : ¬ (q ∣ N) :=
    qpn_exact_val_sigma_not_dvd h_qpn hp_prime hq_prime h_exact hq_dvd_sigma_p
  have h_sigma_dvd : sigma (p ^ (2 * e)) ∣ sigma N :=
    SieveSoundness.exact_val_sigma_dvd hp_prime h_exact
  have hq_dvd_sigma_N : q ∣ sigma N := dvd_trans hq_dvd_sigma_p h_sigma_dvd
  have hq_ne_two : q ≠ 2 := qpn_sigma_dvd_ne_two h_qpn hq_dvd_sigma_N
  have h_mod8 : q % 8 = 1 ∨ q % 8 = 3 :=
    legendre_cattaneo_obstruction h_qpn hq_prime hq_ne_two hq_dvd_sigma_N
  exact ⟨h_not_dvd, h_mod8⟩

/--
  Prefix collision refutation: if `S` contains exact prime-power components of `N`,
  some component in `S` excludes `q`, and `(q, e) ∈ S` with `e ≥ 1`, then `N`
  cannot be quasiperfect.
-/
@[ualbf_core_theorem]
theorem prefix_collision_refutes_qpn {N q e : ℕ} {S : Finset (ℕ × ℕ)}
    (hS : ∀ pe ∈ S, pe.1.Prime ∧ ExactValuation pe.1 (2 * pe.2) N)
    (h_excl : PrefixExcluded S q)
    (hq_mem : (q, e) ∈ S)
    (he : 1 ≤ e) :
    ¬ IsQuasiperfect N := by
  intro h_qpn
  have ⟨h_not_dvd, _⟩ := prefix_exclusion_sound h_qpn hS h_excl
  obtain ⟨_, hq_exact⟩ := hS (q, e) hq_mem
  have hq_dvd_pow : q ∣ q ^ (2 * e) := dvd_pow_self q (by omega)
  exact h_not_dvd (dvd_trans hq_dvd_pow hq_exact.1)

/--
  Universal cyclotomic factor exclusion and Legendre-Cattaneo mod-8 filter:
  if `p^(2e) ‖ N` for a quasiperfect `N`, `d ∣ (2e + 1)`, and `q ∣ |Φ_d(p)|`
  with `q` prime and `1 < d`, then `q ∤ N` and `q ≡ 1` or `3 (mod 8)`.
-/
@[ualbf_core_theorem]
theorem cyclotomic_factor_excludes_and_mod8 {N p e d q : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hp_prime : p.Prime)
    (h_exact : ExactValuation p (2 * e) N)
    (hd : d ∣ 2 * e + 1)
    (h_fac : CyclotomicFactorExcludes p d q) :
    ¬ (q ∣ N) ∧ (q % 8 = 1 ∨ q % 8 = 3) := by
  obtain ⟨hq_prime, hd1, hq_dvd_phi⟩ := h_fac
  have hq_dvd_sigma_p : q ∣ sigma (p ^ (2 * e)) :=
    dvd_trans hq_dvd_phi (cyclotomic_eval_dvd_sigma_pp p e d hp_prime hd hd1)
  have h_not_dvd : ¬ (q ∣ N) :=
    qpn_exact_val_sigma_not_dvd h_qpn hp_prime hq_prime h_exact hq_dvd_sigma_p
  have h_sigma_dvd : sigma (p ^ (2 * e)) ∣ sigma N :=
    SieveSoundness.exact_val_sigma_dvd hp_prime h_exact
  have hq_dvd_sigma_N : q ∣ sigma N := dvd_trans hq_dvd_sigma_p h_sigma_dvd
  have hq_ne_two : q ≠ 2 := qpn_sigma_dvd_ne_two h_qpn hq_dvd_sigma_N
  have h_mod8 : q % 8 = 1 ∨ q % 8 = 3 :=
    legendre_cattaneo_obstruction h_qpn hq_prime hq_ne_two hq_dvd_sigma_N
  exact ⟨h_not_dvd, h_mod8⟩

/--
  Universal cyclotomic mod-8 obstruction:
  a single prime witness `q ∣ |Φ_d(p)|` with `q ≡ 5` or `7 (mod 8)` rules out
  `ExactValuation p (2 * e) N` for every quasiperfect `N` and every `e` with `d ∣ (2e + 1)`.
-/
@[ualbf_core_theorem]
theorem cyclotomic_mod8_obstruction {N p e d q : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hp_prime : p.Prime)
    (hd : d ∣ 2 * e + 1)
    (h_fac : CyclotomicFactorExcludes p d q)
    (h_bad : q % 8 = 5 ∨ q % 8 = 7) :
    ¬ ExactValuation p (2 * e) N := by
  intro h_exact
  have ⟨_, h_mod8⟩ := cyclotomic_factor_excludes_and_mod8 h_qpn hp_prime h_exact hd h_fac
  omega

/--
  Zsigmondy forced exclusion theorem:
  for an odd prime `p ≥ 3` with `p^(2e) ‖ N` (`e ≥ 1`) in a quasiperfect `N`,
  every divisor `d > 1` of `2e + 1` yields a prime `q ≡ 1 (mod d)` dividing `σ(N)`
  that is excluded from dividing `N` and satisfies `q ≡ 1` or `3 (mod 8)`.
-/
@[ualbf_core_theorem]
theorem zsigmondy_forced_exclusion {p e N : ℕ}
    (hp_prime : p.Prime)
    (hp_ge_3 : 3 ≤ p)
    (he1 : 1 ≤ e)
    (h_exact : ExactValuation p (2 * e) N)
    (h_qpn : IsQuasiperfect N) :
    ∀ d, d ∣ (2 * e + 1) → 1 < d →
      ∃ q, q.Prime ∧ q % d = 1 ∧ q ∣ sigma N ∧ ¬ (q ∣ N) ∧ (q % 8 = 1 ∨ q % 8 = 3) := by
  have h_2e1_ge_3 : 2 * e + 1 ≥ 3 := by omega
  obtain ⟨q, hq_prime, hq_dvd_sigma_p, _, hq_mod_2e1⟩ :=
    zsigmondy_theorem p e hp_prime hp_ge_3 h_2e1_ge_3
  have h_sigma_dvd : sigma (p ^ (2 * e)) ∣ sigma N :=
    SieveSoundness.exact_val_sigma_dvd hp_prime h_exact
  have h_q_dvd_sigma_N : q ∣ sigma N := dvd_trans hq_dvd_sigma_p h_sigma_dvd
  have h_q_not_dvd_N : ¬ (q ∣ N) :=
    qpn_exact_val_sigma_not_dvd h_qpn hp_prime hq_prime h_exact hq_dvd_sigma_p
  have hq_ne_two : q ≠ 2 := qpn_sigma_dvd_ne_two h_qpn h_q_dvd_sigma_N
  have h_mod8 : q % 8 = 1 ∨ q % 8 = 3 :=
    legendre_cattaneo_obstruction h_qpn hq_prime hq_ne_two h_q_dvd_sigma_N
  intro d hd hd1
  have h_q1 : 1 ≤ q := hq_prime.one_lt.le
  have hq_mod_d : q % d = 1 := mod_divisor_transport hq_mod_2e1 hd hd1 h_q1
  exact ⟨q, hq_prime, hq_mod_d, h_q_dvd_sigma_N, h_q_not_dvd_N, h_mod8⟩

/--
  Derives the Zsigmondy odd-prime and exponent preconditions (`3 ≤ p`, `3 ≤ 2e + 1`,
  and `ExactValuation p (2e) N`) directly from `p ∈ N.primeFactors` and `IsQuasiperfect N`.
-/
@[ualbf_core_theorem]
theorem zsigmondy_odd_prime_preconditions {N p : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) :
    ∃ e : ℕ, 3 ≤ p ∧ 3 ≤ 2 * e + 1 ∧ N.factorization p = 2 * e ∧ ExactValuation p (2 * e) N := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ N := Nat.dvd_of_mem_primeFactors hp
  have hp_ne_two : p ≠ 2 := by
    rintro rfl
    obtain ⟨k, hk⟩ := (qpn_is_odd_square h_qpn).1
    obtain ⟨m, hm⟩ := hp_dvd
    omega
  have hp_ge_3 : 3 ≤ p := by
    have := hp_prime.two_le
    omega
  obtain ⟨e, he⟩ := qpn_factorization_even h_qpn p
  have hge2 : 2 ≤ N.factorization p := qpn_factorization_ge_two h_qpn hp
  have h_exact : ExactValuation p (2 * e) N := by
    rw [← he]
    exact qpn_exact_val h_qpn hp
  exact ⟨e, hp_ge_3, by omega, he, h_exact⟩

/--
  `RelationalObstruction` models compositional prime-exclusion obstructions for
  exact prime-power components `p^(2e) ‖ N`. Its `obstruction` field consumes either
  a Legendre-Cattaneo mod-8 contradiction (`q % 8 = 5 ∨ q % 8 = 7`) or a divisibility
  collision (`q ∣ N`).
-/
class RelationalObstruction where
  cond : ℕ → ℕ → Prop
  ForcedComponent : ℕ → ℕ → ℕ → ℕ → Prop
  forced_implies_dvd : ∀ (p e d q : ℕ),
    p.Prime → d ∣ 2 * e + 1 → 1 < d →
    ForcedComponent p e d q →
    q.Prime ∧ q ∣ sigma (p ^ (2 * e))
  obstruction : ∀ (N p e d q : ℕ),
    IsQuasiperfect N → cond N q → p.Prime →
    ExactValuation p (2 * e) N →
    ForcedComponent p e d q →
    q.Prime → q ∣ sigma (p ^ (2 * e)) → False

/--
  Generic soundness theorem for relational cyclotomic obstruction.
  Concludes that a component satisfying `RelationalObstruction` cannot be exactly valued.
-/
@[ualbf_core_theorem]
theorem relational_sieve_soundness_generic [S : RelationalObstruction] {N p e d q : ℕ}
    (h_qpn : IsQuasiperfect N)
    (h_cond : S.cond N q)
    (hp_prime : p.Prime)
    (hd : d ∣ 2 * e + 1)
    (hd1 : 1 < d)
    (h_forced : S.ForcedComponent p e d q) :
    ¬ ExactValuation p (2 * e) N := by
  intro h_exact
  obtain ⟨hq_prime, hq_dvd_sigma_p⟩ := S.forced_implies_dvd p e d q hp_prime hd hd1 h_forced
  exact S.obstruction N p e d q h_qpn h_cond hp_prime h_exact h_forced hq_prime hq_dvd_sigma_p

/--
  Concrete `RelationalObstruction` instance connecting `CyclotomicFactorExcludes`
  to `legendre_cattaneo_obstruction` for prime witnesses `q ≡ 5` or `7 (mod 8)`.
-/
instance CyclotomicMod8RelationalObstruction : RelationalObstruction where
  cond _ q := q % 8 = 5 ∨ q % 8 = 7
  ForcedComponent p _ d q := CyclotomicFactorExcludes p d q
  forced_implies_dvd p e d _ hp hd hd1 hfac :=
    ⟨hfac.1, dvd_trans hfac.2.2 (cyclotomic_eval_dvd_sigma_pp p e d hp hd hd1)⟩
  obstruction N _ _ _ q h_qpn h_bad hp h_exact _ hq_prime hq_dvd_sigma_p := by
    have hq_dvd_sigma_N : q ∣ sigma N :=
      dvd_trans hq_dvd_sigma_p (SieveSoundness.exact_val_sigma_dvd hp h_exact)
    have hq_ne_two : q ≠ 2 := qpn_sigma_dvd_ne_two h_qpn hq_dvd_sigma_N
    have h_mod8 := legendre_cattaneo_obstruction h_qpn hq_prime hq_ne_two hq_dvd_sigma_N
    omega

/--
  Concrete `RelationalObstruction` instance connecting `CyclotomicFactorExcludes`
  to `qpn_exact_val_sigma_not_dvd` for divisibility collisions `q ∣ N`.
-/
instance CyclotomicCollisionRelationalObstruction : RelationalObstruction where
  cond N q := q ∣ N
  ForcedComponent p _ d q := CyclotomicFactorExcludes p d q
  forced_implies_dvd p e d _ hp hd hd1 hfac :=
    ⟨hfac.1, dvd_trans hfac.2.2 (cyclotomic_eval_dvd_sigma_pp p e d hp hd hd1)⟩
  obstruction _ _ _ _ _ h_qpn hq_dvd_N hp h_exact _ hq_prime hq_dvd_sigma_p :=
    qpn_exact_val_sigma_not_dvd h_qpn hp hq_prime h_exact hq_dvd_sigma_p hq_dvd_N

/-! ### Ljunggren Odd-Valuation & BHV Fixed-Support Exponent-Tail Exclusions -/

/--
  Ljunggren odd-valuation forced exclusion:
  for every exact prime-power component `p^(2e) ‖ N` (`e ≥ 1`) of a quasiperfect number `N`
  with `(p, e) ≠ (3, 2)`, `σ(p^(2e))` is not a perfect square and therefore emits a prime
  `q ∣ σ(p^(2e))` of odd `q`-adic valuation (`rad_2(σ(p^(2e))) > 1`) that divides `σ(N)`,
  is excluded from dividing `N`, and satisfies `q ≡ 1` or `3 (mod 8)`.
-/
@[ualbf_core_theorem]
theorem ljunggren_qpn_odd_val_exclusion {N p e : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hp_prime : p.Prime)
    (he : 1 ≤ e)
    (h_exact : ExactValuation p (2 * e) N)
    (hne : ¬ (p = 3 ∧ e = 2)) :
    ∃ q : ℕ, q.Prime ∧ q ∣ sigma (p ^ (2 * e)) ∧
      (sigma (p ^ (2 * e))).factorization q % 2 = 1 ∧
      q ∣ sigma N ∧ ¬ (q ∣ N) ∧ (q % 8 = 1 ∨ q % 8 = 3) := by
  obtain ⟨q, hq_prime, hq_dvd_p, hq_odd_val⟩ :=
    ljunggren_sigma_prime_pow_exists_odd_val_prime hp_prime he hne
  have h_sigma_dvd : sigma (p ^ (2 * e)) ∣ sigma N :=
    SieveSoundness.exact_val_sigma_dvd hp_prime h_exact
  have hq_dvd_N_sigma : q ∣ sigma N := dvd_trans hq_dvd_p h_sigma_dvd
  have hq_not_dvd_N : ¬ (q ∣ N) :=
    qpn_exact_val_sigma_not_dvd h_qpn hp_prime hq_prime h_exact hq_dvd_p
  have hq_ne_two : q ≠ 2 := qpn_sigma_dvd_ne_two h_qpn hq_dvd_N_sigma
  have h_mod8 : q % 8 = 1 ∨ q % 8 = 3 :=
    legendre_cattaneo_obstruction h_qpn hq_prime hq_ne_two hq_dvd_N_sigma
  exact ⟨q, hq_prime, hq_dvd_p, hq_odd_val, hq_dvd_N_sigma, hq_not_dvd_N, h_mod8⟩

/--
  BHV fixed-support exponent-tail bound for QPN components:
  if `p^(2e) ‖ N` (`3 ≤ p`, `1 ≤ e`) in a quasiperfect number `N` and every prime factor of
  `σ(p^(2e))` lies in a finite set `S`, then `S` contains a primitive prime divisor
  `q ≡ 1 (mod 2e + 1)` with `2e + 1 < q`, `q ∣ σ(N)`, `q ∤ N`, and `q ≡ 1` or `3 (mod 8)`.
-/
@[ualbf_core_theorem]
theorem bhv_fixed_support_exponent_tail_bound {N p e : ℕ} {S : Finset ℕ}
    (h_qpn : IsQuasiperfect N)
    (hp_prime : p.Prime)
    (hp_ge_3 : 3 ≤ p)
    (he : 1 ≤ e)
    (h_exact : ExactValuation p (2 * e) N)
    (hsupp : ∀ q : ℕ, q.Prime → q ∣ sigma (p ^ (2 * e)) → q ∈ S) :
    ∃ q ∈ S, q.Prime ∧ q % (2 * e + 1) = 1 ∧ 2 * e + 1 < q ∧
      q ∣ sigma N ∧ ¬ (q ∣ N) ∧ (q % 8 = 1 ∨ q % 8 = 3) := by
  have hU_eq : (sigma (p ^ (2 * e)) : ℤ) = lucasU ((p : ℤ) + 1) (p : ℤ) (2 * e + 1) :=
    sigma_prime_pow_eq_lucasU (e := e) hp_prime
  have hsupp_U : ∀ q : ℕ, q.Prime → (q : ℤ) ∣ lucasU ((p : ℤ) + 1) ((p : ℤ) * 1) (2 * e + 1) → q ∈ S := by
    intro q hq hqd
    norm_num at hqd
    rw [← hU_eq] at hqd
    exact hsupp q hq (Int.ofNat_dvd.mp hqd)
  obtain ⟨q, hq_mem, hprim, hmod, hlt⟩ :=
    bhv_split_real_fixed_support_bound (a := p) (b := 1) (n := 2 * e + 1)
      (le_refl 1) (by omega) (Nat.coprime_one_right p) (by omega) ⟨e, rfl⟩ hsupp_U
  have hq_dvd_p : q ∣ sigma (p ^ (2 * e)) := by
    have h1 := hprim.2.1
    norm_num at h1
    rw [← hU_eq] at h1
    exact Int.ofNat_dvd.mp h1
  have h_sigma_dvd : sigma (p ^ (2 * e)) ∣ sigma N :=
    SieveSoundness.exact_val_sigma_dvd hp_prime h_exact
  have hq_dvd_N_sigma : q ∣ sigma N := dvd_trans hq_dvd_p h_sigma_dvd
  have hq_not_dvd_N : ¬ (q ∣ N) :=
    qpn_exact_val_sigma_not_dvd h_qpn hp_prime hprim.1 h_exact hq_dvd_p
  have hq_ne_two : q ≠ 2 := qpn_sigma_dvd_ne_two h_qpn hq_dvd_N_sigma
  have h_mod8 : q % 8 = 1 ∨ q % 8 = 3 :=
    legendre_cattaneo_obstruction h_qpn hprim.1 hq_ne_two hq_dvd_N_sigma
  exact ⟨q, hq_mem, hprim.1, hmod, hlt, hq_dvd_N_sigma, hq_not_dvd_N, h_mod8⟩

/--
  BHV bounded-prime-support tail exclusion:
  for an odd prime `p ≥ 3` with `p^(2e) ‖ N` (`e ≥ 1`) in a quasiperfect number `N`,
  if every prime factor of `σ(p^(2e))` is `≤ B`, then `2e + 1 < B`.
  Eliminates infinite exponent tails `e → ∞` over any fixed smoothness bound `B`.
-/
@[ualbf_core_theorem]
theorem bhv_bounded_prime_support_tail_exclusion {N p e B : ℕ}
    (_h_qpn : IsQuasiperfect N)
    (hp_prime : p.Prime)
    (hp_ge_3 : 3 ≤ p)
    (he : 1 ≤ e)
    (_h_exact : ExactValuation p (2 * e) N)
    (hbound : ∀ q : ℕ, q.Prime → q ∣ sigma (p ^ (2 * e)) → q ≤ B) :
    2 * e + 1 < B := by
  have hU_eq : (sigma (p ^ (2 * e)) : ℤ) = lucasU ((p : ℤ) + 1) (p : ℤ) (2 * e + 1) :=
    sigma_prime_pow_eq_lucasU (e := e) hp_prime
  refine bhv_split_real_bounded_primes_tail_bound (a := p) (b := 1) (n := 2 * e + 1)
    (le_refl 1) (by omega) (Nat.coprime_one_right p) (by omega) ⟨e, rfl⟩ ?_
  intro q hq hqd
  norm_num at hqd
  rw [← hU_eq] at hqd
  exact hbound q hq (Int.ofNat_dvd.mp hqd)

end UALBF.Engine.CyclotomicGraph
