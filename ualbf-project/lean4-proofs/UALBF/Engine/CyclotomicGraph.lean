import Mathlib.Data.Nat.Basic
import Mathlib.Data.Finset.Basic
import UALBF.Basic
import UALBF.Pure.Zsigmondy
import UALBF.Pure.Cyclotomic
import UALBF.QPN.BasicProperties
import UALBF.QPN.Obstruction
import UALBF.Engine.SieveSoundness

namespace UALBF.Engine.CyclotomicGraph

open UALBF
open UALBF.Pure.Zsigmondy
open UALBF.Pure.Cyclotomic
open UALBF.QPN.BasicProperties
open UALBF.QPN.Obstruction

/--
  Local helper lemma that transports a modular condition from `n = 2*e+1`
  down to a divisor `d`: given `q % n = 1`, `d ∣ n`, `1 < d`, and `1 ≤ q`,
  conclude `q % d = 1`.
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

/--
  Helper lemma: any prime divisor `q` of `σ(N)` for a quasiperfect `N` is odd (`q ≠ 2`).
-/
private lemma qpn_prime_dvd_sigma_ne_two {N q : ℕ}
    (h_qpn : IsQuasiperfect N)
    (h_dvd : q ∣ sigma N) :
    q ≠ 2 := by
  rintro rfl
  obtain ⟨k, hk⟩ := qpn_sigma_odd h_qpn
  obtain ⟨m, hm⟩ := h_dvd
  omega

/--
  Direct cyclotomic exclusion relation: component `(p, e)` excludes prime `q`
  when `q` is prime and divides `σ(p^(2e))`.
-/
def CyclotomicExcludes (p e q : ℕ) : Prop :=
  q.Prime ∧ q ∣ sigma (p ^ (2 * e))

/--
  Prime-factor cyclotomic exclusion relation: prime `p` and cyclotomic index `d > 1`
  exclude prime `q` whenever `q` divides `|Φ_d(p)|`.
-/
def CyclotomicFactorExcludes (p d q : ℕ) : Prop :=
  q.Prime ∧ 1 < d ∧ q ∣ (Polynomial.eval (p : ℤ) (Polynomial.cyclotomic d ℤ)).natAbs

/--
  Prefix exclusion closure: prime `q` is excluded by a finite set `S` of
  exact-valued prime-power components `(p, e)` if some `(p, e) ∈ S` excludes `q`.
-/
def PrefixExcluded (S : Finset (ℕ × ℕ)) (q : ℕ) : Prop :=
  ∃ pe ∈ S, CyclotomicExcludes pe.1 pe.2 q

/--
  Soundness of prefix exclusion: if every `(p, e) ∈ S` satisfies `p.Prime` and
  `ExactValuation p (2 * e) N` for a quasiperfect `N`, and `PrefixExcluded S q`,
  then `q ∤ N` and `q ≡ 1 or 3 (mod 8)`.
-/
theorem prefix_exclusion_sound {N q : ℕ} {S : Finset (ℕ × ℕ)}
    (h_qpn : IsQuasiperfect N)
    (hS : ∀ pe ∈ S, pe.1.Prime ∧ ExactValuation pe.1 (2 * pe.2) N)
    (h_excl : PrefixExcluded S q) :
    ¬ (q ∣ N) ∧ (q % 8 = 1 ∨ q % 8 = 3) := by
  obtain ⟨⟨p, e⟩, h_mem, hq_prime, hq_dvd_sigma_p⟩ := h_excl
  obtain ⟨hp_prime, h_exact⟩ := hS (p, e) h_mem
  have h_not_dvd : ¬ (q ∣ N) :=
    qpn_exact_val_sigma_not_dvd h_qpn hp_prime hq_prime h_exact hq_dvd_sigma_p
  have h_sigma_dvd : sigma (p ^ (2 * e)) ∣ sigma N :=
    SieveSoundness.exact_val_sigma_dvd hp_prime h_exact
  have h_q_dvd_sigma_N : q ∣ sigma N := dvd_trans hq_dvd_sigma_p h_sigma_dvd
  have hq_ne2 : q ≠ 2 := qpn_prime_dvd_sigma_ne_two h_qpn h_q_dvd_sigma_N
  have h_mod8 : q % 8 = 1 ∨ q % 8 = 3 :=
    legendre_cattaneo_obstruction h_qpn hq_prime hq_ne2 h_q_dvd_sigma_N
  exact ⟨h_not_dvd, h_mod8⟩

/--
  Collision refutation: if a prefix `S` of exact-valued components of `N` both
  excludes `q` and contains `(q, e_q)` with `e_q ≥ 1`, then `N` cannot be quasiperfect.
-/
theorem prefix_collision_refutes_qpn {N q e_q : ℕ} {S : Finset (ℕ × ℕ)}
    (hS : ∀ pe ∈ S, pe.1.Prime ∧ ExactValuation pe.1 (2 * pe.2) N)
    (h_excl : PrefixExcluded S q)
    (h_mem_q : (q, e_q) ∈ S)
    (he_q : 1 ≤ e_q) :
    ¬ IsQuasiperfect N := by
  intro h_qpn
  have ⟨h_not_dvd, _⟩ := prefix_exclusion_sound h_qpn hS h_excl
  have ⟨_, h_exact_q⟩ := hS (q, e_q) h_mem_q
  have h_q_dvd_pow : q ∣ q ^ (2 * e_q) := dvd_pow_self q (by omega)
  have h_q_dvd_N : q ∣ N := dvd_trans h_q_dvd_pow h_exact_q.1
  exact h_not_dvd h_q_dvd_N

/--
  Universal cyclotomic factor exclusion and mod-8 theorem:
  if `p^(2e) ‖ N` for a quasiperfect `N`, `d ∣ 2e + 1`, and `CyclotomicFactorExcludes p d q`,
  then `q ∤ N` and `q ≡ 1 or 3 (mod 8)`.
-/
theorem cyclotomic_factor_excludes_and_mod8 {N p e d q : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hp_prime : p.Prime)
    (h_exact : ExactValuation p (2 * e) N)
    (hd : d ∣ 2 * e + 1)
    (h_factor : CyclotomicFactorExcludes p d q) :
    ¬ (q ∣ N) ∧ (q % 8 = 1 ∨ q % 8 = 3) := by
  obtain ⟨hq_prime, hd1, hq_dvd_phi⟩ := h_factor
  have h_phi_dvd : (Polynomial.eval (p : ℤ) (Polynomial.cyclotomic d ℤ)).natAbs ∣
      sigma (p ^ (2 * e)) :=
    cyclotomic_eval_dvd_sigma_pp p e d hp_prime hd hd1
  have hq_dvd_sigma_p : q ∣ sigma (p ^ (2 * e)) := dvd_trans hq_dvd_phi h_phi_dvd
  have h_not_dvd : ¬ (q ∣ N) :=
    qpn_exact_val_sigma_not_dvd h_qpn hp_prime hq_prime h_exact hq_dvd_sigma_p
  have h_sigma_dvd : sigma (p ^ (2 * e)) ∣ sigma N :=
    SieveSoundness.exact_val_sigma_dvd hp_prime h_exact
  have h_q_dvd_sigma_N : q ∣ sigma N := dvd_trans hq_dvd_sigma_p h_sigma_dvd
  have hq_ne2 : q ≠ 2 := qpn_prime_dvd_sigma_ne_two h_qpn h_q_dvd_sigma_N
  have h_mod8 : q % 8 = 1 ∨ q % 8 = 3 :=
    legendre_cattaneo_obstruction h_qpn hq_prime hq_ne2 h_q_dvd_sigma_N
  exact ⟨h_not_dvd, h_mod8⟩

/--
  Universal cyclotomic mod-8 obstruction theorem:
  a single witness `(p, d, q)` with `CyclotomicFactorExcludes p d q` and `q % 8 ∈ {5, 7}`
  rules out `ExactValuation p (2 * e) N` for every quasiperfect `N` and every `e`
  satisfying `d ∣ 2 * e + 1`.
-/
theorem cyclotomic_mod8_obstruction {N p e d q : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hp_prime : p.Prime)
    (h_factor : CyclotomicFactorExcludes p d q)
    (h_bad_mod : q % 8 = 5 ∨ q % 8 = 7)
    (hd : d ∣ 2 * e + 1) :
    ¬ ExactValuation p (2 * e) N := by
  intro h_exact
  have ⟨_, h_mod8⟩ := cyclotomic_factor_excludes_and_mod8 h_qpn hp_prime h_exact hd h_factor
  omega

/--
  Zsigmondy forced exclusion theorem:
  any divisor `d > 1` of `2e + 1` yields a prime `q ≡ 1 (mod d)` dividing `σ(N)`
  that is excluded from `N` (`q ∤ N`) and satisfies `q ≡ 1 or 3 (mod 8)`.
-/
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
  have h_not_dvd : ¬ (q ∣ N) :=
    qpn_exact_val_sigma_not_dvd h_qpn hp_prime hq_prime h_exact hq_dvd_sigma_p
  have hq_ne2 : q ≠ 2 := qpn_prime_dvd_sigma_ne_two h_qpn h_q_dvd_sigma_N
  have h_mod8 : q % 8 = 1 ∨ q % 8 = 3 :=
    legendre_cattaneo_obstruction h_qpn hq_prime hq_ne2 h_q_dvd_sigma_N
  intro d hd hd1
  have h_q1 : 1 ≤ q := hq_prime.one_lt.le
  have hq_mod_d : q % d = 1 := mod_divisor_transport hq_mod_2e1 hd hd1 h_q1
  exact ⟨q, hq_prime, hq_mod_d, h_q_dvd_sigma_N, h_not_dvd, h_mod8⟩

/--
  Non-tautological Zsigmondy preconditions derived from `IsQuasiperfect N`:
  for any prime factor `p` of a quasiperfect number `N` with `v_p(N) = 2e`,
  both `3 ≤ p` and `3 ≤ 2e + 1` hold unconditionally.
-/
theorem zsigmondy_odd_prime_preconditions {N p e : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors)
    (he : N.factorization p = 2 * e) :
    3 ≤ p ∧ 3 ≤ 2 * e + 1 := by
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ N := Nat.dvd_of_mem_primeFactors hp
  have hp_ne2 : p ≠ 2 := by
    rintro rfl
    obtain ⟨⟨k, hk⟩, _⟩ := qpn_is_odd_square h_qpn
    obtain ⟨m, hm⟩ := hp_dvd
    omega
  have hp_ge2 : 2 ≤ p := hp_prime.two_le
  have hge2 : 2 ≤ N.factorization p := qpn_factorization_ge_two h_qpn hp
  omega

/--
  `RelationalObstruction` models compositional prime-factor obstructions on
  exact-valued prime-power components `(p, e)` of a quasiperfect number `N`.
  Its `obstruction` field consumes either a mod-8 contradiction (`q % 8 ∈ {5, 7}`)
  or a coprimality divisibility collision (`q ∣ N`).
-/
class RelationalObstruction where
  cond : ℕ → ℕ → Prop
  ExcludedWitness : ℕ → ℕ → ℕ → Prop
  witness_implies_sigma_dvd :
    ∀ {p e d q : ℕ}, p.Prime → d ∣ 2 * e + 1 → 1 < d →
      ExcludedWitness p d q → q.Prime ∧ q ∣ sigma (p ^ (2 * e))
  obstruction :
    ∀ {N p e d q : ℕ}, IsQuasiperfect N → cond N q →
      p.Prime → ExactValuation p (2 * e) N →
      q.Prime → q ∣ sigma (p ^ (2 * e)) →
      ExcludedWitness p d q → False

/--
  Generic soundness theorem for relational cyclotomic obstruction.
  Concludes that any component `(p, e)` admitting a witness `q` under a
  `RelationalObstruction` instance cannot be exactly valued in a quasiperfect `N`.
-/
theorem relational_sieve_soundness_generic [S : RelationalObstruction] {N p e d q : ℕ}
    (h_qpn : IsQuasiperfect N)
    (h_cond : S.cond N q)
    (hp_prime : p.Prime)
    (hd : d ∣ 2 * e + 1)
    (hd1 : 1 < d)
    (h_witness : S.ExcludedWitness p d q) :
    ¬ ExactValuation p (2 * e) N := by
  intro h_exact
  obtain ⟨hq_prime, hq_dvd_sigma_p⟩ := S.witness_implies_sigma_dvd hp_prime hd hd1 h_witness
  exact S.obstruction h_qpn h_cond hp_prime h_exact hq_prime hq_dvd_sigma_p h_witness

/--
  Concrete `RelationalObstruction` instance connecting `CyclotomicFactorExcludes`
  to `legendre_cattaneo_obstruction` for prime witnesses `q ≡ 5 or 7 (mod 8)`.
-/
instance CyclotomicMod8RelationalObstruction : RelationalObstruction where
  cond _ q := q % 8 = 5 ∨ q % 8 = 7
  ExcludedWitness p d q := CyclotomicFactorExcludes p d q
  witness_implies_sigma_dvd {p e d q} hp hd hd1 h_witness :=
    ⟨h_witness.1, dvd_trans h_witness.2.2 (cyclotomic_eval_dvd_sigma_pp p e d hp hd hd1)⟩
  obstruction {N p e _ q} h_qpn h_bad_mod hp h_exact hq hq_dvd_sigma_p _ := by
    have h_sigma_dvd : sigma (p ^ (2 * e)) ∣ sigma N :=
      SieveSoundness.exact_val_sigma_dvd hp h_exact
    have h_q_dvd_sigma_N : q ∣ sigma N := dvd_trans hq_dvd_sigma_p h_sigma_dvd
    have hq_ne2 : q ≠ 2 := qpn_prime_dvd_sigma_ne_two h_qpn h_q_dvd_sigma_N
    have h_mod8 := legendre_cattaneo_obstruction h_qpn hq hq_ne2 h_q_dvd_sigma_N
    omega

/--
  Concrete `RelationalObstruction` instance connecting `CyclotomicFactorExcludes`
  to `qpn_exact_val_sigma_not_dvd` for coprimality divisibility collisions `q ∣ N`.
-/
instance CyclotomicCollisionRelationalObstruction : RelationalObstruction where
  cond N q := q ∣ N
  ExcludedWitness p d q := CyclotomicFactorExcludes p d q
  witness_implies_sigma_dvd {p e d _} hp hd hd1 h_witness :=
    ⟨h_witness.1, dvd_trans h_witness.2.2 (cyclotomic_eval_dvd_sigma_pp p e d hp hd hd1)⟩
  obstruction {_ _ _ _ _} h_qpn h_q_dvd_N hp h_exact hq hq_dvd_sigma_p _ :=
    qpn_exact_val_sigma_not_dvd h_qpn hp hq h_exact hq_dvd_sigma_p h_q_dvd_N

end UALBF.Engine.CyclotomicGraph
