import NumberTheory.PrimalityCert
import NumberTheory.PrimalityCertSoundness
import NumberTheory.QuadraticObstruction
import NumberTheory.ReflectivePrimitives
import NumberTheory.ReflectivePrimitivesSoundness
import Quasiperfect.Valuation
import Mathlib.Tactic.NormNum.Prime

/-!
# Periodic Valuation Helpers and Large-Prime Certificates (`d ≤ 31`)

Provides:
1. Algebraic CRT surviving-class cardinality helpers (`card_crt_prod_survival`,
   `card_range_filter_succ_mod_ne_zero`, `card_crt_lift_succ_ne_zero`, and the
   general list-lifted `card_crt_list_succ_ne_zero`).
2. Modular-exponentiation order-obstruction bridge
   `qpn_not_dvd_val_succ_of_modPow_eq_one` avoiding materialization of `p ^ d`.
3. Pure-kernel Pocklington `PrimalityCert` proofs for the 9 large cyclotomic
   prime witnesses (`q > 10^9`) needed for `d ≤ 31` across all 13 odd primes
   `p ≤ 43`.
-/

namespace UALBF.QPN.PeriodicValuation

open UALBF
open NumberTheory.QuadraticObstruction
open NumberTheory.PrimalityCert
open NumberTheory.ReflectivePrimitives
open UALBF.QPN.BasicProperties
open UALBF.QPN.Valuation

/-! ### Part 1: Algebraic CRT Surviving-Class Cardinality Helpers -/

/-- Two-factor CRT product cardinality on `Finset.range (a * b)` for coprime `a, b > 0`. -/
@[ualbf_core_theorem]
theorem card_crt_prod_survival {a b : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b)
    (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] :
    ((Finset.range (a * b)).filter (fun r => P (r % a) ∧ Q (r % b))).card =
      ((Finset.range a).filter P).card * ((Finset.range b).filter Q).card := by
  have h := card_crt_disjoint_union_survival ha hb hcop P (fun _ => False) Q (fun _ => False)
    (by intro _ _ h; exact h.2)
  simpa using h

/-- For `d ≥ 1`, exactly `d - 1` residues `r ∈ Finset.range d` satisfy `(r + 1) % d ≠ 0`. -/
@[ualbf_core_theorem]
theorem card_range_filter_succ_mod_ne_zero {d : ℕ} (hd : 1 ≤ d) :
    ((Finset.range d).filter (fun r => (r + 1) % d ≠ 0)).card = d - 1 := by
  have hset : (Finset.range d).filter (fun r => (r + 1) % d ≠ 0) = (Finset.range d).erase (d - 1) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
    constructor
    · rintro ⟨hr, hne⟩
      refine ⟨?_, hr⟩
      intro heq
      apply hne
      rw [heq, Nat.sub_add_cancel hd, Nat.mod_self]
    · rintro ⟨hne, hr⟩
      refine ⟨hr, ?_⟩
      have hlt : r + 1 < d := by omega
      rw [Nat.mod_eq_of_lt hlt]
      omega
  rw [hset, Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega)), Finset.card_range]

lemma succ_mod_mod_eq {r m d : ℕ} (hd : d ∣ m) :
    ((r % m) + 1) % d = (r + 1) % d := by
  rw [Nat.add_mod, Nat.mod_mod_of_dvd r hd, ← Nat.add_mod]

/-- Lifting a CRT survival predicate by one new coprime odd-prime order constraint `(r + 1) % d ≠ 0`. -/
theorem card_crt_lift_succ_ne_zero {m d : ℕ} (hm : 0 < m) (hd : 1 ≤ d)
    (hcop : Nat.Coprime m d)
    (P : ℕ → Prop) [DecidablePred P]
    (hPmod : ∀ r, P (r % m) ↔ P r) :
    ((Finset.range (m * d)).filter (fun r => P r ∧ (r + 1) % d ≠ 0)).card =
      ((Finset.range m).filter P).card * (d - 1) := by
  have hfilt :
      (Finset.range (m * d)).filter (fun r => P r ∧ (r + 1) % d ≠ 0) =
      (Finset.range (m * d)).filter (fun r => P (r % m) ∧ ((r % d) + 1) % d ≠ 0) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, hPmod r, succ_mod_mod_eq (dvd_refl d)]
  rw [hfilt, card_crt_prod_survival hm (by omega) hcop P (fun x => (x + 1) % d ≠ 0),
    card_range_filter_succ_mod_ne_zero hd]

/-- Inductive CRT survival cardinality for a periodic base predicate `P` modulo `m`
    intersected with a list of pairwise-coprime order exclusions `(r + 1) % d ≠ 0`. -/
@[ualbf_core_theorem]
theorem card_crt_list_succ_ne_zero :
    ∀ (ds : List ℕ) (m : ℕ) (_hm : 0 < m)
      (P : ℕ → Prop) [DecidablePred P]
      (_hPmod : ∀ r, P (r % m) ↔ P r)
      (_hcop : ∀ d ∈ ds, Nat.Coprime m d)
      (_hpw : ds.Pairwise Nat.Coprime)
      (_hpos : ∀ d ∈ ds, 1 ≤ d),
    ((Finset.range (m * ds.prod)).filter
      (fun r => P r ∧ ∀ d ∈ ds, (r + 1) % d ≠ 0)).card =
      ((Finset.range m).filter P).card * (ds.map (fun d => d - 1)).prod
  | [], m, _hm, P, _, _hPmod, _hcop, _hpw, _hpos => by
    simp
  | d :: rest, m, hm, P, _, hPmod, hcop, hpw, hpos => by
    have hd_pos : 1 ≤ d := hpos d (List.mem_cons_self ..)
    have hcop_md : Nat.Coprime m d := hcop d (List.mem_cons_self ..)
    have hpw_cons := List.pairwise_cons.mp hpw
    have hcop_rest : ∀ x ∈ rest, Nat.Coprime (m * d) x := by
      intro x hx
      exact (hcop x (List.mem_cons_of_mem d hx)).mul_left (hpw_cons.1 x hx)
    have hPmod' : ∀ r, (P (r % (m * d)) ∧ (r % (m * d) + 1) % d ≠ 0) ↔ (P r ∧ (r + 1) % d ≠ 0) := by
      intro r
      have h1 : P (r % (m * d)) ↔ P r := by
        rw [← hPmod (r % (m * d)), Nat.mod_mod_of_dvd r (dvd_mul_right m d), hPmod r]
      have h2 : (r % (m * d) + 1) % d = (r + 1) % d := succ_mod_mod_eq (dvd_mul_left d m)
      rw [h1, h2]
    have hih := card_crt_list_succ_ne_zero rest (m * d) (Nat.mul_pos hm (by omega))
      (fun r => P r ∧ (r + 1) % d ≠ 0) hPmod' hcop_rest hpw_cons.2
      (fun x hx => hpos x (List.mem_cons_of_mem d hx))
    have hstep := card_crt_lift_succ_ne_zero hm hd_pos hcop_md P hPmod
    have hfilt :
        (Finset.range (m * (d :: rest).prod)).filter
          (fun r => P r ∧ ∀ x ∈ d :: rest, (r + 1) % x ≠ 0) =
        (Finset.range (m * d * rest.prod)).filter
          (fun r => (P r ∧ (r + 1) % d ≠ 0) ∧ ∀ x ∈ rest, (r + 1) % x ≠ 0) := by
      rw [List.prod_cons, ← mul_assoc]
      ext r
      simp only [Finset.mem_filter, Finset.mem_range, List.mem_cons, forall_eq_or_imp, and_assoc]
    rw [hfilt, hih, hstep, List.map_cons, List.prod_cons, mul_assoc]

/-! ### Part 2: Pure-Kernel `modPow` Order-Obstruction Bridge -/

/-- Pure-kernel modular-exponentiation order-obstruction helper: avoids materializing `p ^ d`
    by verifying `modPow p d q = 1` via repeated squaring modulo `q`. -/
@[ualbf_core_theorem]
theorem qpn_not_dvd_val_succ_of_modPow_eq_one {N p d q : ℕ}
    (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors)
    (hq : q.Prime)
    (hq_bad : q % 8 = 5 ∨ q % 8 = 7)
    (hne : q ≠ p)
    (hndvd : ¬ (q ∣ p - 1))
    (hpow : modPow p d q = 1) :
    (N.factorization p + 1) % d ≠ 0 := by
  rw [modPow_sound p d q hq.one_lt] at hpow
  exact qpn_not_dvd_val_succ_of_mod_pow_eq_one h_qpn hp hq hq_bad hne hndvd hpow

/-! ### Part 3: Pure-Kernel Pocklington Certificates for Large Cyclotomic Primes (`q > 10^9`) -/

/-- Pocklington certificate for `Φ_19(11) = 6115909044841454629`. -/
def cert_phi19_11 : PrimalityCert :=
  .pocklington 6115909044841454629 14 3449677473396 1772893
    [(2, 2), (3, 3), (7, 1), (11, 1), (19, 1), (37, 1), (590077, 1)]
    [.smallPrime 2, .smallPrime 3, .smallPrime 7, .smallPrime 11,
     .smallPrime 19, .smallPrime 37, .smallPrime 590077]

lemma prime_phi19_11 : Nat.Prime 6115909044841454629 :=
  checkPrimalityCert_sound cert_phi19_11 (by decide)

/-- Pocklington certificate for the `d = 13` witness `2919196853 ∣ Φ_13(17)`. -/
def cert_p17_d13 : PrimalityCert :=
  .pocklington 2919196853 3 367796 7937
    [(2, 2), (11, 1), (13, 1), (643, 1)]
    [.smallPrime 2, .smallPrime 11, .smallPrime 13, .smallPrime 643]

lemma prime_p17_d13 : Nat.Prime 2919196853 :=
  checkPrimalityCert_sound cert_p17_d13 (by decide)

/-- Pocklington certificate for `Φ_19(19) = 109912203092239643840221`. -/
def cert_phi19_19 : PrimalityCert :=
  .pocklington 109912203092239643840221 10 15505247833740 7088709853
    [(2, 2), (3, 2), (5, 1), (7, 3), (19, 1), (127, 1), (199, 1), (523, 1)]
    [.smallPrime 2, .smallPrime 3, .smallPrime 5, .smallPrime 7,
     .smallPrime 19, .smallPrime 127, .smallPrime 199, .smallPrime 523]

lemma prime_phi19_19 : Nat.Prime 109912203092239643840221 :=
  checkPrimalityCert_sound cert_phi19_19 (by decide)

/-- Pocklington certificate for `Φ_31(19) = 243270318891483838103593381595151809701`. -/
def cert_phi31_19 : PrimalityCert :=
  .pocklington 243270318891483838103593381595151809701 6
    44594942073973298700 5455110099435746531
    [(2, 2), (3, 1), (5, 2), (7, 3), (11, 1), (19, 1),
     (31, 1), (61, 1), (127, 1), (151, 1), (211, 1), (271, 1)]
    [.smallPrime 2, .smallPrime 3, .smallPrime 5, .smallPrime 7,
     .smallPrime 11, .smallPrime 19, .smallPrime 31, .smallPrime 61,
     .smallPrime 127, .smallPrime 151, .smallPrime 211, .smallPrime 271]

set_option maxRecDepth 4000 in
lemma prime_phi31_19 : Nat.Prime 243270318891483838103593381595151809701 :=
  checkPrimalityCert_sound cert_phi31_19 (by decide)

/-- Pocklington certificate for `4748492087 ∣ Φ_13(29)`. -/
def cert_p29_d13 : PrimalityCert :=
  .pocklington 4748492087 5 4748492086 1
    [(2, 1), (13, 1), (182634311, 1)]
    [.smallPrime 2, .smallPrime 13,
     .pocklington 182634311 13 182634310 1
       [(2, 1), (5, 1), (18263431, 1)]
       [.smallPrime 2, .smallPrime 5,
        .pocklington 18263431 3 27630 661
          [(2, 1), (3, 2), (5, 1), (307, 1)]
          [.smallPrime 2, .smallPrime 3, .smallPrime 5, .smallPrime 307]]]

lemma prime_p29_d13 : Nat.Prime 4748492087 :=
  checkPrimalityCert_sound cert_p29_d13 (by decide)

/-- Pocklington certificate for `157193380600163813309 ∣ Φ_19(29)`. -/
def cert_p29_d19 : PrimalityCert :=
  .pocklington 157193380600163813309 2 157193380600163813308 1
    [(2, 2), (13, 1), (19, 1), (79, 1), (47279, 1), (42597286601, 1)]
    [.smallPrime 2, .smallPrime 13, .smallPrime 19, .smallPrime 79, .smallPrime 47279,
     .pocklington 42597286601 3 776600 54851
       [(2, 3), (5, 2), (11, 1), (353, 1)]
       [.smallPrime 2, .smallPrime 5, .smallPrime 11, .smallPrime 353]]

lemma prime_p29_d19 : Nat.Prime 157193380600163813309 :=
  checkPrimalityCert_sound cert_p29_d19 (by decide)

/-- Pocklington certificate for `Φ_13(37) = 6765811783780036261`. -/
def cert_p37_d13 : PrimalityCert :=
  .pocklington 6765811783780036261 10 5116560540 1322335919
    [(2, 2), (3, 1), (5, 1), (7, 1), (13, 1), (19, 1), (31, 1), (37, 1), (43, 1)]
    [.smallPrime 2, .smallPrime 3, .smallPrime 5, .smallPrime 7,
     .smallPrime 13, .smallPrime 19, .smallPrime 31, .smallPrime 37, .smallPrime 43]

lemma prime_p37_d13 : Nat.Prime 6765811783780036261 :=
  checkPrimalityCert_sound cert_p37_d13 (by decide)

/-- Pocklington certificate for `3933538789573170812717 ∣ Φ_19(37)`. -/
def cert_p37_d19 : PrimalityCert :=
  .pocklington 3933538789573170812717 2 3933538789573170812716 1
    [(2, 2), (11, 1), (19, 1), (23, 1), (211, 1), (969542538570127, 1)]
    [.smallPrime 2, .smallPrime 11, .smallPrime 19, .smallPrime 23, .smallPrime 211,
     .pocklington 969542538570127 5 176331726 5498401
       [(2, 1), (3, 2), (2131, 1), (4597, 1)]
       [.smallPrime 2, .smallPrime 3, .smallPrime 2131, .smallPrime 4597]]

lemma prime_p37_d19 : Nat.Prime 3933538789573170812717 :=
  checkPrimalityCert_sound cert_p37_d19 (by decide)

/-- Pocklington certificate for `3664405207 ∣ Φ_11(43)`. -/
def cert_p43_d11 : PrimalityCert :=
  .pocklington 3664405207 3 3664405206 1
    [(2, 1), (3, 2), (7, 1), (11, 1), (2643871, 1)]
    [.smallPrime 2, .smallPrime 3, .smallPrime 7, .smallPrime 11,
     .pocklington 2643871 3 2643870 1
       [(2, 1), (3, 1), (5, 1), (88129, 1)]
       [.smallPrime 2, .smallPrime 3, .smallPrime 5, .smallPrime 88129]]

lemma prime_p43_d11 : Nat.Prime 3664405207 :=
  checkPrimalityCert_sound cert_p43_d11 (by decide)

end UALBF.QPN.PeriodicValuation
