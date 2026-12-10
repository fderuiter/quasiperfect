import UALBF.Pure.Arithmetic
import UALBF.Pure.MultiplicativeOrder
import UALBF.QPN.BasicProperties
import UALBF.QPN.Obstruction
import UALBF.QPN.Valuation
import UALBF.QPN.ValuationOrderCore
import Mathlib.Tactic

/-!
# Soundness and Certified 70-Prime Valuation Floor Table

Proves soundness of the pure-kernel checker in `UALBF.QPN.ValuationOrderCore`:
- `checkPrimeCert_sound`: trial division and recursive Pocklington certificates
  (backed by `UALBF.Pure.Arithmetic.lemma_pocklington_certificate`) certify `q.Prime`.
- `checkFloorTable_sound`: every entry `(p, floor, witnesses)` passing `checkFloorTable`
  establishes `floor ≤ N.factorization p` for every quasiperfect number `N` divisible by `p`.
- `manifestFloorTable_valid`: verifies all 70 improved primes from `bounds_manifest.json`
  strictly via kernel `decide` (zero `native_decide`, zero `sorry`, zero custom axioms).
- Exports named theorems `val_11_ge_16`, `val_19_ge_16`, `val_23_ge_4`, `val_29_ge_22`,
  and `val_37_ge_30`.
-/

namespace UALBF.QPN.ValuationOrder

open UALBF
open UALBF.Pure.Arithmetic
open UALBF.Pure.MultiplicativeOrder
open UALBF.QPN.BasicProperties
open UALBF.QPN.Obstruction
open UALBF.QPN.Valuation

/-! ### Part 1: Primitive Normalization Helpers -/

private lemma cond_eq_ite {α : Type} (b : Bool) (t e : α) :
    cond b t e = if b = true then t else e := by
  cases b <;> rfl

private lemma cond_false_eq_true {a b : Bool} :
    cond a b false = true ↔ a = true ∧ b = true := by
  cases a <;> simp

private lemma nat_beq_false_iff {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  rw [← Bool.not_eq_true, Nat.beq_eq]

private lemma shiftLeft_one_64 : Nat.shiftLeft 1 64 = 2 ^ 64 := by
  simp [Nat.shiftLeft_eq]

private lemma nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private lemma nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
private lemma nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
private lemma nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
private lemma nat_mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl
private lemma nat_pow_eq (a b : ℕ) : Nat.pow a b = a ^ b := rfl

/-! ### Part 2: Soundness of Trial Division and Binary Modular Exponentiation -/

lemma noDivRange_sound {n k d x : ℕ}
    (h : noDivRange n k d = true)
    (hx_lo : d ≤ x) (hx_hi : x < d + 2 ^ k) (hx_sq : x * x ≤ n) :
    n % x ≠ 0 := by
  induction k generalizing d with
  | zero =>
    unfold noDivRange at h
    simp only [cond_eq_ite, nat_mul_eq, nat_mod_eq] at h
    have hx_eq : x = d := by omega
    subst hx_eq
    have hnot : ¬ (n < x * x) := by omega
    simp only [Nat.blt_eq, hnot, ↓reduceIte] at h
    intro hm
    simp [hm] at h
  | succ k ih =>
    unfold noDivRange at h
    simp only [cond_eq_ite, nat_add_eq, nat_mul_eq] at h
    have hnot : ¬ (n < d * d) := by nlinarith
    simp only [Nat.blt_eq, hnot, ↓reduceIte] at h
    cases h1 : noDivRange n k d
    · rw [h1] at h; cases h
    · rw [h1] at h
      have hshift : Nat.shiftLeft 1 k = 2 ^ k := by
        simp [Nat.shiftLeft_eq]
      rw [hshift] at h
      by_cases hlt : x < d + 2 ^ k
      · exact ih h1 hx_lo hlt
      · exact ih h (by omega) (by rw [pow_succ] at hx_hi; omega)

lemma prime_of_isPrimeTrial {q : ℕ} (h : isPrimeTrial q = true) : q.Prime := by
  unfold isPrimeTrial at h
  simp only [cond_eq_ite, nat_mul_eq] at h
  by_cases h1 : q ≤ 1
  · simp [h1] at h
  · simp only [Nat.ble_eq, h1, ↓reduceIte] at h
    by_cases h2 : q = 2
    · subst h2; exact Nat.prime_two
    · simp only [Nat.beq_eq, h2, ↓reduceIte] at h
      by_cases hlt : q < 1026 * 1026
      · simp only [Nat.blt_eq, hlt, ↓reduceIte] at h
        rw [Nat.prime_def_lt']
        refine ⟨by omega, ?_⟩
        intro m hm2 hmq hdvd
        have hdiv_small : ∃ t, 2 ≤ t ∧ t < q ∧ t * t ≤ q ∧ q % t = 0 := by
          by_cases hmsq : m * m ≤ q
          · exact ⟨m, hm2, hmq, hmsq, Nat.mod_eq_zero_of_dvd hdvd⟩
          · obtain ⟨k, hk⟩ := hdvd
            have hk2 : 2 ≤ k := by
              by_contra hklt
              have : k = 0 ∨ k = 1 := by omega
              rcases this with rfl | rfl <;> simp at hk <;> omega
            have hksq : k * k ≤ q := by nlinarith
            have hkq : k < q := by nlinarith
            exact ⟨k, hk2, hkq, hksq, Nat.mod_eq_zero_of_dvd ⟨m, by linarith⟩⟩
        obtain ⟨t, ht2, _htq, htsq, htmod⟩ := hdiv_small
        have htbig : t < 2 + 2 ^ 10 := by nlinarith
        exact noDivRange_sound h ht2 htbig htsq htmod
      · simp [Nat.blt_eq, hlt] at h

lemma modPowAux_eq (base exp m acc fuel : ℕ) (hm : 1 < m) (hacc : acc < m)
    (hexp : exp < 2 ^ fuel) :
    modPowAux base exp m acc fuel = (acc * base ^ exp) % m := by
  induction fuel generalizing base exp acc with
  | zero =>
    have h0 : exp = 0 := by simp at hexp; omega
    subst h0
    simp [modPowAux, Nat.mod_eq_of_lt hacc]
  | succ fuel ih =>
    unfold modPowAux
    simp only [cond_eq_ite, nat_mul_eq, nat_div_eq, nat_mod_eq]
    by_cases h0 : exp = 0
    · subst h0
      simp [Nat.mod_eq_of_lt hacc]
    · simp only [Nat.beq_eq, h0, ↓reduceIte]
      have hexp_half : exp / 2 < 2 ^ fuel := by
        rw [pow_succ] at hexp
        omega
      have hm_pos : 0 < m := by omega
      have hsq_mod : ((base * base) % m) ^ (exp / 2) % m = (base ^ (2 * (exp / 2))) % m := by
        rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← sq, ← pow_mul]
      by_cases hodd : exp % 2 = 1
      · simp only [hodd, ↓reduceIte]
        have hacc' : (acc * base) % m < m := Nat.mod_lt _ hm_pos
        rw [ih ((base * base) % m) (exp / 2) ((acc * base) % m) hacc' hexp_half]
        rw [Nat.mul_mod, Nat.mod_mod, hsq_mod, ← Nat.mul_mod]
        have heq : acc * base * base ^ (2 * (exp / 2)) = acc * base ^ exp := by
          have hexp_eq : 2 * (exp / 2) + 1 = exp := by omega
          calc acc * base * base ^ (2 * (exp / 2))
              = acc * (base ^ (2 * (exp / 2)) * base) := by ring
            _ = acc * base ^ (2 * (exp / 2) + 1) := by rw [pow_succ]
            _ = acc * base ^ exp := by rw [hexp_eq]
        rw [heq]
      · simp only [hodd, ↓reduceIte]
        rw [ih ((base * base) % m) (exp / 2) acc hacc hexp_half]
        rw [Nat.mul_mod, hsq_mod, ← Nat.mul_mod]
        have hexp_eq : 2 * (exp / 2) = exp := by omega
        rw [hexp_eq]

lemma modPow_eq (base exp m : ℕ) (hm : 1 < m) (hexp : exp < 2 ^ 64) :
    modPow base exp m = base ^ exp % m := by
  unfold modPow
  simp only [cond_eq_ite, nat_mod_eq]
  have hm1 : m ≠ 1 := by omega
  simp only [Nat.beq_eq, hm1, ↓reduceIte]
  rw [modPowAux_eq (base % m) exp m 1 64 hm hm hexp, one_mul, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod]

/-! ### Part 3: Soundness of Recursive Primality Certificates -/

lemma dvd_prodPow_mem {s : ℕ} (hs : s.Prime) (factors : List (ℕ × ℕ × PrimeCert))
    (hdvd : s ∣ prodPow factors)
    (hall : ∀ t e c, (t, e, c) ∈ factors → t.Prime) :
    ∃ e c, (s, e, c) ∈ factors := by
  induction factors with
  | nil =>
    simp [prodPow] at hdvd
    exact absurd hdvd hs.ne_one
  | cons head tail ih =>
    rcases head with ⟨t, e, c⟩
    simp only [prodPow, nat_mul_eq, nat_pow_eq] at hdvd
    rcases hs.dvd_mul.mp hdvd with hte | htail
    · have hst : s ∣ t := hs.dvd_of_dvd_pow hte
      have ht : t.Prime := hall t e c List.mem_cons_self
      have hseq : s = t := (Nat.prime_dvd_prime_iff_eq hs ht).mp hst
      subst hseq
      exact ⟨e, c, List.mem_cons_self⟩
    · obtain ⟨e', c', hmem⟩ := ih htail (fun t' e' c' hm => hall t' e' c' (List.mem_cons_of_mem _ hm))
      exact ⟨e', c', List.mem_cons_of_mem _ hmem⟩

mutual
theorem checkPrimeCert_sound (q : ℕ) (cert : PrimeCert)
    (h : checkPrimeCert q cert = true) : q.Prime := by
  cases cert with
  | trialDiv =>
    exact prime_of_isPrimeTrial h
  | pocklington a f r factors =>
    unfold checkPrimeCert at h
    simp only [cond_false_eq_true, Nat.blt_eq, Nat.beq_eq, nat_sub_eq, nat_mul_eq,
      shiftLeft_one_64] at h
    rcases h with ⟨hq1, hq_lt, heq, hrf, hpow, hprod, hfacs_b⟩
    have hpow_nat : a ^ (q - 1) % q = 1 := by
      rw [← modPow_eq a (q - 1) q hq1 hq_lt]
      exact hpow
    have hfacs := checkPocklingtonFactors_sound q a factors hq1 hfacs_b
    refine lemma_pocklington_certificate q a f r hq1 heq hrf hpow_nat ?_
    intro s ⟨hs_prime, hs_dvd⟩
    rw [← hprod] at hs_dvd
    obtain ⟨e, c, hmem⟩ := dvd_prodPow_mem hs_prime factors hs_dvd
      (fun t e' c' hm => (hfacs t e' c' hm).1)
    exact (hfacs s e c hmem).2

theorem checkPocklingtonFactors_sound (q a : ℕ) (factors : List (ℕ × ℕ × PrimeCert))
    (hq1 : 1 < q) (h : checkPocklingtonFactors q a factors = true) :
    ∀ s e c, (s, e, c) ∈ factors →
      s.Prime ∧
      (a ^ ((q - 1) / s) % q ≠ 1 ∧ Nat.gcd (a ^ ((q - 1) / s) % q - 1) q = 1) := by
  cases factors with
  | nil =>
    intro s e c hmem
    simp at hmem
  | cons head tail =>
    rcases head with ⟨t, et, ct⟩
    unfold checkPocklingtonFactors at h
    simp only [cond_false_eq_true, Nat.blt_eq, Bool.not_eq_true', nat_beq_false_iff,
      Nat.beq_eq, nat_sub_eq, nat_div_eq, shiftLeft_one_64] at h
    rcases h with ⟨hc, hlt, hv1, hgcd, htail_b⟩
    have ht_prime : t.Prime := checkPrimeCert_sound t ct hc
    have hv_eq : modPow a ((q - 1) / t) q = a ^ ((q - 1) / t) % q :=
      modPow_eq a ((q - 1) / t) q hq1 hlt
    have htail := checkPocklingtonFactors_sound q a tail hq1 htail_b
    intro s e c hmem
    simp only [List.mem_cons, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl, rfl⟩ | hmem_tail
    · refine ⟨ht_prime, ?_, ?_⟩
      · rwa [← hv_eq]
      · rwa [← hv_eq]
    · exact htail s e c hmem_tail
end

/-! ### Part 4: Soundness of Exponent Obstruction Witnesses and Floor Tables -/

lemma checkCattaneoMod8_sound {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors)
    (h : checkCattaneoMod8 p (N.factorization p) = true) : False := by
  unfold checkCattaneoMod8 at h
  simp only [cond_eq_ite, nat_mod_eq] at h
  by_cases h1 : p % 8 = 1
  · simp only [Nat.beq_eq, h1, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
      nat_beq_false_iff] at h
    have := qpn_exp_mod8_1 h_qpn hp h1
    omega
  · simp only [Nat.beq_eq, h1, ↓reduceIte] at h
    by_cases h3 : p % 8 = 3
    · simp only [h3, ↓reduceIte, Bool.not_eq_true', nat_beq_false_iff] at h
      have := qpn_exp_mod8_3 h_qpn hp h3
      omega
    · simp only [h3, ↓reduceIte] at h
      by_cases h5 : p % 8 = 5
      · simp only [h5, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
          nat_beq_false_iff] at h
        have := qpn_exp_mod8_5 h_qpn hp h5
        omega
      · simp [h5] at h

lemma checkExpWitness_sound {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) (w : ExpWitness)
    (h : checkExpWitness p (N.factorization p) w = true) : False := by
  cases w with
  | cattaneoMod8 =>
    exact checkCattaneoMod8_sound h_qpn hp h
  | primeDiv q cert =>
    unfold checkExpWitness at h
    simp only [cond_false_eq_true, Bool.or_eq_true, Nat.beq_eq, nat_add_eq, nat_sub_eq,
      nat_mod_eq, shiftLeft_one_64] at h
    rcases h with ⟨hc, hmod, hbranch⟩
    have hq : q.Prime := checkPrimeCert_sound q cert hc
    rw [cond_eq_ite] at hbranch
    by_cases hdvd_sub : (p - 1) % q = 0
    · simp only [Nat.beq_eq, hdvd_sub, ↓reduceIte] at hbranch
      have hdvd1 : q ∣ p - 1 := Nat.dvd_of_mod_eq_zero hdvd_sub
      have hdvd2 : q ∣ N.factorization p + 1 := Nat.dvd_of_mod_eq_zero hbranch
      exact qpn_not_prime_dvd_val_succ_of_dvd_sub_one h_qpn hp hq hmod hdvd1 hdvd2
    · simp only [Nat.beq_eq, hdvd_sub, ↓reduceIte, cond_false_eq_true, Nat.blt_eq] at hbranch
      rcases hbranch with ⟨hlt, hpow_b⟩
      have hpow : p ^ (N.factorization p + 1) % q = 1 := by
        rw [← modPow_eq p (N.factorization p + 1) q hq.one_lt hlt]
        exact hpow_b
      have hndvd : ¬ (q ∣ p - 1) := fun hd => hdvd_sub (Nat.mod_eq_zero_of_dvd hd)
      have hprime := Nat.prime_of_mem_primeFactors hp
      have hq_sig_pp : q ∣ sigma (p ^ (N.factorization p)) :=
        prime_dvd_sigma_prime_pow_of_pow_mod_eq_one hprime hq hndvd hpow
      have hq_sig_N : q ∣ sigma N := dvd_trans hq_sig_pp (qpn_sigma_pp_dvd h_qpn hp)
      have hq_ne2 : q ≠ 2 := by omega
      have hobs := legendre_cattaneo_obstruction h_qpn hq hq_ne2 hq_sig_N
      omega

lemma checkWitnessList_sound {N p v floor : ℕ} (ws : List ExpWitness)
    (h_qpn : IsQuasiperfect N) (hp : p ∈ N.primeFactors)
    (hcheck : checkWitnessList p v floor ws = true)
    (hge : v ≤ N.factorization p) (heven_v : 2 ∣ v) :
    floor ≤ N.factorization p := by
  induction ws generalizing v with
  | nil =>
    unfold checkWitnessList at hcheck
    have heq : v = floor := Nat.beq_eq.mp hcheck
    omega
  | cons w rest ih =>
    unfold checkWitnessList at hcheck
    simp only [cond_eq_ite, nat_add_eq] at hcheck
    cases hw : checkExpWitness p v w
    · simp [hw] at hcheck
    · simp only [hw, ↓reduceIte] at hcheck
      have hne : N.factorization p ≠ v := by
        intro heq
        rw [← heq] at hw
        exact checkExpWitness_sound h_qpn hp w hw
      obtain ⟨k, hk⟩ := qpn_factorization_even h_qpn p
      obtain ⟨j, hj⟩ := heven_v
      have hge2 : v + 2 ≤ N.factorization p := by omega
      exact ih hcheck hge2 ⟨j + 1, by omega⟩

theorem checkFloorEntry_sound (e : FloorEntry)
    (hcheck : checkFloorEntry e = true) :
    ∀ N, IsQuasiperfect N → e.p ∈ N.primeFactors → e.floor ≤ N.factorization e.p := by
  intro N h_qpn hp
  have hge2 := qpn_factorization_ge_two h_qpn hp
  exact checkWitnessList_sound e.witnesses h_qpn hp hcheck hge2 (dvd_refl 2)

theorem checkFloorTable_sound (entries : List FloorEntry)
    (hcheck : checkFloorTable entries = true) :
    ∀ e ∈ entries, ∀ N, IsQuasiperfect N → e.p ∈ N.primeFactors →
      e.floor ≤ N.factorization e.p := by
  induction entries with
  | nil =>
    intro e hmem
    simp at hmem
  | cons head tail ih =>
    unfold checkFloorTable at hcheck
    simp only [cond_eq_ite] at hcheck
    cases hh : checkFloorEntry head
    · simp [hh] at hcheck
    · simp only [hh, ↓reduceIte] at hcheck
      intro e hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | htail
      · exact checkFloorEntry_sound _ hh
      · exact ih hcheck e htail

/-! ### Part 5: Certified 70-Prime Valuation Floor Table (`bounds_manifest.json`) -/

def manifestFloorTable : List FloorEntry := [
  { p := 11, floor := 16, witnesses := [.cattaneoMod8, .primeDiv 5 .trialDiv, .cattaneoMod8, .primeDiv 7 .trialDiv, .cattaneoMod8, .primeDiv 1093 .trialDiv, .cattaneoMod8] },
  { p := 19, floor := 16, witnesses := [.cattaneoMod8, .primeDiv 151 .trialDiv, .cattaneoMod8, .primeDiv 127 .trialDiv, .cattaneoMod8, .primeDiv 599 .trialDiv, .cattaneoMod8] },
  { p := 23, floor := 4, witnesses := [.primeDiv 7 .trialDiv] },
  { p := 29, floor := 22, witnesses := [.cattaneoMod8, .cattaneoMod8, .primeDiv 7 .trialDiv, .primeDiv 13 .trialDiv, .cattaneoMod8, .cattaneoMod8, .primeDiv 13 .trialDiv, .primeDiv 3911 .trialDiv, .cattaneoMod8, .cattaneoMod8] },
  { p := 37, floor := 30, witnesses := [.cattaneoMod8, .cattaneoMod8, .primeDiv 71 .trialDiv, .primeDiv 7 .trialDiv, .cattaneoMod8, .cattaneoMod8, .primeDiv 7 .trialDiv, .primeDiv 613 .trialDiv, .cattaneoMod8, .cattaneoMod8, .primeDiv 47 .trialDiv, .primeDiv 101 .trialDiv, .cattaneoMod8, .cattaneoMod8] },
  { p := 47, floor := 6, witnesses := [.primeDiv 37 .trialDiv, .primeDiv 31 .trialDiv] },
  { p := 53, floor := 30, witnesses := [.cattaneoMod8, .cattaneoMod8, .primeDiv 29 .trialDiv, .primeDiv 7 .trialDiv, .cattaneoMod8, .cattaneoMod8, .primeDiv 7 .trialDiv, .primeDiv 647 .trialDiv, .cattaneoMod8, .cattaneoMod8, .primeDiv 47 .trialDiv, .primeDiv 751 .trialDiv, .cattaneoMod8, .cattaneoMod8] },
  { p := 59, floor := 12, witnesses := [.cattaneoMod8, .primeDiv 151 .trialDiv, .cattaneoMod8, .primeDiv 3541 .trialDiv, .cattaneoMod8] },
  { p := 79, floor := 4, witnesses := [.primeDiv 7 .trialDiv] },
  { p := 101, floor := 30, witnesses := [.cattaneoMod8, .cattaneoMod8, .primeDiv 71 .trialDiv, .primeDiv 10303 .trialDiv, .cattaneoMod8, .cattaneoMod8, .primeDiv 5 .trialDiv, .primeDiv 239 .trialDiv, .cattaneoMod8, .cattaneoMod8, .primeDiv 47 .trialDiv, .primeDiv 5 .trialDiv, .cattaneoMod8, .cattaneoMod8] },
  { p := 113, floor := 10, witnesses := [.primeDiv 13 .trialDiv, .cattaneoMod8, .cattaneoMod8, .primeDiv 13 .trialDiv] },
  { p := 131, floor := 16, witnesses := [.cattaneoMod8, .primeDiv 5 .trialDiv, .cattaneoMod8, .primeDiv 17293 .trialDiv, .cattaneoMod8, .primeDiv 13 .trialDiv, .cattaneoMod8] },
  { p := 137, floor := 10, witnesses := [.primeDiv 7 .trialDiv, .cattaneoMod8, .cattaneoMod8, .primeDiv 7 .trialDiv] },
  { p := 151, floor := 6, witnesses := [.primeDiv 7 .trialDiv, .primeDiv 5 .trialDiv] },
  { p := 157, floor := 16, witnesses := [.cattaneoMod8, .cattaneoMod8, .primeDiv 12503 .trialDiv, .primeDiv 37 .trialDiv, .cattaneoMod8, .cattaneoMod8, .primeDiv 31 .trialDiv] },
  { p := 163, floor := 12, witnesses := [.cattaneoMod8, .primeDiv 31 .trialDiv, .cattaneoMod8, .primeDiv 7 .trialDiv, .cattaneoMod8] },
  { p := 173, floor := 16, witnesses := [.cattaneoMod8, .cattaneoMod8, .primeDiv 3144079 (.pocklington 2 24953 126 [(24953, 1, .trialDiv)]), .primeDiv 2647 .trialDiv, .cattaneoMod8, .cattaneoMod8, .primeDiv 31 .trialDiv] },
  { p := 181, floor := 16, witnesses := [.cattaneoMod8, .cattaneoMod8, .primeDiv 29 .trialDiv, .primeDiv 37 .trialDiv, .cattaneoMod8, .cattaneoMod8, .primeDiv 5 .trialDiv] },
  { p := 191, floor := 12, witnesses := [.primeDiv 7 .trialDiv, .primeDiv 5 .trialDiv, .primeDiv 127 .trialDiv, .primeDiv 7 .trialDiv, .primeDiv 34179328063 (.pocklington 2 3672827 9306 [(3672827, 1, (.pocklington 2 1836413 2 [(1836413, 1, (.pocklington 2 19961 92 [(19961, 1, .trialDiv)]))]))])] },
  { p := 193, floor := 16, witnesses := [.primeDiv 7 .trialDiv, .cattaneoMod8, .cattaneoMod8, .primeDiv 7 .trialDiv, .primeDiv 23 .trialDiv, .cattaneoMod8, .cattaneoMod8] },
  { p := 197, floor := 30, witnesses := [.cattaneoMod8, .cattaneoMod8, .primeDiv 7 .trialDiv, .primeDiv 37 .trialDiv, .cattaneoMod8, .cattaneoMod8, .primeDiv 661 .trialDiv, .primeDiv 613 .trialDiv, .cattaneoMod8, .cattaneoMod8, .primeDiv 47 .trialDiv, .primeDiv 661 .trialDiv, .cattaneoMod8, .cattaneoMod8] },
  { p := 211, floor := 28, witnesses := [.cattaneoMod8, .primeDiv 5 .trialDiv, .cattaneoMod8, .primeDiv 13 .trialDiv, .cattaneoMod8, .primeDiv 37181 .trialDiv, .cattaneoMod8, .primeDiv 239 .trialDiv, .cattaneoMod8, .primeDiv 7 .trialDiv, .cattaneoMod8, .primeDiv 5 .trialDiv, .cattaneoMod8] },
  { p := 233, floor := 16, witnesses := [.primeDiv 7 .trialDiv, .cattaneoMod8, .cattaneoMod8, .primeDiv 7 .trialDiv, .primeDiv 23 .trialDiv, .cattaneoMod8, .cattaneoMod8] },
  { p := 251, floor := 12, witnesses := [.cattaneoMod8, .primeDiv 5 .trialDiv, .cattaneoMod8, .primeDiv 1471 .trialDiv, .cattaneoMod8] },
  { p := 257, floor := 16, witnesses := [.primeDiv 61 .trialDiv, .cattaneoMod8, .cattaneoMod8, .primeDiv 61 .trialDiv, .primeDiv 23 .trialDiv, .cattaneoMod8, .cattaneoMod8] },
  { p := 263, floor := 4, witnesses := [.primeDiv 7 .trialDiv] },
  { p := 269, floor := 16, witnesses := [.cattaneoMod8, .cattaneoMod8, .primeDiv 631 .trialDiv, .primeDiv 13 .trialDiv, .cattaneoMod8, .cattaneoMod8, .primeDiv 13 .trialDiv] },
  { p := 277, floor := 16, witnesses := [.cattaneoMod8, .cattaneoMod8, .primeDiv 29 .trialDiv, .primeDiv 7 .trialDiv, .cattaneoMod8, .cattaneoMod8, .primeDiv 7 .trialDiv] },
  { p := 281, floor := 10, witnesses := [.primeDiv 109 .trialDiv, .cattaneoMod8, .cattaneoMod8, .primeDiv 109 .trialDiv] },
  { p := 283, floor := 28, witnesses := [.cattaneoMod8, .primeDiv 31 .trialDiv, .cattaneoMod8, .primeDiv 367 .trialDiv, .cattaneoMod8, .primeDiv 79 .trialDiv, .cattaneoMod8, .primeDiv 2381 .trialDiv, .cattaneoMod8, .primeDiv 239 .trialDiv, .cattaneoMod8, .primeDiv 31 .trialDiv, .cattaneoMod8] },
  { p := 307, floor := 28, witnesses := [.cattaneoMod8, .primeDiv 1621 .trialDiv, .cattaneoMod8, .primeDiv 733 .trialDiv, .cattaneoMod8, .primeDiv 53 .trialDiv, .cattaneoMod8, .primeDiv 16661 .trialDiv, .cattaneoMod8, .primeDiv 733 .trialDiv, .cattaneoMod8, .primeDiv 1621 .trialDiv, .cattaneoMod8] },
  { p := 313, floor := 16, witnesses := [.primeDiv 181 .trialDiv, .cattaneoMod8, .cattaneoMod8, .primeDiv 181 .trialDiv, .primeDiv 199 .trialDiv, .cattaneoMod8, .cattaneoMod8] },
  { p := 331, floor := 28, witnesses := [.cattaneoMod8, .primeDiv 5 .trialDiv, .cattaneoMod8, .primeDiv 7 .trialDiv, .cattaneoMod8, .primeDiv 53 .trialDiv, .cattaneoMod8, .primeDiv 7580566663 (.pocklington 2 1109243 6834 [(1109243, 1, (.pocklington 2 17891 62 [(17891, 1, .trialDiv)]))]), .cattaneoMod8, .primeDiv 7 .trialDiv, .cattaneoMod8, .primeDiv 5 .trialDiv, .cattaneoMod8] },
  { p := 347, floor := 16, witnesses := [.cattaneoMod8, .primeDiv 311 .trialDiv, .cattaneoMod8, .primeDiv 7 .trialDiv, .cattaneoMod8, .primeDiv 3797 .trialDiv, .cattaneoMod8] },
  { p := 359, floor := 4, witnesses := [.primeDiv 7 .trialDiv] },
  { p := 367, floor := 4, witnesses := [.primeDiv 13 .trialDiv] },
  { p := 373, floor := 22, witnesses := [.cattaneoMod8, .cattaneoMod8, .primeDiv 29 .trialDiv, .primeDiv 7 .trialDiv, .cattaneoMod8, .cattaneoMod8, .primeDiv 7 .trialDiv, .primeDiv 103 .trialDiv, .cattaneoMod8, .cattaneoMod8] },
  { p := 389, floor := 16, witnesses := [.cattaneoMod8, .cattaneoMod8, .primeDiv 127 .trialDiv, .primeDiv 7 .trialDiv, .cattaneoMod8, .cattaneoMod8, .primeDiv 7 .trialDiv] },
  { p := 397, floor := 16, witnesses := [.cattaneoMod8, .cattaneoMod8, .primeDiv 29 .trialDiv, .primeDiv 31 .trialDiv, .cattaneoMod8, .cattaneoMod8, .primeDiv 31 .trialDiv] },
  { p := 401, floor := 10, witnesses := [.primeDiv 7 .trialDiv, .cattaneoMod8, .cattaneoMod8, .primeDiv 7 .trialDiv] },
  { p := 419, floor := 12, witnesses := [.cattaneoMod8, .primeDiv 31 .trialDiv, .cattaneoMod8, .primeDiv 13 .trialDiv, .cattaneoMod8] },
  { p := 421, floor := 30, witnesses := [.cattaneoMod8, .cattaneoMod8, .primeDiv 7 .trialDiv, .primeDiv 59221 .trialDiv, .cattaneoMod8, .cattaneoMod8, .primeDiv 5 .trialDiv, .primeDiv 103 .trialDiv, .cattaneoMod8, .cattaneoMod8, .primeDiv 1151 .trialDiv, .primeDiv 5 .trialDiv, .cattaneoMod8, .cattaneoMod8] },
  { p := 431, floor := 16, witnesses := [.primeDiv 7 .trialDiv, .primeDiv 5 .trialDiv, .primeDiv 29 .trialDiv, .primeDiv 7 .trialDiv, .primeDiv 87653303 (.pocklington 2 3984241 22 [(3529, 1, .trialDiv), (1129, 1, .trialDiv)]), .primeDiv 2029 .trialDiv, .primeDiv 5 .trialDiv] },
  { p := 433, floor := 10, witnesses := [.primeDiv 37 .trialDiv, .cattaneoMod8, .cattaneoMod8, .primeDiv 37 .trialDiv] },
  { p := 439, floor := 4, witnesses := [.primeDiv 31 .trialDiv] },
  { p := 457, floor := 16, witnesses := [.primeDiv 7 .trialDiv, .cattaneoMod8, .cattaneoMod8, .primeDiv 7 .trialDiv, .primeDiv 661 .trialDiv, .cattaneoMod8, .cattaneoMod8] },
  { p := 467, floor := 36, witnesses := [.cattaneoMod8, .primeDiv 31 .trialDiv, .cattaneoMod8, .primeDiv 613 .trialDiv, .cattaneoMod8, .primeDiv 157 .trialDiv, .cattaneoMod8, .primeDiv 50287 .trialDiv, .cattaneoMod8, .primeDiv 11503 .trialDiv, .cattaneoMod8, .primeDiv 31 .trialDiv, .cattaneoMod8, .primeDiv 349 .trialDiv, .cattaneoMod8, .primeDiv 11503 .trialDiv, .cattaneoMod8] },
  { p := 487, floor := 16, witnesses := [.primeDiv 7 .trialDiv, .primeDiv 181 .trialDiv, .primeDiv 29 .trialDiv, .primeDiv 7 .trialDiv, .primeDiv 23 .trialDiv, .primeDiv 53 .trialDiv, .primeDiv 7 .trialDiv] },
  { p := 491, floor := 36, witnesses := [.cattaneoMod8, .primeDiv 5 .trialDiv, .cattaneoMod8, .primeDiv 37 .trialDiv, .cattaneoMod8, .primeDiv 911 .trialDiv, .cattaneoMod8, .primeDiv 103 .trialDiv, .cattaneoMod8, .primeDiv 7 .trialDiv, .cattaneoMod8, .primeDiv 5 .trialDiv, .cattaneoMod8, .primeDiv 19141 .trialDiv, .cattaneoMod8, .primeDiv 23 .trialDiv, .cattaneoMod8] },
  { p := 499, floor := 12, witnesses := [.cattaneoMod8, .primeDiv 101 .trialDiv, .cattaneoMod8, .primeDiv 7 .trialDiv, .cattaneoMod8] },
  { p := 503, floor := 4, witnesses := [.primeDiv 13 .trialDiv] },
  { p := 509, floor := 22, witnesses := [.cattaneoMod8, .cattaneoMod8, .primeDiv 29 .trialDiv, .primeDiv 6037 .trialDiv, .cattaneoMod8, .cattaneoMod8, .primeDiv 6037 .trialDiv, .primeDiv 17239 .trialDiv, .cattaneoMod8, .cattaneoMod8] },
  { p := 521, floor := 10, witnesses := [.primeDiv 31 .trialDiv, .cattaneoMod8, .cattaneoMod8, .primeDiv 31 .trialDiv] },
  { p := 547, floor := 36, witnesses := [.cattaneoMod8, .primeDiv 431 .trialDiv, .cattaneoMod8, .primeDiv 613 .trialDiv, .cattaneoMod8, .primeDiv 13 .trialDiv, .cattaneoMod8, .primeDiv 52837 .trialDiv, .cattaneoMod8, .primeDiv 7 .trialDiv, .cattaneoMod8, .primeDiv 151 .trialDiv, .cattaneoMod8, .primeDiv 2437 .trialDiv, .cattaneoMod8, .primeDiv 23 .trialDiv, .cattaneoMod8] },
  { p := 569, floor := 10, witnesses := [.primeDiv 7 .trialDiv, .cattaneoMod8, .cattaneoMod8, .primeDiv 7 .trialDiv] },
  { p := 571, floor := 16, witnesses := [.cattaneoMod8, .primeDiv 5 .trialDiv, .cattaneoMod8, .primeDiv 7 .trialDiv, .cattaneoMod8, .primeDiv 79 .trialDiv, .cattaneoMod8] },
  { p := 599, floor := 6, witnesses := [.primeDiv 7 .trialDiv, .primeDiv 2221 .trialDiv] },
  { p := 601, floor := 18, witnesses := [.primeDiv 13 .trialDiv, .cattaneoMod8, .cattaneoMod8, .primeDiv 13 .trialDiv, .primeDiv 23 .trialDiv, .cattaneoMod8, .cattaneoMod8, .primeDiv 2585910053 (.pocklington 2 3457099 748 [(2621, 1, .trialDiv), (1319, 1, .trialDiv)])] },
  { p := 607, floor := 18, witnesses := [.primeDiv 13 .trialDiv, .primeDiv 61 .trialDiv, .primeDiv 54517 .trialDiv, .primeDiv 13 .trialDiv, .primeDiv 23 .trialDiv, .primeDiv 53 .trialDiv, .primeDiv 13 .trialDiv, .primeDiv 647 .trialDiv] },
  { p := 613, floor := 30, witnesses := [.cattaneoMod8, .cattaneoMod8, .primeDiv 71 .trialDiv, .primeDiv 7 .trialDiv, .cattaneoMod8, .cattaneoMod8, .primeDiv 7 .trialDiv, .primeDiv 72504389 (.pocklington 2 96931 748 [(96931, 1, .trialDiv)]), .cattaneoMod8, .cattaneoMod8, .primeDiv 47 .trialDiv, .primeDiv 151 .trialDiv, .cattaneoMod8, .cattaneoMod8] },
  { p := 619, floor := 28, witnesses := [.cattaneoMod8, .primeDiv 61 .trialDiv, .cattaneoMod8, .primeDiv 6733 .trialDiv, .cattaneoMod8, .primeDiv 53 .trialDiv, .cattaneoMod8, .primeDiv 534311 .trialDiv, .cattaneoMod8, .primeDiv 757 .trialDiv, .cattaneoMod8, .primeDiv 61 .trialDiv, .cattaneoMod8] },
  { p := 641, floor := 18, witnesses := [.primeDiv 7 .trialDiv, .cattaneoMod8, .cattaneoMod8, .primeDiv 7 .trialDiv, .primeDiv 28909 .trialDiv, .cattaneoMod8, .cattaneoMod8, .primeDiv 103 .trialDiv] },
  { p := 653, floor := 16, witnesses := [.cattaneoMod8, .cattaneoMod8, .primeDiv 21757 .trialDiv, .primeDiv 7 .trialDiv, .cattaneoMod8, .cattaneoMod8, .primeDiv 7 .trialDiv] },
  { p := 659, floor := 12, witnesses := [.cattaneoMod8, .primeDiv 31 .trialDiv, .cattaneoMod8, .primeDiv 13 .trialDiv, .cattaneoMod8] },
  { p := 661, floor := 16, witnesses := [.cattaneoMod8, .cattaneoMod8, .primeDiv 29 .trialDiv, .primeDiv 145861 .trialDiv, .cattaneoMod8, .cattaneoMod8, .primeDiv 5 .trialDiv] },
  { p := 683, floor := 28, witnesses := [.cattaneoMod8, .primeDiv 1151 .trialDiv, .cattaneoMod8, .primeDiv 7 .trialDiv, .cattaneoMod8, .primeDiv 53 .trialDiv, .cattaneoMod8, .primeDiv 15572749 (.pocklington 2 76337 204 [(3319, 1, .trialDiv), (23, 1, .trialDiv)]), .cattaneoMod8, .primeDiv 7 .trialDiv, .cattaneoMod8, .primeDiv 1151 .trialDiv, .cattaneoMod8] },
  { p := 691, floor := 12, witnesses := [.cattaneoMod8, .primeDiv 5 .trialDiv, .cattaneoMod8, .primeDiv 8389 .trialDiv, .cattaneoMod8] },
  { p := 701, floor := 16, witnesses := [.cattaneoMod8, .cattaneoMod8, .primeDiv 7 .trialDiv, .primeDiv 397 .trialDiv, .cattaneoMod8, .cattaneoMod8, .primeDiv 5 .trialDiv] },
  { p := 709, floor := 16, witnesses := [.cattaneoMod8, .cattaneoMod8, .primeDiv 8407757 (.pocklington 2 300277 28 [(300277, 1, .trialDiv)]), .primeDiv 7 .trialDiv, .cattaneoMod8, .cattaneoMod8, .primeDiv 7 .trialDiv] },
  { p := 719, floor := 4, witnesses := [.primeDiv 487 .trialDiv] }
]

/-- Kernel-verified certification of all 70 improved manifest prime valuation floors. -/
theorem manifestFloorTable_valid : checkFloorTable manifestFloorTable = true := by
  decide

/-- Soundness of the certified 70-prime valuation floor table. -/
theorem manifestFloorTable_sound :
    ∀ e ∈ manifestFloorTable, ∀ N, IsQuasiperfect N → e.p ∈ N.primeFactors →
      e.floor ≤ N.factorization e.p :=
  checkFloorTable_sound manifestFloorTable manifestFloorTable_valid

/-- Unconditional valuation floor for `p = 11`: if `11 ∣ N` for a QPN `N`, then `v_11(N) ≥ 16`. -/
theorem val_11_ge_16 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_11 : 11 ∈ N.primeFactors) :
    N.factorization 11 ≥ 16 :=
  manifestFloorTable_sound manifestFloorTable[0] (List.getElem_mem _) N h_qpn h_11

/-- Unconditional valuation floor for `p = 19`: if `19 ∣ N` for a QPN `N`, then `v_19(N) ≥ 16`. -/
theorem val_19_ge_16 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_19 : 19 ∈ N.primeFactors) :
    N.factorization 19 ≥ 16 :=
  manifestFloorTable_sound manifestFloorTable[1] (List.getElem_mem _) N h_qpn h_19

/-- Unconditional valuation floor for `p = 23`: if `23 ∣ N` for a QPN `N`, then `v_23(N) ≥ 4`. -/
theorem val_23_ge_4 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_23 : 23 ∈ N.primeFactors) :
    N.factorization 23 ≥ 4 :=
  manifestFloorTable_sound manifestFloorTable[2] (List.getElem_mem _) N h_qpn h_23

/-- Unconditional valuation floor for `p = 29`: if `29 ∣ N` for a QPN `N`, then `v_29(N) ≥ 22`. -/
theorem val_29_ge_22 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_29 : 29 ∈ N.primeFactors) :
    N.factorization 29 ≥ 22 :=
  manifestFloorTable_sound manifestFloorTable[3] (List.getElem_mem _) N h_qpn h_29

/-- Unconditional valuation floor for `p = 37`: if `37 ∣ N` for a QPN `N`, then `v_37(N) ≥ 30`. -/
theorem val_37_ge_30 {N : ℕ} (h_qpn : IsQuasiperfect N) (h_37 : 37 ∈ N.primeFactors) :
    N.factorization 37 ≥ 30 :=
  manifestFloorTable_sound manifestFloorTable[4] (List.getElem_mem _) N h_qpn h_37

end UALBF.QPN.ValuationOrder
