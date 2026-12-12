import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Divisors
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import UALBF.Basic
import UALBF.Pure.Arithmetic
import UALBF.Certificate.Core
import UALBF.Certificate.WitnessCore

/-!
# UALBF Witness Checker Soundness Proofs

Proves soundness of the pure-Init executable witness checkers in `UALBF.Certificate.WitnessCore`:
- `checkPrimalityCert_sound`: `checkPrimalityCert cert = true → cert.target.Prime`
- `checkCompositenessWitness_sound`: `checkCompositenessWitness w = true → ¬ w.candidate.Prime`
- `checkSidecarResolution_sound`: `checkSidecarResolution entry = true → SidecarResolutionValid entry`
- `checkSidecarResolutionBundle_sound`: lifts entry soundness to bundles.

Zero `sorry`, zero `admit`, zero custom axioms, and zero `native_decide`.
-/

namespace UALBF.Certificate.WitnessSoundness

open UALBF UALBF.Pure.Arithmetic UALBF.Certificate

/-! ## Pure-Init Primitive Normalization Helpers -/

private lemma nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
private lemma nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
private lemma nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
private lemma nat_div_eq (a b : Nat) : Nat.div a b = a / b := rfl
private lemma nat_mod_eq (a b : Nat) : Nat.mod a b = a % b := rfl
private lemma nat_pow_eq (a b : Nat) : Nat.pow a b = a ^ b := rfl
private lemma nat_beq_eq_beq (a b : Nat) : Nat.beq a b = (a == b) := by
  rw [Bool.eq_iff_iff]; simp [Nat.beq_eq]
private lemma nat_ble_eq_decide (a b : Nat) : Nat.ble a b = decide (a ≤ b) := by
  rw [Bool.eq_iff_iff]; simp [Nat.ble_eq]
private lemma nat_blt_eq_decide (a b : Nat) : Nat.blt a b = decide (a < b) := by
  rw [Bool.eq_iff_iff]; simp [Nat.blt_eq]
private lemma cond_eq_ite {α : Type*} (b : Bool) (t f : α) :
    cond b t f = if b = true then t else f := by
  cases b <;> rfl

/-! ## Soundness of `isPrimeBool` and `natSqrt` -/

private lemma noDivRange_sound (n k d : Nat) (h : noDivRange n k d = true) :
    ∀ x, d ≤ x → x < d + 2 ^ k → x * x ≤ n → ¬ (x ∣ n) := by
  induction k generalizing d with
  | zero =>
    intro x hx1 hx2 hxsq hdvd
    have hxeq : x = d := by simp at hx2; omega
    subst hxeq
    unfold noDivRange at h
    rw [cond_eq_ite, nat_blt_eq_decide, nat_mul_eq, nat_beq_eq_beq, nat_mod_eq] at h
    split at h
    · rename_i hlt
      simp only [decide_eq_true_eq] at hlt
      omega
    · have hmod : n % x = 0 := Nat.mod_eq_zero_of_dvd hdvd
      simp [hmod] at h
  | succ k' ih =>
    intro x hx1 hx2 hxsq hdvd
    unfold noDivRange at h
    rw [cond_eq_ite, nat_blt_eq_decide, nat_mul_eq] at h
    split at h
    · rename_i hlt
      simp only [decide_eq_true_eq] at hlt
      have hdd : d * d ≤ x * x := Nat.mul_le_mul hx1 hx1
      omega
    · rw [cond_eq_ite] at h
      split at h
      · rename_i hleft
        have hshift : Nat.add d (Nat.shiftLeft 1 k') = d + 2 ^ k' := by
          simp [Nat.shiftLeft_eq]
        rw [hshift] at h
        by_cases hmid : x < d + 2 ^ k'
        · exact ih d hleft x hx1 hmid hxsq hdvd
        · have hge : d + 2 ^ k' ≤ x := Nat.le_of_not_lt hmid
          have hlt2 : x < (d + 2 ^ k') + 2 ^ k' := by
            have : 2 ^ (k' + 1) = 2 ^ k' + 2 ^ k' := by ring
            omega
          exact ih (d + 2 ^ k') h x hge hlt2 hxsq hdvd
      · simp at h

private lemma noDivisorFrom_sound (n d fuel : Nat) (h : noDivisorFrom n d fuel = true) :
    ∀ x, d ≤ x → x < d + fuel → x * x ≤ n → ¬ (x ∣ n) := by
  induction fuel generalizing d with
  | zero => intro x hx1 hx2; omega
  | succ fuel' ih =>
    intro x hx1 hx2 hxsq hdvd
    unfold noDivisorFrom at h
    rw [cond_eq_ite, nat_blt_eq_decide, nat_mul_eq] at h
    split at h
    · rename_i hlt
      simp only [decide_eq_true_eq] at hlt
      have hdd : d * d ≤ x * x := Nat.mul_le_mul hx1 hx1
      omega
    · rw [cond_eq_ite, nat_beq_eq_beq, nat_mod_eq] at h
      split at h
      · simp at h
      · rename_i hne
        by_cases hxeq : x = d
        · subst hxeq
          have hmod : n % x = 0 := Nat.mod_eq_zero_of_dvd hdvd
          simp [hmod] at hne
        · exact ih (d + 1) h x (by omega) (by omega) hxsq hdvd

private lemma isPrimeBool_sound (n : Nat) (h : isPrimeBool n = true) : n.Prime := by
  unfold isPrimeBool at h
  rw [cond_eq_ite, nat_blt_eq_decide] at h
  split at h
  · simp at h
  · rename_i hge2
    simp only [decide_eq_true_eq, not_lt] at hge2
    by_contra hnp
    obtain ⟨p, hp, hpdvd, hpsq⟩ := lemma_composite_has_prime_factor_le_sqrt n (by omega) hnp
    have hp2 : 2 ≤ p := hp.two_le
    rw [cond_eq_ite, nat_blt_eq_decide, nat_mul_eq] at h
    split at h
    · rename_i hsmall
      simp only [decide_eq_true_eq] at hsmall
      have hplt : p < 2 + 2 ^ 10 := by
        by_contra hge
        have : 1026 ≤ p := by omega
        have : 1026 * 1026 ≤ p * p := Nat.mul_le_mul this this
        omega
      exact noDivRange_sound n 10 2 h p hp2 hplt hpsq hpdvd
    · have hplt : p < 2 + n := by
        have : p ≤ n := Nat.le_of_dvd (by omega) hpdvd
        omega
      exact noDivisorFrom_sound n 2 n h p hp2 hplt hpsq hpdvd

private lemma sqrtUpperAux_spec (n fuel hi steps : Nat) (hhi : 2 ≤ hi) (hsteps : hi ≤ 2 ^ steps) :
    n < (sqrtUpperAux n fuel hi steps).1 * (sqrtUpperAux n fuel hi steps).1 ∧
    (sqrtUpperAux n fuel hi steps).1 ≤ 1 + 2 ^ (sqrtUpperAux n fuel hi steps).2 := by
  induction fuel generalizing hi steps with
  | zero =>
    simp only [sqrtUpperAux, nat_add_eq]
    constructor
    · nlinarith
    · have hlt : n < 2 ^ n := Nat.lt_two_pow_self
      omega
  | succ fuel' ih =>
    unfold sqrtUpperAux
    rw [cond_eq_ite, nat_blt_eq_decide, nat_mul_eq]
    split
    · rename_i hlt
      simp only [decide_eq_true_eq] at hlt
      exact ⟨hlt, by dsimp; omega⟩
    · have h1 : 2 ≤ hi * 2 := by omega
      have h2 : hi * 2 ≤ 2 ^ (steps + 1) := by
        rw [pow_succ]; exact Nat.mul_le_mul_right 2 hsteps
      exact ih (hi * 2) (steps + 1) h1 h2

private lemma natSqrtStep_spec (n lo hi fuel : Nat)
    (hlo : lo * lo ≤ n) (hhi : n < hi * hi) (hspan : hi - lo ≤ 2 ^ fuel) :
    natSqrtStep n lo hi fuel * natSqrtStep n lo hi fuel ≤ n ∧
    n < (natSqrtStep n lo hi fuel + 1) * (natSqrtStep n lo hi fuel + 1) := by
  induction fuel generalizing lo hi with
  | zero =>
    simp only [natSqrtStep]
    have hlt : lo < hi := by
      by_contra hge
      have : hi ≤ lo := Nat.le_of_not_lt hge
      have : hi * hi ≤ lo * lo := Nat.mul_le_mul this this
      omega
    have heq : hi = lo + 1 := by simp at hspan; omega
    subst heq
    exact ⟨hlo, hhi⟩
  | succ fuel' ih =>
    unfold natSqrtStep
    rw [cond_eq_ite, nat_ble_eq_decide, nat_add_eq]
    split
    · rename_i hle
      simp only [decide_eq_true_eq] at hle
      have hlt : lo < hi := by
        by_contra hge
        have : hi ≤ lo := Nat.le_of_not_lt hge
        have : hi * hi ≤ lo * lo := Nat.mul_le_mul this this
        omega
      have heq : hi = lo + 1 := by omega
      subst heq
      exact ⟨hlo, hhi⟩
    · rename_i hgt
      simp only [decide_eq_true_eq, not_le] at hgt
      set mid := (lo + hi) / 2
      rw [cond_eq_ite, nat_ble_eq_decide, nat_mul_eq]
      split
      · rename_i hmid_le
        simp only [decide_eq_true_eq] at hmid_le
        have hspan' : hi - mid ≤ 2 ^ fuel' := by
          have : 2 ^ (fuel' + 1) = 2 * 2 ^ fuel' := by ring
          omega
        exact ih mid hi hmid_le hhi hspan'
      · rename_i hmid_gt
        simp only [decide_eq_true_eq, not_le] at hmid_gt
        have hspan' : mid - lo ≤ 2 ^ fuel' := by
          have : 2 ^ (fuel' + 1) = 2 * 2 ^ fuel' := by ring
          omega
        exact ih lo mid hlo hmid_gt hspan'

private lemma natSqrt_spec (n : Nat) :
    natSqrt n * natSqrt n ≤ n ∧ n < (natSqrt n + 1) * (natSqrt n + 1) := by
  unfold natSqrt
  rw [cond_eq_ite, nat_ble_eq_decide]
  split
  · rename_i hle
    simp only [decide_eq_true_eq] at hle
    interval_cases n <;> simp
  · rename_i hgt
    simp only [decide_eq_true_eq, not_le] at hgt
    have ⟨hup1, hup2⟩ := sqrtUpperAux_spec n 256 2 1 (by omega) (by norm_num)
    exact natSqrtStep_spec n 1 _ _ (by omega) hup1
      (Nat.sub_le_of_le_add (by rw [add_comm]; exact hup2))

private lemma natSqrt_ne_sq_not_square (d : Nat) (h : natSqrt d * natSqrt d ≠ d) :
    ∀ t : Nat, t * t ≠ d := by
  intro t ht
  have ⟨hlo, hhi⟩ := natSqrt_spec d
  by_cases hle : t ≤ natSqrt d
  · have hlt : t < natSqrt d ∨ t = natSqrt d := Nat.lt_or_eq_of_le hle
    rcases hlt with hlt | rfl
    · have : t * t < natSqrt d * natSqrt d := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
      omega
    · exact h ht
  · have hge : natSqrt d + 1 ≤ t := by omega
    have : (natSqrt d + 1) * (natSqrt d + 1) ≤ t * t := Nat.mul_le_mul hge hge
    omega

/-! ## Soundness of `modPow` and `stripTwos` -/

private lemma modPowAux_sound (m fuel b e acc : Nat) (hm : 0 < m) (hacc : acc < m)
    (he : e < 2 ^ fuel) :
    modPowAux m fuel b e acc = (acc * b ^ e) % m := by
  induction fuel generalizing b e acc with
  | zero =>
    have he0 : e = 0 := by simp at he; omega
    subst he0
    simp [modPowAux, Nat.mod_eq_of_lt hacc]
  | succ fuel' ih =>
    unfold modPowAux
    rw [cond_eq_ite, nat_beq_eq_beq]
    split
    · rename_i he0
      simp only [beq_iff_eq] at he0
      subst he0
      simp [Nat.mod_eq_of_lt hacc]
    · rename_i hne0
      have he_half : e / 2 < 2 ^ fuel' := by
        have : 2 ^ (fuel' + 1) = 2 * 2 ^ fuel' := by ring
        omega
      set acc' := cond (Nat.beq (Nat.mod e 2) 1) (Nat.mod (Nat.mul acc b) m) acc
      have hacc' : acc' < m := by
        dsimp [acc']
        rw [cond_eq_ite]
        split
        · exact Nat.mod_lt _ hm
        · exact hacc
      rw [ih (Nat.mod (Nat.mul b b) m) (Nat.div e 2) acc' hacc' he_half]
      have hpow_b : (b * b % m) ^ (e / 2) % m = b ^ (2 * (e / 2)) % m := by
        calc (b * b % m) ^ (e / 2) % m = (b * b) ^ (e / 2) % m := (Nat.pow_mod _ _ _).symm
          _ = (b ^ 2) ^ (e / 2) % m := by rw [pow_two]
          _ = b ^ (2 * (e / 2)) % m := by rw [← pow_mul]
      dsimp [acc']
      simp only [cond_eq_ite, nat_beq_eq_beq, nat_mod_eq, nat_div_eq]
      split
      · rename_i hodd
        simp only [beq_iff_eq] at hodd
        have he_eq : e = 2 * (e / 2) + 1 := by omega
        have hbpow : b * b ^ (2 * (e / 2)) = b ^ e := by
          rw [← pow_succ', ← he_eq]
        calc (acc * b % m * ((b * b % m) ^ (e / 2))) % m
            = ((acc * b % m) % m * ((b * b % m) ^ (e / 2) % m)) % m := Nat.mul_mod _ _ _
          _ = ((acc * b % m) * (b ^ (2 * (e / 2)) % m)) % m := by rw [Nat.mod_mod, hpow_b]
          _ = (acc * b * b ^ (2 * (e / 2))) % m := by rw [← Nat.mul_mod]
          _ = (acc * (b * b ^ (2 * (e / 2)))) % m := by rw [mul_assoc]
          _ = (acc * b ^ e) % m := by rw [hbpow]
      · rename_i heven
        simp only [beq_iff_eq] at heven
        have he_eq : e = 2 * (e / 2) := by omega
        calc (acc * ((b * b % m) ^ (e / 2))) % m
            = (acc % m * ((b * b % m) ^ (e / 2) % m)) % m := Nat.mul_mod _ _ _
          _ = (acc % m * (b ^ (2 * (e / 2)) % m)) % m := by rw [hpow_b]
          _ = (acc * b ^ (2 * (e / 2))) % m := by rw [← Nat.mul_mod]
          _ = (acc * b ^ e) % m := by rw [← he_eq]

private lemma modPow_sound (b e m : Nat) (hm : 1 < m) :
    modPow b e m = b ^ e % m := by
  unfold modPow
  rw [cond_eq_ite, nat_beq_eq_beq]
  have hm0 : (m == 0) = false := by simp; omega
  rw [if_neg (by simp [hm0])]
  have h1lt : 1 % m < m := Nat.mod_lt 1 (by omega)
  have hlog : e < 2 ^ (Nat.log2 e + 1) := by
    by_cases he : e = 0
    · subst he; norm_num
    · exact Nat.lt_log2_self
  rw [nat_add_eq, nat_mod_eq, nat_mod_eq,
    modPowAux_sound m (Nat.log2 e + 1) (b % m) e (1 % m) (by omega) h1lt hlog]
  rw [Nat.mod_eq_of_lt hm, one_mul, ← Nat.pow_mod]

private lemma stripTwosAux_spec (fuel s d : Nat) :
    2 ^ (stripTwosAux fuel s d).1 * (stripTwosAux fuel s d).2 = 2 ^ s * d := by
  induction fuel generalizing s d with
  | zero => rfl
  | succ fuel' ih =>
    unfold stripTwosAux
    rw [cond_eq_ite, nat_beq_eq_beq, nat_mod_eq]
    split
    · rename_i h0
      simp only [beq_iff_eq] at h0
      rw [nat_add_eq, nat_div_eq, ih (s + 1) (d / 2)]
      have hd : d = 2 * (d / 2) := by omega
      calc 2 ^ (s + 1) * (d / 2) = 2 ^ s * (2 * (d / 2)) := by ring
        _ = 2 ^ s * d := by rw [← hd]
    · rfl

private lemma stripTwos_spec (n : Nat) :
    2 ^ (stripTwos n).1 * (stripTwos n).2 = n := by
  unfold stripTwos
  rw [cond_eq_ite, nat_beq_eq_beq]
  split
  · rename_i h0
    simp only [beq_iff_eq] at h0
    subst h0; simp
  · rw [stripTwosAux_spec]
    simp

/-! ## Soundness of `checkPrimalityCert` -/

private lemma prodPrimePows_mem_dvd (factors : List (Nat × Nat)) (q : Nat) (hq : q.Prime)
    (hdvd : q ∣ prodPrimePows factors)
    (hall : ∀ pe ∈ factors, pe.1.Prime) :
    ∃ pe ∈ factors, pe.1 = q := by
  induction factors with
  | nil =>
    simp [prodPrimePows] at hdvd
    exact absurd hdvd hq.ne_one
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    simp only [prodPrimePows, nat_mul_eq, nat_pow_eq] at hdvd
    rcases hq.dvd_mul.mp hdvd with hd1 | hd2
    · have hqp : q ∣ p := hq.dvd_of_dvd_pow hd1
      have hp : p.Prime := hall (p, e) (by simp)
      have heq : q = p := (hp.eq_one_or_self_of_dvd q hqp).resolve_left hq.ne_one
      exact ⟨(p, e), by simp, heq.symm⟩
    · obtain ⟨pe', hmem, hpeq⟩ := ih hd2 (fun x hx => hall x (by simp [hx]))
      exact ⟨pe', by simp [hmem], hpeq⟩

private lemma checkBlsNoSquare_sound (f blsS blsR : Nat) (h : checkBlsNoSquare f blsS blsR = true) :
    blsS = 0 ∨ f < blsR ∨ blsR * blsR < 8 * blsS ∨ ∀ t : ℕ, t * t ≠ blsR * blsR - 8 * blsS := by
  unfold checkBlsNoSquare at h
  simp only [cond_eq_ite, nat_beq_eq_beq, nat_blt_eq_decide, nat_mul_eq, nat_sub_eq,
    decide_eq_true_eq, beq_iff_eq] at h
  split at h
  · rename_i hs0; exact Or.inl hs0
  · split at h
    · rename_i hrgt; exact Or.inr (Or.inl hrgt)
    · split at h
      · rename_i hlt8; exact Or.inr (Or.inr (Or.inl hlt8))
      · simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at h
        exact Or.inr (Or.inr (Or.inr (natSqrt_ne_sq_not_square _ h)))

mutual
  /-- Global soundness theorem for the pure-Init Pocklington/BLS primality certificate checker. -/
  @[ualbf_core_theorem]
  theorem checkPrimalityCert_sound :
      ∀ cert : PrimalityCert, checkPrimalityCert cert = true → cert.target.Prime
    | .smallPrime n, h => isPrimeBool_sound n h
    | .pocklington n a f r factors subCerts, h => by
      unfold checkPrimalityCert at h
      simp only [cond_eq_ite, nat_blt_eq_decide, nat_beq_eq_beq, nat_mul_eq, nat_sub_eq,
        decide_eq_true_eq, beq_iff_eq] at h
      split at h
      · rename_i hn
        split at h
        · rename_i hfr
          split at h
          · rename_i hrf
            split at h
            · rename_i hprod
              split at h
              · rename_i hpow
                rw [modPow_sound a (n - 1) n hn] at hpow
                have hfacs := checkPocklingtonFactors_sound n a factors subCerts hn h
                apply lemma_pocklington_certificate n a f r hn hfr.symm hrf hpow
                intro q ⟨hq_prime, hq_dvd⟩
                rw [← hprod] at hq_dvd
                obtain ⟨pe, hmem, hpeq⟩ :=
                  prodPrimePows_mem_dvd factors q hq_prime hq_dvd (fun x hx => (hfacs x hx).1)
                rw [← hpeq]
                exact (hfacs pe hmem).2
              · simp at h
            · simp at h
          · simp at h
        · simp at h
      · simp at h
    | .bls n a f r blsS blsR factors subCerts, h => by
      unfold checkPrimalityCert at h
      dsimp only at h
      simp only [cond_eq_ite, nat_blt_eq_decide, nat_beq_eq_beq, nat_mul_eq, nat_sub_eq,
        nat_mod_eq, nat_div_eq, decide_eq_true_eq, beq_iff_eq] at h
      split at h
      · rename_i hn
        split at h
        · rename_i hfr
          split at h
          · rename_i hfeven
            split at h
            · rename_i hrodd
              split at h
              · rename_i hcube
                split at h
                · rename_i hblsS
                  split at h
                  · rename_i hblsR
                    split at h
                    · rename_i hnosq_bool
                      split at h
                      · rename_i hprod
                        split at h
                        · rename_i hpow
                          rw [modPow_sound a (n - 1) n hn] at hpow
                          have hfacs := checkPocklingtonFactors_sound n a factors subCerts hn h
                          have hnosq_prop :
                              let s := r / (2 * f)
                              let r' := r % (2 * f)
                              s = 0 ∨ f < r' ∨ r' * r' < 8 * s ∨ ∀ t : ℕ, t * t ≠ r' * r' - 8 * s := by
                            dsimp only
                            rw [← hblsS, ← hblsR]
                            exact checkBlsNoSquare_sound f blsS blsR hnosq_bool
                          apply lemma_bls_certificate n a f r hn hfr.symm
                            (Nat.dvd_of_mod_eq_zero hfeven) hrodd hcube hpow _ hnosq_prop
                          intro q ⟨hq_prime, hq_dvd⟩
                          rw [← hprod] at hq_dvd
                          obtain ⟨pe, hmem, hpeq⟩ :=
                            prodPrimePows_mem_dvd factors q hq_prime hq_dvd (fun x hx => (hfacs x hx).1)
                          rw [← hpeq]
                          exact (hfacs pe hmem).2
                        · simp at h
                      · simp at h
                    · simp at h
                  · simp at h
                · simp at h
              · simp at h
            · simp at h
          · simp at h
        · simp at h
      · simp at h

  /-- Helper soundness theorem for checking prime factor lists and sub-certificates. -/
  theorem checkPocklingtonFactors_sound (n a : Nat) :
      ∀ (factors : List (Nat × Nat)) (subCerts : List PrimalityCert),
      1 < n → checkPocklingtonFactors n a factors subCerts = true →
      ∀ pe ∈ factors, pe.1.Prime ∧
        a ^ ((n - 1) / pe.1) % n ≠ 1 ∧
        Nat.gcd (a ^ ((n - 1) / pe.1) % n - 1) n = 1
    | [], [], _, _, pe, hmem => by simp at hmem
    | (q, e) :: fs, c :: cs, hn, h, pe, hmem => by
      unfold checkPocklingtonFactors at h
      simp only [cond_eq_ite, nat_ble_eq_decide, nat_beq_eq_beq, nat_div_eq, nat_sub_eq,
        decide_eq_true_eq, beq_iff_eq] at h
      split at h
      · split at h
        · rename_i hctarget
          split at h
          · rename_i hcvalid
            split at h
            · rename_i hxne1
              split at h
              · rename_i hgcd1
                have hqprime : q.Prime := by
                  rw [← hctarget]
                  exact checkPrimalityCert_sound c hcvalid
                rw [modPow_sound a ((n - 1) / q) n hn] at hxne1 hgcd1
                simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at hxne1
                rcases List.mem_cons.mp hmem with rfl | hrest
                · exact ⟨hqprime, hxne1, hgcd1⟩
                · exact checkPocklingtonFactors_sound n a fs cs hn h pe hrest
              · simp at h
            · simp at h
          · simp at h
        · simp at h
      · simp at h
    | [], _ :: _, _, h, _, _ => by simp [checkPocklingtonFactors] at h
    | _ :: _, [], _, h, _, _ => by simp [checkPocklingtonFactors] at h
end

/-! ## Soundness of `checkCompositenessWitness` -/

private lemma mrNoNeg1_sound (n a d steps : Nat) :
    ∀ k x, x = a ^ (2 ^ k * d) % n → mrNoNeg1 n steps x = true →
    ∀ j < steps, a ^ (2 ^ (k + j) * d) % n ≠ n - 1 := by
  induction steps with
  | zero => intro _ _ _ _ j hj; omega
  | succ steps' ih =>
    intro k x hx hmr j hj
    unfold mrNoNeg1 at hmr
    rw [cond_eq_ite, nat_beq_eq_beq, nat_sub_eq] at hmr
    split at hmr
    · simp at hmr
    · rename_i hne
      simp only [beq_iff_eq] at hne
      cases j with
      | zero =>
        simp only [Nat.add_zero]
        rw [← hx]
        exact hne
      | succ j' =>
        have hsq : Nat.mod (Nat.mul x x) n = a ^ (2 ^ (k + 1) * d) % n := by
          rw [nat_mod_eq, nat_mul_eq, hx, ← Nat.mul_mod]
          have hpow : a ^ (2 ^ (k + 1) * d) = a ^ (2 ^ k * d) * a ^ (2 ^ k * d) := by
            rw [pow_succ, show 2 ^ k * 2 * d = 2 ^ k * d + 2 ^ k * d by ring, pow_add]
          rw [hpow]
        have hstep := ih (k + 1) (Nat.mod (Nat.mul x x) n) hsq hmr j' (by omega)
        rwa [show k + 1 + j' = k + (j' + 1) by omega] at hstep

/-- Global soundness theorem for the pure-Init arbitrary-precision compositeness witness checker. -/
@[ualbf_core_theorem]
theorem checkCompositenessWitness_sound (w : CompositenessWitness)
    (h : checkCompositenessWitness w = true) : ¬ w.candidate.Prime := by
  unfold checkCompositenessWitness at h
  cases hk : w.kind with
  | divisor =>
    rw [hk] at h
    simp only [cond_eq_ite, nat_blt_eq_decide, nat_beq_eq_beq, nat_mod_eq,
      decide_eq_true_eq] at h
    split at h
    · rename_i h1w
      split at h
      · rename_i hwn
        simp only [beq_iff_eq] at h
        exact lemma_divisor_composite w.candidate w.witness h1w hwn (Nat.dvd_of_mod_eq_zero h)
      · simp at h
    · simp at h
  | millerRabin =>
    rw [hk] at h
    simp only [cond_eq_ite, nat_blt_eq_decide, nat_beq_eq_beq, nat_ble_eq_decide,
      nat_mod_eq, nat_sub_eq, decide_eq_true_eq, beq_iff_eq] at h
    split at h
    · rename_i hn2
      split at h
      · split at h
        · rename_i h1w
          split at h
          · rename_i hwn
            split at h
            · rename_i hs1
              split at h
              · rename_i hx0_ne1
                set sd := stripTwos (w.candidate - 1)
                have hsd : w.candidate - 1 = 2 ^ sd.1 * sd.2 := (stripTwos_spec _).symm
                have hx0_eq : modPow w.witness sd.2 w.candidate = w.witness ^ sd.2 % w.candidate :=
                  modPow_sound w.witness sd.2 w.candidate (by omega)
                rw [hx0_eq] at hx0_ne1 h
                simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at hx0_ne1
                have hno_neg1 : ∀ r < sd.1, w.witness ^ (2 ^ r * sd.2) % w.candidate ≠ w.candidate - 1 := by
                  intro r hr
                  have := mrNoNeg1_sound w.candidate w.witness sd.2 sd.1 0
                    (w.witness ^ sd.2 % w.candidate) (by simp) h r hr
                  simpa using this
                exact lemma_miller_rabin_composite w.candidate w.witness sd.1 sd.2
                  hn2 hs1 hsd h1w hwn hx0_ne1 hno_neg1
              · simp at h
            · simp at h
          · simp at h
        · simp at h
      · simp at h
    · simp at h

/-! ## Soundness of `checkSidecarResolution` -/

/-- Mathematical validity predicate for a sidecar resolution witness entry against `targetBound`. -/
def SidecarResolutionValid (targetBound : Nat) : SidecarResolutionEntry → Prop
  | .unresolved w => w.z > 0 ∧ sigma (w.z ^ 2) ≠ w.requiredSR
  | .overflow w =>
    1 < w.p ∧ 1 ≤ w.pow ∧ w.pPow = w.p ^ w.pow ∧ w.sigmaPPow = sigmaPrimePow w.p w.pow ∧
    targetBound ≤ w.thresholdBound ∧
    (2 ^ 511 ≤ w.pPow ∨ 2 ^ 511 ≤ w.sigmaPPow ∨ targetBound < w.pPow)

private lemma sigmaPrimePow_eq_sigma_prime_pow (p k : Nat) (hp : p.Prime) :
    sigmaPrimePow p k = sigma (p ^ k) := by
  unfold sigma
  rw [Nat.divisors_prime_pow hp, Finset.sum_map, Function.Embedding.coeFn_mk]
  induction k with
  | zero => simp [sigmaPrimePow]
  | succ k' ih =>
    simp only [sigmaPrimePow, nat_add_eq, nat_mul_eq]
    rw [ih, Finset.sum_range_succ' (fun x => p ^ x) (k' + 1), pow_zero, Finset.sum_mul]
    simp_rw [pow_succ]

private lemma factorsStrictlyIncreasing_spec (prev : Nat) (fs : List (Nat × Nat))
    (h : factorsStrictlyIncreasing prev fs = true) :
    ∀ pe ∈ fs, prev < pe.1 ∧ 1 ≤ pe.2 := by
  induction fs generalizing prev with
  | nil => intro _ hm; simp at hm
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    unfold factorsStrictlyIncreasing at h
    simp only [cond_eq_ite, nat_blt_eq_decide, nat_ble_eq_decide, decide_eq_true_eq] at h
    split at h
    · rename_i hprev
      split at h
      · rename_i he1
        have hrest_mem := ih p h
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact ⟨hprev, he1⟩
        · have ⟨hp_lt, he'⟩ := hrest_mem x hmem
          exact ⟨lt_trans hprev hp_lt, he'⟩
      · simp at h
    · simp at h

private lemma checkPrimeFactorCerts_sound (fs : List (Nat × Nat)) (cs : List PrimalityCert)
    (h : checkPrimeFactorCerts fs cs = true) :
    ∀ pe ∈ fs, pe.1.Prime := by
  induction fs generalizing cs with
  | nil => intro _ hm; simp at hm
  | cons pe rest ih =>
    cases cs with
    | nil => simp [checkPrimeFactorCerts] at h
    | cons c cs' =>
      rcases pe with ⟨p, e⟩
      unfold checkPrimeFactorCerts at h
      simp only [cond_eq_ite, nat_beq_eq_beq, beq_iff_eq] at h
      split at h
      · rename_i htarget
        split at h
        · rename_i hcert
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hmem
          · rw [← htarget]; exact checkPrimalityCert_sound c hcert
          · exact ih cs' h x hmem
        · simp at h
      · simp at h

private lemma coprime_pow_prodPrimePows_sq (p : Nat) (hp : p.Prime) (a : Nat)
    (fs : List (Nat × Nat)) (hgt : ∀ pe ∈ fs, p < pe.1) (hprime : ∀ pe ∈ fs, pe.1.Prime) :
    Nat.Coprime (p ^ a) ((prodPrimePows fs) ^ 2) := by
  induction fs with
  | nil => simp [prodPrimePows]
  | cons pe rest ih =>
    rcases pe with ⟨q, e⟩
    simp only [prodPrimePows, nat_mul_eq, nat_pow_eq, mul_pow]
    have hq_prime : q.Prime := hprime (q, e) (by simp)
    have hpq_ne : p ≠ q := ne_of_lt (hgt (q, e) (by simp))
    have hcop_pq : Nat.Coprime p q := (hp.coprime_iff_not_dvd).mpr (fun hdvd =>
      hpq_ne ((hq_prime.eq_one_or_self_of_dvd p hdvd).resolve_left hp.ne_one))
    have hcop1 : Nat.Coprime (p ^ a) ((q ^ e) ^ 2) := by
      rw [← pow_mul]
      exact (hcop_pq.pow_left a).pow_right (e * 2)
    have hcop2 : Nat.Coprime (p ^ a) ((prodPrimePows rest) ^ 2) :=
      ih (fun x hx => hgt x (by simp [hx])) (fun x hx => hprime x (by simp [hx]))
    exact hcop1.mul_right hcop2

private lemma sigmaSquareFromFactors_eq_sigma (prev : Nat) (fs : List (Nat × Nat))
    (hinc : factorsStrictlyIncreasing prev fs = true)
    (hprime : ∀ pe ∈ fs, pe.1.Prime) :
    sigmaSquareFromFactors fs = sigma ((prodPrimePows fs) ^ 2) := by
  induction fs generalizing prev with
  | nil =>
    simp [sigmaSquareFromFactors, prodPrimePows, sigma]
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    unfold factorsStrictlyIncreasing at hinc
    simp only [cond_eq_ite, nat_blt_eq_decide, nat_ble_eq_decide, decide_eq_true_eq] at hinc
    split at hinc
    · split at hinc
      · have hp : p.Prime := hprime (p, e) (by simp)
        have hrest_primes : ∀ x ∈ rest, x.1.Prime := fun x hx => hprime x (by simp [hx])
        have hrest_gt : ∀ x ∈ rest, p < x.1 := fun x hx =>
          (factorsStrictlyIncreasing_spec p rest hinc x hx).1
        have hcop : Nat.Coprime (p ^ (2 * e)) ((prodPrimePows rest) ^ 2) :=
          coprime_pow_prodPrimePows_sq p hp (2 * e) rest hrest_gt hrest_primes
        simp only [sigmaSquareFromFactors, prodPrimePows, nat_mul_eq, nat_pow_eq, mul_pow]
        have hpow_eq : (p ^ e) ^ 2 = p ^ (2 * e) := by rw [← pow_mul, mul_comm]
        rw [hpow_eq, sigmaPrimePow_eq_sigma_prime_pow p (2 * e) hp, ih p hinc hrest_primes]
        unfold sigma
        exact (Nat.Coprime.sum_divisors_mul hcop).symm
      · simp at hinc
    · simp at hinc

private lemma shiftLeft_one_eq_pow (k : Nat) : Nat.shiftLeft 1 k = 2 ^ k := by
  change 1 <<< k = 2 ^ k
  rw [Nat.shiftLeft_eq, one_mul]

/-- Global soundness theorem for a single sidecar resolution witness entry against `targetBound`. -/
@[ualbf_core_theorem]
theorem checkSidecarResolution_sound (targetBound : Nat) (entry : SidecarResolutionEntry)
    (h : checkSidecarResolution targetBound entry = true) :
    SidecarResolutionValid targetBound entry := by
  cases entry with
  | unresolved w =>
    unfold checkSidecarResolution checkUnresolvedResolution at h
    simp only [cond_eq_ite, nat_blt_eq_decide, nat_beq_eq_beq, decide_eq_true_eq, beq_iff_eq] at h
    split at h
    · rename_i hz_pos
      split at h
      · rename_i hinc
        split at h
        · rename_i hprod
          split at h
          · rename_i hcerts
            split at h
            · rename_i hsig
              simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at h
              have hprimes := checkPrimeFactorCerts_sound w.factors w.primeCerts hcerts
              have hsig_eq : sigmaSquareFromFactors w.factors = sigma (w.z ^ 2) := by
                rw [← hprod]
                exact sigmaSquareFromFactors_eq_sigma 0 w.factors hinc hprimes
              refine ⟨hz_pos, ?_⟩
              rw [← hsig_eq, hsig]
              exact h
            · simp at h
          · simp at h
        · simp at h
      · simp at h
    · simp at h
  | overflow w =>
    unfold checkSidecarResolution checkOverflowWitness at h
    simp only [cond_eq_ite, nat_blt_eq_decide, nat_ble_eq_decide, nat_beq_eq_beq, nat_pow_eq,
      decide_eq_true_eq, beq_iff_eq] at h
    have hthresh : overflowBitThreshold = 2 ^ 511 := shiftLeft_one_eq_pow 511
    split at h
    · rename_i hp1
      split at h
      · rename_i hpow1
        split at h
        · rename_i hppow
          split at h
          · rename_i hsig
            split at h
            · rename_i hbound_le
              refine ⟨hp1, hpow1, hppow, hsig, hbound_le, ?_⟩
              split at h
              · rename_i h1; rw [hthresh] at h1; exact Or.inl h1
              · split at h
                · rename_i h2; rw [hthresh] at h2; exact Or.inr (Or.inl h2)
                · exact Or.inr (Or.inr (of_decide_eq_true h))
            · simp at h
          · simp at h
        · simp at h
      · simp at h
    · simp at h

/-- Soundness theorem for a complete sidecar resolution witness bundle against `targetBound`. -/
@[ualbf_core_theorem]
theorem checkSidecarResolutionBundle_sound (targetBound : Nat)
    (entries : List SidecarResolutionEntry)
    (h : checkSidecarResolutionBundle targetBound entries = true) :
    ∀ e ∈ entries, SidecarResolutionValid targetBound e := by
  induction entries with
  | nil => intro _ hm; simp at hm
  | cons e rest ih =>
    unfold checkSidecarResolutionBundle at h
    rw [cond_eq_ite] at h
    split at h
    · rename_i he
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hrest
      · exact checkSidecarResolution_sound targetBound x he
      · exact ih h x hrest
    · simp at h

/-! ## Witness-Checked Primality & Suffix Divisor-Sum Soundness -/

/-- Soundness of fast small-threshold trial division `isPrimeSmall`. -/
theorem isPrimeSmall_sound (n : Nat) (h : isPrimeSmall n = true) : n.Prime := by
  unfold isPrimeSmall TRIAL_DIV_PRIME_THRESHOLD at h
  rw [cond_eq_ite, nat_blt_eq_decide] at h
  split at h
  · simp at h
  · rename_i hge2
    simp only [decide_eq_true_eq, not_lt] at hge2
    rw [cond_eq_ite, nat_blt_eq_decide, nat_mul_eq] at h
    split at h
    · rename_i hsmall
      simp only [decide_eq_true_eq] at hsmall
      have hprime : isPrimeBool n = true := by
        unfold isPrimeBool
        rw [cond_eq_ite, nat_blt_eq_decide]
        have hnotlt : ¬ (n < 2) := by omega
        simp only [decide_eq_true_eq, hnotlt, ↓reduceIte]
        rw [cond_eq_ite, nat_blt_eq_decide, nat_mul_eq]
        simp only [decide_eq_true_eq, hsmall, ↓reduceIte]
        exact h
      exact isPrimeBool_sound n hprime
    · simp at h

/-- Soundness of witness-checked primality verifier `isPrimeWithWitness`. -/
theorem isPrimeWithWitness_sound (n : Nat) (cert : Option PrimalityCert)
    (h : isPrimeWithWitness n cert = true) : n.Prime := by
  cases cert with
  | none =>
    exact isPrimeSmall_sound n h
  | some c =>
    unfold isPrimeWithWitness at h
    simp only [Bool.and_eq_true, nat_beq_eq_beq, beq_iff_eq] at h
    rw [← h.1]
    exact checkPrimalityCert_sound c h.2

/-- Soundness of `checkFactorizationWitness`: proves `w.z > 0` and
    `sigmaSquareFromFactors w.factors = sigma (w.z ^ 2)`. -/
theorem checkFactorizationWitness_sound (w : FactorizationWitness)
    (h : checkFactorizationWitness w = true) :
    w.z > 0 ∧ sigmaSquareFromFactors w.factors = sigma (w.z ^ 2) := by
  unfold checkFactorizationWitness at h
  simp only [cond_eq_ite, nat_blt_eq_decide, nat_beq_eq_beq, decide_eq_true_eq, beq_iff_eq] at h
  split at h
  · rename_i hz_pos
    split at h
    · rename_i hinc
      split at h
      · rename_i hprod
        have hprimes := checkPrimeFactorCerts_sound w.factors w.primeCerts h
        refine ⟨hz_pos, ?_⟩
        rw [← hprod]
        exact sigmaSquareFromFactors_eq_sigma 0 w.factors hinc hprimes
      · simp at h
    · simp at h
  · simp at h

/-- Soundness of `sigmaSquareWithWitness`: whenever `sigmaSquareWithWitness z witness = some s`,
    `s = sigma (z * z)` (using `hsigmaNat` for the small-threshold `z < 1026` fallback). -/
theorem sigmaSquareWithWitness_sound (z : Nat) (witness : Option FactorizationWitness) (s : Nat)
    (h : sigmaSquareWithWitness z witness = some s)
    (hsigmaNat : ∀ k, sigmaNat k = sigma k) :
    s = sigma (z * z) := by
  unfold sigmaSquareWithWitness at h
  rw [cond_eq_ite, nat_beq_eq_beq] at h
  split at h
  · rename_i hz1
    have hz1' : z = 1 := beq_iff_eq.mp hz1
    subst hz1'
    cases h
    simp [sigma]
  · cases witness with
    | some w =>
      dsimp only at h
      rw [cond_eq_ite] at h
      split at h
      · rename_i hok
        cases h
        simp only [Bool.and_eq_true, nat_beq_eq_beq, beq_iff_eq] at hok
        have hsig := (checkFactorizationWitness_sound w hok.2).2
        rw [hsig, hok.1, sq]
      · simp at h
    | none =>
      dsimp only at h
      rw [cond_eq_ite] at h
      split at h
      · cases h
        exact hsigmaNat (z * z)
      · simp at h

/-! ## Pure-Kernel `decide` Sanity Checks (Zero `native_decide`) -/

private def samplePocklingtonCert101 : PrimalityCert :=
  .pocklington 101 2 20 5 [(2, 2), (5, 1)] [.smallPrime 2, .smallPrime 5]

theorem sample_pocklington_101_prime : Nat.Prime 101 :=
  checkPrimalityCert_sound samplePocklingtonCert101 (by decide)

private def sampleCompositenessWitness91 : CompositenessWitness :=
  { candidate := 91, kind := .millerRabin, witness := 2 }

theorem sample_mr_91_composite : ¬ Nat.Prime 91 :=
  checkCompositenessWitness_sound sampleCompositenessWitness91 (by decide)

private def forgedOverflowWitnessZeroThreshold : OverflowWitness :=
  { p := 3, pow := 2, pPow := 9, sigmaPPow := 13, thresholdBound := 0 }

private def forgedOverflowWitnessLowThreshold : OverflowWitness :=
  { p := 3, pow := 5, pPow := 243, sigmaPPow := 364, thresholdBound := 50 }

private def validOverflowWitnessAboveTarget : OverflowWitness :=
  { p := 3, pow := 5, pPow := 243, sigmaPPow := 364, thresholdBound := 100 }

theorem sample_forged_overflow_zero_threshold_rejected :
    checkOverflowWitness 100 forgedOverflowWitnessZeroThreshold = false := by
  decide

theorem sample_forged_overflow_low_threshold_rejected :
    checkOverflowWitness 100 forgedOverflowWitnessLowThreshold = false := by
  decide

theorem sample_valid_overflow_above_target_accepted :
    checkOverflowWitness 100 validOverflowWitnessAboveTarget = true := by
  decide

theorem sample_valid_overflow_above_target_sound :
    SidecarResolutionValid 100 (.overflow validOverflowWitnessAboveTarget) :=
  checkSidecarResolution_sound 100 (.overflow validOverflowWitnessAboveTarget) (by decide)

end UALBF.Certificate.WitnessSoundness
