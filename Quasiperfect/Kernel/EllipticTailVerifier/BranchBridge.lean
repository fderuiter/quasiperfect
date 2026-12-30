import Mathlib.Tactic.Ring
import NumberTheory.Attributes
import Quasiperfect.BasicProperties
import Quasiperfect.CofactorIdentity
import Quasiperfect.Kernel.EllipticTailCore
import Quasiperfect.Kernel.EllipticTailVerifier
import Quasiperfect.Kernel.EllipticTailVerifier.TwoPrime
import Quasiperfect.Kernel.RefutationTree.Soundness
import Quasiperfect.Kernel.Soundness.Leaves

/-!
# Polymorphic `RefutationTree` Branch Soundness Bridge for `EllipticTailCert`

Connects `EllipticTailBranchLeaf` and `checkEllipticTailBranchLeaf` (defined in
`Quasiperfect/Kernel/EllipticTailCore.lean`) to the active `BranchCtx` invariant
`CtxHolds ctx N` and lifts them into monolithic and sharded `RefutationTree`
soundness via `UALBF.Kernel.checkRefutationTree_sound` and
`UALBF.Kernel.checkShardedRefutationTree_sound`.

Zero `sorry`, zero `admit`, zero custom axioms, and zero `native_decide`.
-/

namespace UALBF.Certificate.EllipticTailCert

open UALBF
open NumberTheory.ReflectivePrimitives hiding cond_eq_ite
open UALBF.Certificate
open UALBF.Certificate.Soundness (CtxHolds checkLeaf_sound)
open UALBF.Kernel
open UALBF.QPN.BasicProperties
open UALBF.QPN.CofactorIdentity
open UALBF.QPN.ValuationOrder
open UALBF.QPN.ValuationOrderCert

/-! ### Helper Decomposition Lemmas for Odd-Square Cofactors -/

private lemma odd_square_cofactor_eq_one_or_prime_pow_or_two_primes {m0 N : ℕ}
    (h_qpn : IsQuasiperfect N) (hm0_pos : 0 < m0)
    (hdvd : m0 ^ 2 ∣ N) (hcop : (m0 ^ 2).Coprime (N / m0 ^ 2)) :
    let R := N / m0 ^ 2
    (R.primeFactors.card = 0 → N = m0 ^ 2) ∧
    (R.primeFactors.card = 1 → ∃ p a, p.Prime ∧ 1 ≤ a ∧ Nat.Coprime m0 p ∧
      N = m0 ^ 2 * p ^ (2 * a)) ∧
    (R.primeFactors.card = 2 → ∃ p a q b, p.Prime ∧ q.Prime ∧ p ≠ q ∧ 1 ≤ a ∧ 1 ≤ b ∧
      Nat.Coprime m0 p ∧ Nat.Coprime m0 q ∧ N = m0 ^ 2 * p ^ (2 * a) * q ^ (2 * b)) := by
  intro R
  have hN_eq : m0 ^ 2 * R = N := Nat.mul_div_cancel' hdvd
  have hR_pos : 0 < R := by
    by_contra h0; have hR0 : R = 0 := Nat.eq_zero_of_not_pos h0
    rw [hR0, mul_zero] at hN_eq; have := h_qpn.1; omega
  have hR_ne : R ≠ 0 := Nat.ne_of_gt hR_pos
  have hfac_R_eq : ∀ p ∈ R.primeFactors, R.factorization p = N.factorization p := by
    intro p hp
    have hp_prime := (Nat.mem_primeFactors.mp hp).1
    have hp_dvd_R := (Nat.mem_primeFactors.mp hp).2.1
    have hp_not_m0 : ¬ (p ∣ m0 ^ 2) := fun hdm =>
      hp_prime.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdm hp_dvd_R)
    rw [← hN_eq, Nat.factorization_mul (pow_ne_zero 2 (Nat.ne_of_gt hm0_pos)) hR_ne,
      Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hp_not_m0, zero_add]
  have hcop_m0 : ∀ p ∈ R.primeFactors, Nat.Coprime m0 p := by
    intro p hp
    have hp_prime := (Nat.mem_primeFactors.mp hp).1
    have hp_dvd_R := (Nat.mem_primeFactors.mp hp).2.1
    have hp_not_m0 : ¬ (p ∣ m0) := fun hdm =>
      hp_prime.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd (dvd_pow hdm (by decide)) hp_dvd_R)
    exact (hp_prime.coprime_iff_not_dvd.mpr hp_not_m0).symm
  refine ⟨?_, ?_, ?_⟩
  · intro hcard0
    have hR1 : R = 1 := by
      have hprod := Nat.prod_factorization_pow_eq_self hR_ne
      rw [Finsupp.prod, Nat.support_factorization, Finset.card_eq_zero.mp hcard0,
        Finset.prod_empty] at hprod
      exact hprod.symm
    rw [hR1, mul_one] at hN_eq; exact hN_eq.symm
  · intro hcard1
    rcases Finset.card_eq_one.mp hcard1 with ⟨p, hpf⟩
    have hp_mem : p ∈ R.primeFactors := by rw [hpf]; simp
    have hp_prime := (Nat.mem_primeFactors.mp hp_mem).1
    have hp_N : p ∈ N.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp_prime, hN_eq ▸ dvd_mul_of_dvd_right (Nat.mem_primeFactors.mp hp_mem).2.1 _,
        Nat.ne_of_gt h_qpn.1⟩
    obtain ⟨a, ha_eq⟩ := qpn_factorization_even h_qpn p
    have ha_ge2 := qpn_factorization_ge_two h_qpn hp_N
    have hR_prod := Nat.prod_factorization_pow_eq_self hR_ne
    rw [Finsupp.prod, Nat.support_factorization, hpf, Finset.prod_singleton,
      hfac_R_eq p hp_mem, ha_eq] at hR_prod
    exact ⟨p, a, hp_prime, by omega, hcop_m0 p hp_mem, by rw [← hN_eq, ← hR_prod]⟩
  · intro hcard2
    rcases Finset.card_eq_two.mp hcard2 with ⟨p, q, hpq, hpf⟩
    have hp_mem : p ∈ R.primeFactors := by rw [hpf]; simp
    have hq_mem : q ∈ R.primeFactors := by rw [hpf]; simp
    have hp_prime := (Nat.mem_primeFactors.mp hp_mem).1
    have hq_prime := (Nat.mem_primeFactors.mp hq_mem).1
    have hp_N : p ∈ N.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hp_prime, hN_eq ▸ dvd_mul_of_dvd_right (Nat.mem_primeFactors.mp hp_mem).2.1 _,
        Nat.ne_of_gt h_qpn.1⟩
    have hq_N : q ∈ N.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq_prime, hN_eq ▸ dvd_mul_of_dvd_right (Nat.mem_primeFactors.mp hq_mem).2.1 _,
        Nat.ne_of_gt h_qpn.1⟩
    obtain ⟨a, ha_eq⟩ := qpn_factorization_even h_qpn p
    obtain ⟨b, hb_eq⟩ := qpn_factorization_even h_qpn q
    have ha_ge2 := qpn_factorization_ge_two h_qpn hp_N
    have hb_ge2 := qpn_factorization_ge_two h_qpn hq_N
    have hR_prod := Nat.prod_factorization_pow_eq_self hR_ne
    rw [Finsupp.prod, Nat.support_factorization, hpf, Finset.prod_pair hpq,
      hfac_R_eq p hp_mem, hfac_R_eq q hq_mem, ha_eq, hb_eq] at hR_prod
    exact ⟨p, a, q, b, hp_prime, hq_prime, hpq, by omega, by omega,
      hcop_m0 p hp_mem, hcop_m0 q hq_mem, by rw [← hN_eq, ← hR_prod, mul_assoc]⟩

private lemma odd_prime_ge_add_two_of_lt {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp_odd : p % 2 = 1) (hq_odd : q % 2 = 1) (hlt : p < q) :
    p + 2 ≤ q := by
  have := hp.two_le; have := hq.two_le; omega

private lemma prime_sq_dvd_of_mem_cofactor {m0 N p : ℕ}
    (h_qpn : IsQuasiperfect N) (hdvd : m0 ^ 2 ∣ N) (hcop : (m0 ^ 2).Coprime (N / m0 ^ 2))
    (hp : p ∈ (N / m0 ^ 2).primeFactors) :
    p ^ 2 ∣ N / m0 ^ 2 ∧ p % 2 = 1 := by
  set R := N / m0 ^ 2
  have hN_eq : m0 ^ 2 * R = N := Nat.mul_div_cancel' hdvd
  have hp_prime := (Nat.mem_primeFactors.mp hp).1
  have hp_dvd_R := (Nat.mem_primeFactors.mp hp).2.1
  have hp_N : p ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp_prime, hN_eq ▸ dvd_mul_of_dvd_right hp_dvd_R _, Nat.ne_of_gt h_qpn.1⟩
  have hge2 := qpn_factorization_ge_two h_qpn hp_N
  have hp_sq_N : p ^ 2 ∣ N := (hp_prime.pow_dvd_iff_le_factorization (Nat.ne_of_gt h_qpn.1)).mpr hge2
  have hp_not_m0 : ¬ (p ∣ m0 ^ 2) := fun hdm =>
    hp_prime.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdm hp_dvd_R)
  have hcop_p2 : Nat.Coprime (p ^ 2) (m0 ^ 2) :=
    (hp_prime.coprime_iff_not_dvd.mpr hp_not_m0).pow_left 2
  have hp_sq_R : p ^ 2 ∣ R := hcop_p2.dvd_of_dvd_mul_left (hN_eq.symm ▸ hp_sq_N)
  obtain ⟨hodd, _, _⟩ := qpn_is_odd_square h_qpn
  have hp_ne2 : p ≠ 2 := by
    intro h2; subst h2
    have h2N : 2 ∣ N := hN_eq ▸ dvd_mul_of_dvd_right hp_dvd_R _
    have := Nat.mod_eq_zero_of_dvd h2N
    have := Nat.odd_iff.mp hodd; omega
  exact ⟨hp_sq_R, hp_prime.eq_two_or_odd.resolve_left hp_ne2⟩

private lemma oddSqProd_two_le_of_card_ge_two {ctx : BranchCtx} {m0 N : ℕ}
    (h_qpn : IsQuasiperfect N) (hctx : CtxHolds ctx N)
    (hpfx : ctx.prefixProd = m0 ^ 2) (hhi : ctx.higherDivs = [])
    (hcard : 2 ≤ (N / m0 ^ 2).primeFactors.card) :
    m0 ^ 2 * oddSqProd ctx.minPrime 2 ≤ N := by
  set R := N / m0 ^ 2
  have hdvd : m0 ^ 2 ∣ N := hpfx ▸ hctx.prefix_dvd
  have hcop : (m0 ^ 2).Coprime R := by
    have h := hctx.prefix_coprime; rw [hpfx] at h; exact h
  have hN_eq : m0 ^ 2 * R = N := Nat.mul_div_cancel' hdvd
  have hR_pos : 0 < R := by
    by_contra h0; have hR0 : R = 0 := Nat.eq_zero_of_not_pos h0
    rw [hR0, mul_zero] at hN_eq; have := h_qpn.1; omega
  rcases Finset.one_lt_card.mp (by omega : 1 < R.primeFactors.card) with ⟨x, hx, y, hy, hxy⟩
  have hmin : ∀ q ∈ R.primeFactors, ctx.minPrime ≤ q := by
    intro q hq
    have hqp := (Nat.mem_primeFactors.mp hq).1
    have hqd := (Nat.mem_primeFactors.mp hq).2.1
    have hq_not_pfx : ¬ (q ∣ ctx.prefixProd) := fun hdm => by
      rw [hpfx] at hdm
      exact hqp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdm hqd)
    exact hctx.min_prime_le q hqp (hN_eq ▸ dvd_mul_of_dvd_right hqd _) hq_not_pfx
      (fun k hk => by rw [hhi] at hk; simp at hk)
  have hpair : ∀ p q, p ∈ R.primeFactors → q ∈ R.primeFactors → p < q →
      oddSqProd ctx.minPrime 2 ≤ R := by
    intro p q hp hq hpq
    have ⟨hp_sq, hp_odd⟩ := prime_sq_dvd_of_mem_cofactor h_qpn hdvd hcop hp
    have ⟨hq_sq, hq_odd⟩ := prime_sq_dvd_of_mem_cofactor h_qpn hdvd hcop hq
    have hp_prime := (Nat.mem_primeFactors.mp hp).1
    have hq_prime := (Nat.mem_primeFactors.mp hq).1
    have hp_ge := hmin p hp
    have hq_ge : ctx.minPrime + 2 ≤ q :=
      le_trans (Nat.add_le_add_right hp_ge 2)
        (odd_prime_ge_add_two_of_lt hp_prime hq_prime hp_odd hq_odd hpq)
    have hcop_pq : Nat.Coprime (p ^ 2) (q ^ 2) :=
      ((Nat.coprime_primes hp_prime hq_prime).mpr (Nat.ne_of_lt hpq)).pow 2 2
    have hmul_dvd : p ^ 2 * q ^ 2 ∣ R := hcop_pq.mul_dvd_of_dvd_of_dvd hp_sq hq_sq
    have hle_R : p ^ 2 * q ^ 2 ≤ R := Nat.le_of_dvd hR_pos hmul_dvd
    have hodd_eq : oddSqProd ctx.minPrime 2 = ctx.minPrime ^ 2 * (ctx.minPrime + 2) ^ 2 := by
      simp only [oddSqProd, nat_add_eq, nat_mul_eq]; ring
    rw [hodd_eq]
    exact le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left hp_ge 2) (Nat.pow_le_pow_left hq_ge 2)) hle_R
  have hle : oddSqProd ctx.minPrime 2 ≤ R := by
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact hpair x y hx hy hlt
    · exact hpair y x hy hx hgt
  calc m0 ^ 2 * oddSqProd ctx.minPrime 2 ≤ m0 ^ 2 * R := Nat.mul_le_mul_left _ hle
    _ = N := hN_eq

private lemma oddSqProd_three_le_of_card_ge_three {ctx : BranchCtx} {m0 N : ℕ}
    (h_qpn : IsQuasiperfect N) (hctx : CtxHolds ctx N)
    (hpfx : ctx.prefixProd = m0 ^ 2) (hhi : ctx.higherDivs = [])
    (hcard : 3 ≤ (N / m0 ^ 2).primeFactors.card) :
    m0 ^ 2 * oddSqProd ctx.minPrime 3 ≤ N := by
  set R := N / m0 ^ 2
  have hdvd : m0 ^ 2 ∣ N := hpfx ▸ hctx.prefix_dvd
  have hcop : (m0 ^ 2).Coprime R := by
    have h := hctx.prefix_coprime; rw [hpfx] at h; exact h
  have hN_eq : m0 ^ 2 * R = N := Nat.mul_div_cancel' hdvd
  have hR_pos : 0 < R := by
    by_contra h0; have hR0 : R = 0 := Nat.eq_zero_of_not_pos h0
    rw [hR0, mul_zero] at hN_eq; have := h_qpn.1; omega
  have hmin : ∀ q ∈ R.primeFactors, ctx.minPrime ≤ q := by
    intro q hq
    have hqp := (Nat.mem_primeFactors.mp hq).1
    have hqd := (Nat.mem_primeFactors.mp hq).2.1
    have hq_not_pfx : ¬ (q ∣ ctx.prefixProd) := fun hdm => by
      rw [hpfx] at hdm
      exact hqp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hdm hqd)
    exact hctx.min_prime_le q hqp (hN_eq ▸ dvd_mul_of_dvd_right hqd _) hq_not_pfx
      (fun k hk => by rw [hhi] at hk; simp at hk)
  obtain ⟨s, hs_sub, hs_card⟩ := Finset.exists_subset_card_eq hcard
  have hlist_len : (s.sort (· ≤ ·)).length = 3 := by rw [Finset.length_sort, hs_card]
  rcases List.length_eq_three.mp hlist_len with ⟨p, q, r, hsort⟩
  have hmem_s : ∀ x ∈ [p, q, r], x ∈ R.primeFactors := fun x hx =>
    hs_sub ((Finset.mem_sort (· ≤ ·)).mp (hsort ▸ hx))
  have hsorted := s.pairwise_sort (· ≤ ·)
  have hnodup := s.sort_nodup (· ≤ ·)
  rw [hsort] at hsorted hnodup
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.nodup_cons, not_or] at hsorted hnodup
  have hpq : p < q := lt_of_le_of_ne hsorted.1.1 hnodup.1.1
  have hpr : p < r := lt_of_le_of_ne hsorted.1.2 hnodup.1.2
  have hqr : q < r := lt_of_le_of_ne hsorted.2.1 hnodup.2.1
  have hp : p ∈ R.primeFactors := hmem_s p (by simp)
  have hq : q ∈ R.primeFactors := hmem_s q (by simp)
  have hr : r ∈ R.primeFactors := hmem_s r (by simp)
  have ⟨hp_sq, hp_odd⟩ := prime_sq_dvd_of_mem_cofactor h_qpn hdvd hcop hp
  have ⟨hq_sq, hq_odd⟩ := prime_sq_dvd_of_mem_cofactor h_qpn hdvd hcop hq
  have ⟨hr_sq, hr_odd⟩ := prime_sq_dvd_of_mem_cofactor h_qpn hdvd hcop hr
  have hp_prime := (Nat.mem_primeFactors.mp hp).1
  have hq_prime := (Nat.mem_primeFactors.mp hq).1
  have hr_prime := (Nat.mem_primeFactors.mp hr).1
  have hp_ge := hmin p hp
  have hq_ge : ctx.minPrime + 2 ≤ q :=
    le_trans (Nat.add_le_add_right hp_ge 2)
      (odd_prime_ge_add_two_of_lt hp_prime hq_prime hp_odd hq_odd hpq)
  have hr_ge : ctx.minPrime + 4 ≤ r :=
    le_trans (Nat.add_le_add_right hq_ge 2)
      (odd_prime_ge_add_two_of_lt hq_prime hr_prime hq_odd hr_odd hqr)
  have hcop_pq : Nat.Coprime (p ^ 2) (q ^ 2) :=
    ((Nat.coprime_primes hp_prime hq_prime).mpr (Nat.ne_of_lt hpq)).pow 2 2
  have hcop_pqr : Nat.Coprime (p ^ 2 * q ^ 2) (r ^ 2) :=
    (((Nat.coprime_primes hp_prime hr_prime).mpr (Nat.ne_of_lt hpr)).pow 2 2).mul_left
      (((Nat.coprime_primes hq_prime hr_prime).mpr (Nat.ne_of_lt hqr)).pow 2 2)
  have hmul_dvd : p ^ 2 * q ^ 2 * r ^ 2 ∣ R :=
    hcop_pqr.mul_dvd_of_dvd_of_dvd (hcop_pq.mul_dvd_of_dvd_of_dvd hp_sq hq_sq) hr_sq
  have hle_R : p ^ 2 * q ^ 2 * r ^ 2 ≤ R := Nat.le_of_dvd hR_pos hmul_dvd
  have hodd_eq : oddSqProd ctx.minPrime 3 =
      ctx.minPrime ^ 2 * (ctx.minPrime + 2) ^ 2 * (ctx.minPrime + 4) ^ 2 := by
    simp only [oddSqProd, nat_add_eq, nat_mul_eq]; ring
  have hle : oddSqProd ctx.minPrime 3 ≤ R := by
    rw [hodd_eq]
    exact le_trans (Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.pow_le_pow_left hp_ge 2) (Nat.pow_le_pow_left hq_ge 2))
      (Nat.pow_le_pow_left hr_ge 2)) hle_R
  calc m0 ^ 2 * oddSqProd ctx.minPrime 3 ≤ m0 ^ 2 * R := Nat.mul_le_mul_left _ hle
    _ = N := hN_eq

/-! ### Main Polymorphic `RefutationTree` Branch Soundness Theorems -/

/-- **Active-`BranchCtx` Soundness of `checkEllipticTailBranchLeaf`**:
    every leaf accepted by `checkEllipticTailBranchLeaf` (standard `LeafReason`,
    `.ellipticTailOverflow`, `.ellipticTailOnePrime`, or `.ellipticTailTwoPrime`)
    refutes any quasiperfect number `N ≤ bound` satisfying `CtxHolds ctx N`. -/
@[ualbf_core_theorem]
theorem checkEllipticTailBranchLeaf_sound
    (h_omega : UALBF.QPN.PrasadSunitha.OmegaBoundsHyp)
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    (leaf : EllipticTailBranchLeaf)
    (ctx : BranchCtx) (bound N : ℕ)
    (h : checkEllipticTailBranchLeaf leaf ctx bound = true)
    (hctx : CtxHolds ctx N) (hN_le : N ≤ bound) (h_qpn : IsQuasiperfect N) :
    False := by
  cases leaf with
  | core reason =>
    exact checkLeaf_sound h_omega h hctx hN_le h_qpn
  | ellipticTailOverflow cert =>
    cases cert with
    | onePrimeOverflow m0 D m0Cert =>
      unfold checkEllipticTailBranchLeaf at h
      dsimp only at h
      rcases cond_false_true_tp h with ⟨hpfx_eq, h⟩
      rcases cond_false_true_tp h with ⟨hsig_eq, h⟩
      rcases cond_false_true_tp h with ⟨hne_qpn, hcert⟩
      simp only [nat_beq_eq_beq, nat_mul_eq, nat_add_eq, Bool.not_eq_true',
        beq_iff_eq, beq_eq_false_iff_ne] at hpfx_eq hsig_eq hne_qpn
      have hm0sq : m0 * m0 = m0 ^ 2 := (pow_two m0).symm
      rw [hm0sq] at hpfx_eq hne_qpn
      have hcert' := hcert
      unfold checkEllipticTailCert at hcert'
      rcases cond_false_true_tp hcert' with ⟨hpfx_ok, hov⟩
      obtain ⟨hm0_pos, hD_eq⟩ := checkPrefixSigmaSq_sound hpfx_ok
      simp only [nat_ble_eq_decide, nat_mul_eq, decide_eq_true_eq] at hov
      rw [hm0sq] at hov
      have hdvd : m0 ^ 2 ∣ N := hpfx_eq ▸ hctx.prefix_dvd
      have hcop : (m0 ^ 2).Coprime (N / m0 ^ 2) := hpfx_eq ▸ hctx.prefix_coprime
      set R := N / m0 ^ 2
      have hN_eq : m0 ^ 2 * R = N := Nat.mul_div_cancel' hdvd
      by_cases hR1 : R = 1
      · rw [hR1, mul_one] at hN_eq
        have h2 := h_qpn.2; rw [← hN_eq, hD_eq] at h2; exact hne_qpn h2
      · have hR_pos : 0 < R := by
          by_contra h0; have hR0 : R = 0 := Nat.eq_zero_of_not_pos h0
          rw [hR0, mul_zero] at hN_eq; have := h_qpn.1; omega
        have hR_gt1 : 1 < R := by omega
        have hlt := qpn_proper_unitary_sigma_lt_two_mul h_qpn (Nat.pow_pos hm0_pos) hR_gt1
          hN_eq.symm hcop
        rw [hD_eq] at hlt; omega
    | _ => simp [checkEllipticTailBranchLeaf] at h
  | ellipticTailOnePrime cert =>
    cases cert with
    | onePrimeFull m0 D m0Cert depth =>
      unfold checkEllipticTailBranchLeaf at h
      dsimp only at h
      rcases cond_false_true_tp h with ⟨hpfx_eq, h⟩
      rcases cond_false_true_tp h with ⟨hsig_eq, h⟩
      rcases cond_false_true_tp h with ⟨hhi_empty, h⟩
      rcases cond_false_true_tp h with ⟨_, h⟩
      rcases cond_false_true_tp h with ⟨hne_qpn, h⟩
      rcases cond_false_true_tp h with ⟨hbnd, hcert⟩
      simp only [nat_beq_eq_beq, nat_mul_eq, nat_add_eq, nat_blt_eq_decide, Bool.not_eq_true',
        List.isEmpty_iff, beq_iff_eq, beq_eq_false_iff_ne, decide_eq_true_eq]
        at hpfx_eq hsig_eq hhi_empty hne_qpn hbnd
      have hm0sq : m0 * m0 = m0 ^ 2 := (pow_two m0).symm
      rw [hm0sq] at hpfx_eq hne_qpn
      have hcert' := hcert
      unfold checkEllipticTailCert at hcert'
      rcases cond_false_true_tp hcert' with ⟨hpfx_ok, _⟩
      obtain ⟨hm0_pos, hD_eq⟩ := checkPrefixSigmaSq_sound hpfx_ok
      have hdec := odd_square_cofactor_eq_one_or_prime_pow_or_two_primes h_qpn hm0_pos
        (hpfx_eq ▸ hctx.prefix_dvd) (hpfx_eq ▸ hctx.prefix_coprime)
      set c := (N / m0 ^ 2).primeFactors.card
      by_cases hc0 : c = 0
      · have hN := hdec.1 hc0
        have h2 := h_qpn.2; rw [hN, hD_eq] at h2; exact hne_qpn h2
      · by_cases hc1 : c = 1
        · obtain ⟨p, a, hp, ha, hcop_p, hN⟩ := hdec.2.1 hc1
          exact checkEllipticTailCert_onePrimeFull_sound hcert p a hp ha hcop_p (hN ▸ h_qpn)
        · have hge2 : 2 ≤ c := by omega
          have hle := oddSqProd_two_le_of_card_ge_two h_qpn hctx hpfx_eq hhi_empty hge2
          rw [hpfx_eq] at hbnd; omega
    | _ => simp [checkEllipticTailBranchLeaf] at h
  | ellipticTailTwoPrime oneCert twoCert =>
    cases oneCert with
    | onePrimeFull m0 D m0Cert depth1 =>
      cases twoCert with
      | twoPrimeFull m0' D' m0Cert' pDepth qDepth =>
        unfold checkEllipticTailBranchLeaf at h
        dsimp only at h
        rcases cond_false_true_tp h with ⟨hm0_eq, h⟩
        rcases cond_false_true_tp h with ⟨hD_eq_b, h⟩
        rcases cond_false_true_tp h with ⟨hpfx_eq, h⟩
        rcases cond_false_true_tp h with ⟨hsig_eq, h⟩
        rcases cond_false_true_tp h with ⟨hhi_empty, h⟩
        rcases cond_false_true_tp h with ⟨_, h⟩
        rcases cond_false_true_tp h with ⟨hne_qpn, h⟩
        rcases cond_false_true_tp h with ⟨hbnd, h⟩
        rcases cond_false_true_tp h with ⟨hcert1, hcert2⟩
        simp only [nat_beq_eq_beq, nat_mul_eq, nat_add_eq, nat_blt_eq_decide, Bool.not_eq_true',
          List.isEmpty_iff, beq_iff_eq, beq_eq_false_iff_ne, decide_eq_true_eq]
          at hm0_eq hD_eq_b hpfx_eq hsig_eq hhi_empty hne_qpn hbnd
        subst hm0_eq; subst hD_eq_b
        have hm0sq : m0 * m0 = m0 ^ 2 := (pow_two m0).symm
        rw [hm0sq] at hpfx_eq hne_qpn
        have hcert1' := hcert1
        unfold checkEllipticTailCert at hcert1'
        rcases cond_false_true_tp hcert1' with ⟨hpfx_ok, _⟩
        obtain ⟨hm0_pos, hD_eq⟩ := checkPrefixSigmaSq_sound hpfx_ok
        have hdec := odd_square_cofactor_eq_one_or_prime_pow_or_two_primes h_qpn hm0_pos
          (hpfx_eq ▸ hctx.prefix_dvd) (hpfx_eq ▸ hctx.prefix_coprime)
        set c := (N / m0 ^ 2).primeFactors.card
        by_cases hc0 : c = 0
        · have hN := hdec.1 hc0
          have h2 := h_qpn.2; rw [hN, hD_eq] at h2; exact hne_qpn h2
        · by_cases hc1 : c = 1
          · obtain ⟨p, a, hp, ha, hcop_p, hN⟩ := hdec.2.1 hc1
            exact checkEllipticTailCert_onePrimeFull_sound hcert1 p a hp ha hcop_p (hN ▸ h_qpn)
          · by_cases hc2 : c = 2
            · obtain ⟨p, a, q, b, hp, hq, hpq, ha, hb, hcop_p, hcop_q, hN⟩ := hdec.2.2 hc2
              exact checkEllipticTailCert_twoPrimeFull_sound h_floor hcert2 p a q b hp hq hpq ha hb
                hcop_p hcop_q (hN ▸ h_qpn)
            · have hge3 : 3 ≤ c := by omega
              have hle := oddSqProd_three_le_of_card_ge_three h_qpn hctx hpfx_eq hhi_empty hge3
              rw [hpfx_eq] at hbnd; omega
      | _ => simp [checkEllipticTailBranchLeaf] at h
    | _ => simp [checkEllipticTailBranchLeaf] at h

/-- **Monolithic `EllipticTailBranchTree` Soundness** via `checkRefutationTree_sound`. -/
@[ualbf_core_theorem]
theorem checkEllipticTailBranchTree_sound
    (h_omega : UALBF.QPN.PrasadSunitha.OmegaBoundsHyp)
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    (tree : EllipticTailBranchTree) (bound : ℕ)
    (h : checkRefutationTree checkEllipticTailBranchLeaf tree bound = true) :
    ∀ N ≤ bound, ¬ IsQuasiperfect N :=
  checkRefutationTree_sound checkEllipticTailBranchLeaf
    (checkEllipticTailBranchLeaf_sound h_omega h_floor)
    tree bound h

/-- **Sharded `EllipticTailBranchTree` Soundness** via `checkShardedRefutationTree_sound`. -/
@[ualbf_core_theorem]
theorem checkShardedEllipticTailBranchTree_sound
    (h_omega : UALBF.QPN.PrasadSunitha.OmegaBoundsHyp)
    (h_floor : checkFloorTable improvedPrimeFloorTable = true)
    (root : EllipticTailBranchTree) (bound : ℕ)
    (specs : List ShardSpec) (shards : String → Option EllipticTailBranchTree)
    (h : checkShardedRefutationTree checkEllipticTailBranchLeaf root bound specs shards = true) :
    ∀ N ≤ bound, ¬ IsQuasiperfect N :=
  checkShardedRefutationTree_sound checkEllipticTailBranchLeaf
    (checkEllipticTailBranchLeaf_sound h_omega h_floor)
    root bound specs shards h

end UALBF.Certificate.EllipticTailCert
