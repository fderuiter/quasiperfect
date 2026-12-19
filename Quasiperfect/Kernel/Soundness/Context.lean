import Quasiperfect.Kernel.Soundness.ContextBase

namespace UALBF.Certificate.Soundness
open UALBF UALBF.Certificate UALBF.QPN.BasicProperties

lemma ctxHolds_withExcluded {ctx : BranchCtx} {N p : Nat}
    (hctx : CtxHolds ctx N) (hodd : Odd N) (hp_odd : p % 2 = 1) (hnotdvd : ¬ (p ∣ N)) :
    CtxHolds (ctx.withExcluded p) N where
  exact_valid := hctx.exact_valid
  exact_nodup := hctx.exact_nodup
  prefix_pos := hctx.prefix_pos
  prefix_sq := hctx.prefix_sq
  prefix_dvd := hctx.prefix_dvd
  prefix_coprime := hctx.prefix_coprime
  prefix_sigma := hctx.prefix_sigma
  prefix_prime_dvd := hctx.prefix_prime_dvd
  excluded_not_dvd := by
    intro q hq
    simp only [BranchCtx.withExcluded, List.mem_cons] at hq
    rcases hq with rfl | hmem
    · exact hnotdvd
    · exact hctx.excluded_not_dvd q hmem
  higher_valid := hctx.higher_valid
  higher_nodup := hctx.higher_nodup
  min_prime_le := by
    intro q hq hqdvd hqnotpref hqnothi
    have hq_ne_p : q ≠ p := by
      intro h
      subst h
      exact hnotdvd hqdvd
    exact advanceMinPrime_le hctx hodd hp_odd hq hqdvd hq_ne_p hqnotpref hqnothi
  fixed_suffix := hctx.fixed_suffix

private lemma removeHigherPrime_mem {hs : List (Nat × Nat)} {p q k : Nat} :
    (q, k) ∈ removeHigherPrime hs p ↔ (q, k) ∈ hs ∧ q ≠ p := by
  simp [removeHigherPrime, nat_beq_eq_beq]

private lemma removeHigherPrime_nodup {hs : List (Nat × Nat)} {p : Nat}
    (hn : (hs.map Prod.fst).Nodup) :
    ((removeHigherPrime hs p).map Prod.fst).Nodup := by
  unfold removeHigherPrime
  induction hs with
  | nil => simp
  | cons pk rest ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    simp only [List.filter_cons]
    split
    · rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hn.2⟩
      intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨ab, hab, heq⟩
      rw [List.mem_filter] at hab
      exact hn.1 (List.mem_map.mpr ⟨ab, hab.1, heq⟩)
    · exact ih hn.2

lemma ctxHolds_withHigher {ctx : BranchCtx} {N p e : Nat}
    (hctx : CtxHolds ctx N) (hodd : Odd N) (hp_prime : p.Prime) (hp_odd : p % 2 = 1)
    (hp_not_exact : ctx.hasExactPrime p = false)
    (hp_dvd : p ^ (2 * e + 2) ∣ N) :
    CtxHolds (ctx.withHigher p e) N where
  exact_valid := hctx.exact_valid
  exact_nodup := hctx.exact_nodup
  prefix_pos := hctx.prefix_pos
  prefix_sq := hctx.prefix_sq
  prefix_dvd := hctx.prefix_dvd
  prefix_coprime := hctx.prefix_coprime
  prefix_sigma := hctx.prefix_sigma
  prefix_prime_dvd := hctx.prefix_prime_dvd
  excluded_not_dvd := hctx.excluded_not_dvd
  higher_valid := by
    intro q k hmem
    simp only [BranchCtx.withHigher, setHigherDiv, List.mem_cons, removeHigherPrime_mem] at hmem
    rcases hmem with h_eq | ⟨h_old, _⟩
    · rcases Prod.mk.inj h_eq with ⟨rfl, rfl⟩
      refine ⟨hp_prime, by rw [nat_add_eq, nat_mul_eq]; omega, hp_dvd, ?_⟩
      intro hdvd_pref
      rcases (hctx.prefix_prime_dvd q hp_prime).mp hdvd_pref with ⟨e', he'⟩
      have : ctx.hasExactPrime q = true := by
        unfold BranchCtx.hasExactPrime
        exact List.any_eq_true.mpr ⟨(q, e'), he', by simp⟩
      rw [this] at hp_not_exact
      exact Bool.noConfusion hp_not_exact
    · exact hctx.higher_valid q k h_old
  higher_nodup := by
    simp only [BranchCtx.withHigher, setHigherDiv, List.map_cons, List.nodup_cons]
    refine ⟨?_, removeHigherPrime_nodup hctx.higher_nodup⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨⟨q, k⟩, hq, heq⟩
    simp only at heq
    subst heq
    exact (removeHigherPrime_mem.mp hq).2 rfl
  min_prime_le := by
    intro q hq hqdvd hqnotpref hqnothi
    have hq_ne_p : q ≠ p := by
      intro h
      subst h
      exact hqnothi (2 * e + 2) (by simp [BranchCtx.withHigher, setHigherDiv])
    have hqnothi_old : ∀ k, (q, k) ∉ ctx.higherDivs := by
      intro k hmem
      exact hqnothi k (by simp [BranchCtx.withHigher, setHigherDiv, removeHigherPrime_mem, hmem, hq_ne_p])
    exact advanceMinPrime_le hctx hodd hp_odd hq hqdvd hq_ne_p hqnotpref hqnothi_old
  fixed_suffix := hctx.fixed_suffix

lemma ctxHolds_withExact {ctx : BranchCtx} {N p e : Nat}
    (hctx : CtxHolds ctx N) (hodd : Odd N) (hp_prime : p.Prime) (hp_odd : p % 2 = 1) (he1 : 1 ≤ e)
    (hp_not_exact : ctx.hasExactPrime p = false)
    (hexact : ExactValuation p (2 * e) N) :
    CtxHolds (ctx.withExact p e) N := by
  have hp_not_dvd_pref : ¬ (p ∣ ctx.prefixProd) := by
    intro hdvd
    rcases (hctx.prefix_prime_dvd p hp_prime).mp hdvd with ⟨e', he'⟩
    have : ctx.hasExactPrime p = true := by
      unfold BranchCtx.hasExactPrime
      exact List.any_eq_true.mpr ⟨(p, e'), he', by simp⟩
    rw [this] at hp_not_exact
    exact Bool.noConfusion hp_not_exact
  have hcop_pref_pe : ctx.prefixProd.Coprime (p ^ (2 * e)) := by
    apply Nat.Coprime.pow_right
    exact (hp_prime.coprime_iff_not_dvd.mpr hp_not_dvd_pref).symm
  have hnew_dvd : ctx.prefixProd * p ^ (2 * e) ∣ N :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop_pref_pe hctx.prefix_dvd hexact.1
  have hpe_pos : 0 < p ^ (2 * e) := pow_pos hp_prime.pos (2 * e)
  have hnew_pos : 0 < ctx.prefixProd * p ^ (2 * e) := Nat.mul_pos hctx.prefix_pos hpe_pos
  have hnew_coprime : (ctx.prefixProd * p ^ (2 * e)).Coprime (N / (ctx.prefixProd * p ^ (2 * e))) := by
    apply Nat.Coprime.mul_left
    · have hdiv_dvd : N / (ctx.prefixProd * p ^ (2 * e)) ∣ N / ctx.prefixProd := by
        rcases hnew_dvd with ⟨m, hm⟩
        have h1 : N / (ctx.prefixProd * p ^ (2 * e)) = m := by
          rw [hm, Nat.mul_div_cancel_left _ hnew_pos]
        have h2 : N / ctx.prefixProd = p ^ (2 * e) * m := by
          rw [hm, Nat.mul_assoc, Nat.mul_div_cancel_left _ hctx.prefix_pos]
        rw [h1, h2]
        exact dvd_mul_left m (p ^ (2 * e))
      exact Nat.Coprime.coprime_dvd_right hdiv_dvd hctx.prefix_coprime
    · apply Nat.Coprime.pow_left
      rw [hp_prime.coprime_iff_not_dvd]
      intro hp_dvd_q
      rcases hnew_dvd with ⟨m, hm⟩
      have hm_eq : N / (ctx.prefixProd * p ^ (2 * e)) = m := by
        rw [hm, Nat.mul_div_cancel_left _ hnew_pos]
      rw [hm_eq] at hp_dvd_q
      rcases hp_dvd_q with ⟨r, hr⟩
      have hcontra : p ^ (2 * e + 1) ∣ N := by
        refine ⟨ctx.prefixProd * r, ?_⟩
        rw [hm, hr, pow_succ]
        ring
      exact hexact.2 hcontra
  refine
    { exact_valid := by
        intro q e' hmem
        simp only [BranchCtx.withExact, List.mem_cons] at hmem
        rcases hmem with h_eq | h_old
        · rcases Prod.mk.inj h_eq with ⟨rfl, rfl⟩
          exact ⟨hp_prime, hp_odd, he1, hexact⟩
        · exact hctx.exact_valid q e' h_old
      exact_nodup := by
        simp only [BranchCtx.withExact, List.map_cons, List.nodup_cons]
        refine ⟨?_, hctx.exact_nodup⟩
        intro hmem
        rw [List.mem_map] at hmem
        rcases hmem with ⟨⟨q, e'⟩, hq, heq⟩
        simp only at heq
        subst heq
        have : ctx.hasExactPrime q = true := by
          unfold BranchCtx.hasExactPrime
          exact List.any_eq_true.mpr ⟨(q, e'), hq, by simp⟩
        rw [this] at hp_not_exact
        exact Bool.noConfusion hp_not_exact
      prefix_pos := hnew_pos
      prefix_sq := by
        rcases hctx.prefix_sq with ⟨a, ha⟩
        refine ⟨a * p ^ e, ?_⟩
        simp only [BranchCtx.withExact, nat_mul_eq, nat_pow_eq, ha]
        ring
      prefix_dvd := hnew_dvd
      prefix_coprime := hnew_coprime
      prefix_sigma := by
        simp only [BranchCtx.withExact, nat_mul_eq, nat_pow_eq]
        rw [hctx.prefix_sigma, sigmaPrimePow_eq_sigma hp_prime (2 * e)]
        unfold sigma
        exact (Nat.Coprime.sum_divisors_mul hcop_pref_pe).symm
      prefix_prime_dvd := by
        intro q hq
        simp only [BranchCtx.withExact, nat_mul_eq, nat_pow_eq, List.mem_cons]
        constructor
        · intro hdvd
          rcases hq.dvd_mul.mp hdvd with hdvd1 | hdvd2
          · rcases (hctx.prefix_prime_dvd q hq).mp hdvd1 with ⟨e', he'⟩
            exact ⟨e', Or.inr he'⟩
          · have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp_prime).mp (hq.dvd_of_dvd_pow hdvd2)
            subst hqp
            exact ⟨e, Or.inl rfl⟩
        · rintro ⟨e', h_eq | h_old⟩
          · rcases Prod.mk.inj h_eq with ⟨rfl, rfl⟩
            exact dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _
          · exact dvd_mul_of_dvd_left ((hctx.prefix_prime_dvd q hq).mpr ⟨e', h_old⟩) _
      excluded_not_dvd := hctx.excluded_not_dvd
      higher_valid := by
        intro q k hmem
        rcases removeHigherPrime_mem.mp hmem with ⟨h_old, hq_ne⟩
        rcases hctx.higher_valid q k h_old with ⟨hq_prime, hk1, hqk_dvd, hq_not_pref⟩
        refine ⟨hq_prime, hk1, hqk_dvd, ?_⟩
        intro hdvd_new
        simp only [BranchCtx.withExact, nat_mul_eq, nat_pow_eq] at hdvd_new
        rcases hq_prime.dvd_mul.mp hdvd_new with h1 | h2
        · exact hq_not_pref h1
        · have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq_prime hp_prime).mp (hq_prime.dvd_of_dvd_pow h2)
          exact hq_ne hqp
      higher_nodup := removeHigherPrime_nodup hctx.higher_nodup
      min_prime_le := by
        intro q hq hqdvd hqnotpref hqnothi
        simp only [BranchCtx.withExact, nat_mul_eq, nat_pow_eq] at hqnotpref
        have hq_ne_p : q ≠ p := by
          intro h
          subst h
          exact hqnotpref (dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _)
        have hqnotpref_old : ¬ (q ∣ ctx.prefixProd) := by
          intro h
          exact hqnotpref (dvd_mul_of_dvd_left h _)
        have hqnothi_old : ∀ k, (q, k) ∉ ctx.higherDivs := by
          intro k hmem
          exact hqnothi k (removeHigherPrime_mem.mpr ⟨hmem, hq_ne_p⟩)
        exact advanceMinPrime_le hctx hodd hp_odd hq hqdvd hq_ne_p hqnotpref_old hqnothi_old
      fixed_suffix := by
        intro z hz
        simp [BranchCtx.withExact] at hz }

end UALBF.Certificate.Soundness
