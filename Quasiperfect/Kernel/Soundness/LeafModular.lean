import Quasiperfect.Kernel.Soundness.LeafModular.Touchard
import Quasiperfect.Kernel.Soundness.LeafModular.Parity
import Quasiperfect.Kernel.Soundness.LeafModular.Mod16
import Quasiperfect.Kernel.ReflectiveCertSoundness.Entries

namespace UALBF.Certificate.Soundness
open UALBF UALBF.Certificate UALBF.QPN.BasicProperties UALBF.QPN.Valuation
open UALBF.QPN.SieveSoundness UALBF.QPN.Bipartition

theorem checkLeaf_mod8ExpBound_sound {p e : Nat} {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLeaf (.mod8ExpBound p e) ctx bound = true)
    (hctx : CtxHolds ctx N)
    (_hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False := by
  simp only [checkLeaf, nat_mul_eq, Bool.and_eq_true] at hleaf
  rcases hleaf with ⟨hhas, hcond⟩
  unfold BranchCtx.hasExactVal at hhas
  rw [List.any_eq_true] at hhas
  rcases hhas with ⟨⟨p', e'⟩, hmem, hpe⟩
  simp only [nat_beq_eq_beq, Bool.and_eq_true, beq_iff_eq] at hpe
  rcases hpe with ⟨rfl, rfl⟩
  rcases hctx.exact_valid p' e' hmem with ⟨hp_prime, _, he1, hexact⟩
  have hp_dvd : p' ∣ N := dvd_trans (dvd_pow_self p' (by omega)) hexact.1
  have hp_pf : p' ∈ N.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd, Nat.ne_of_gt h_qpn.1⟩
  have hfac_eq : N.factorization p' = 2 * e' := by
    have hge : 2 * e' ≤ N.factorization p' :=
      (hp_prime.pow_dvd_iff_le_factorization (Nat.ne_of_gt h_qpn.1)).mp hexact.1
    have hlt : ¬ (2 * e' + 1 ≤ N.factorization p') := by
      intro hle
      exact hexact.2 ((hp_prime.pow_dvd_iff_le_factorization (Nat.ne_of_gt h_qpn.1)).mpr hle)
    omega
  exact UALBF.QPN.ReflectiveCertSoundness.checkMod8Invalid_sound h_qpn hp_pf hcond hfac_eq


/-- Soundness of the `suffixCongruence` leaf rule. -/
theorem checkLeaf_suffixCongruence_sound {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLeaf .suffixCongruence ctx bound = true)
    (hctx : CtxHolds ctx N)
    (_hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False := by
  unfold checkLeaf at hleaf
  cases hfs : ctx.fixedSuffix with
  | none =>
    rw [hfs] at hleaf
    simp at hleaf
  | some z =>
    rw [hfs] at hleaf
    simp only [nat_blt_eq_decide, nat_beq_eq_beq, nat_mod_eq, nat_add_eq, nat_mul_eq,
      Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at hleaf
    rcases hleaf with ⟨hsp_pos, hmod_ne⟩
    have hNz : N = ctx.prefixProd * (z * z) := hctx.fixed_suffix z hfs
    have hz_pos : 0 < z * z := by
      by_contra h0
      have : z * z = 0 := by omega
      rw [this, Nat.mul_zero] at hNz
      have := h_qpn.1
      omega
    have hdiv_eq : N / ctx.prefixProd = z * z := by
      rw [hNz, Nat.mul_div_cancel_left _ hctx.prefix_pos]
    have hcop : ctx.prefixProd.Coprime (z * z) := by
      rw [← hdiv_eq]
      exact hctx.prefix_coprime
    let b : UALBF.Bipartition :=
      { N := N, N_L := ctx.prefixProd, N_R := z * z,
        h_mul := hNz, h_pos := ⟨hctx.prefix_pos, hz_pos⟩, h_coprime := hcop }
    have hne : (b.N_R : ZMod (sigma b.N_L)) * (2 * b.N_L : ZMod (sigma b.N_L)) ≠ -1 := by
      have hsp_eq : sigma b.N_L = ctx.sigmaPrefix := hctx.prefix_sigma.symm
      rw [hsp_eq]
      have hcast : (2 * b.N_L : ZMod ctx.sigmaPrefix) = ((2 * ctx.prefixProd : Nat) : ZMod ctx.sigmaPrefix) := by
        push_cast
        rfl
      rw [hcast]
      exact zmod_mul_ne_neg_one_of_mod_ne_zero hsp_pos hmod_ne
    exact no_solution_no_qpn b hne h_qpn


/-- Soundness of the `directCheck` leaf rule. -/
theorem checkLeaf_directCheck_sound {zWitness : Option FactorCert} {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLeaf (.directCheck zWitness) ctx bound = true)
    (hctx : CtxHolds ctx N)
    (_hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False := by
  unfold checkLeaf at hleaf
  cases hfs : ctx.fixedSuffix with
  | none =>
    rw [hfs] at hleaf
    simp at hleaf
  | some z =>
    rw [hfs] at hleaf
    dsimp only at hleaf
    cases hsig : sigmaSquareWithWitness z zWitness with
    | none =>
      rw [hsig] at hleaf
      simp at hleaf
    | some sigZ2 =>
      rw [hsig] at hleaf
      simp only [nat_beq_eq_beq, nat_mul_eq, nat_add_eq, Bool.not_eq_true',
        beq_eq_false_iff_ne] at hleaf
      have hsigmaNat_all : ∀ k, sigmaNat k = sigma k := fun k => by
        cases k with
        | zero => rfl
        | succ k' => exact sigmaNat_eq_sigma (Nat.succ_pos k')
      have hNz : N = ctx.prefixProd * (z * z) := hctx.fixed_suffix z hfs
      have hdiv_eq : N / ctx.prefixProd = z * z := by
        rw [hNz, Nat.mul_div_cancel_left _ hctx.prefix_pos]
      have hsigma_mul : sigma N = ctx.sigmaPrefix * sigma (z * z) := by
        rw [hctx.prefix_sigma, ← hdiv_eq]
        have hN_eq : N = ctx.prefixProd * (N / ctx.prefixProd) :=
          (Nat.mul_div_cancel' hctx.prefix_dvd).symm
        conv_lhs => rw [hN_eq]
        unfold sigma
        exact Nat.Coprime.sum_divisors_mul hctx.prefix_coprime
      have hsig_eq : sigZ2 = sigma (z * z) :=
        WitnessSoundness.sigmaSquareWithWitness_sound z zWitness sigZ2 hsig hsigmaNat_all
      rw [hsig_eq, ← hsigma_mul, ← hNz] at hleaf
      exact hleaf h_qpn.2


/-- Soundness of the `prefixSigmaCoprime` leaf rule. -/
theorem checkLeaf_prefixSigmaCoprime_sound {d : Nat} {ctx : BranchCtx} {bound N : Nat}
    (hleaf : checkLeaf (.prefixSigmaCoprime d) ctx bound = true)
    (hctx : CtxHolds ctx N)
    (_hN_le : N ≤ bound)
    (h_qpn : IsQuasiperfect N) :
    False := by
  simp only [checkLeaf, nat_blt_eq_decide, nat_beq_eq_beq, nat_mod_eq, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq] at hleaf
  rcases hleaf with ⟨⟨hd_gt1, hd_pref⟩, hd_sig⟩
  have hd_dvd_pref : d ∣ ctx.prefixProd := Nat.dvd_of_mod_eq_zero hd_pref
  have hd_dvd_sig : d ∣ ctx.sigmaPrefix := Nat.dvd_of_mod_eq_zero hd_sig
  have hd_dvd_N : d ∣ N := dvd_trans hd_dvd_pref hctx.prefix_dvd
  have hN_eq : N = ctx.prefixProd * (N / ctx.prefixProd) :=
    (Nat.mul_div_cancel' hctx.prefix_dvd).symm
  have hsigma_mul : sigma N = ctx.sigmaPrefix * sigma (N / ctx.prefixProd) := by
    rw [hctx.prefix_sigma]
    conv_lhs => rw [hN_eq]
    unfold sigma
    exact Nat.Coprime.sum_divisors_mul hctx.prefix_coprime
  have hd_dvd_sigmaN : d ∣ sigma N := by
    rw [hsigma_mul]
    exact dvd_mul_of_dvd_left hd_dvd_sig _
  have hd_dvd_2N : d ∣ 2 * N := dvd_mul_of_dvd_right hd_dvd_N 2
  have hd_dvd_2N1 : d ∣ 2 * N + 1 := by rw [← h_qpn.2]; exact hd_dvd_sigmaN
  have hd_dvd_1 : d ∣ 1 := (Nat.dvd_add_right hd_dvd_2N).mp hd_dvd_2N1
  have hd_le_1 : d ≤ 1 := Nat.le_of_dvd (by decide) hd_dvd_1
  omega


end UALBF.Certificate.Soundness
