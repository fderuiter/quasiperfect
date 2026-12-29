import Quasiperfect.Kernel.HagisCohenVerifier
import QuasiperfectCerts.ValuationOrderCert
import Quasiperfect.BaselineLowerBound
import Quasiperfect.CoprimePartitionOmega

/-!
# Pure-Kernel 28-Factor and Odd-Square Bounds for `gcd(N, 105) = 1`

Proves unconditionally that every quasiperfect number `N` with `gcd(N, 105) = 1`
has at least `28` distinct prime factors (`28 ≤ N.primeFactors.card`) and satisfies
the exact 97-digit odd-square magnitude floor (`6.271 × 10^96`), purely by Lean 4
kernel reduction (`rfl` / `decide`) with zero custom axioms, zero `sorry`, and
zero `native_decide`.

For `gcd(N, 105) = 1` and `ω(N) ≤ 27`, Euler-product monotonicity forces the
19-prime prefix `P19_cop105 = {11, ..., 83} ⊆ N.primeFactors`. Initializing all
19 prefix entries with their certified valuation floors (`improvedPrimeFloorTable_sound`
+ Cattaneo mod-8 rules), the pure-kernel `Cert` refutation tree branches over the
remaining 8 prime slots, prunes deficient tails via `Cert.deficient`, closes
abundant leaves via `Cert.abundant`, and refutes all 33 surviving 27-prime tuples
in 204 `Cert.splitExp` nodes (max depth 17) using `ExpWitness.mod8` and
`ExpWitness.cattaneo`.
-/

namespace UALBF.QPN.HagisCohen

set_option maxRecDepth 4096

open UALBF UALBF.QPN.BasicProperties UALBF.QPN.Valuation
open UALBF.QPN.ValuationOrder UALBF.QPN.ValuationOrderCert
open UALBF.QPN.PrasadSunitha UALBF.QPN.AnalyticalLowerBound

private abbrev A := Cert.abundant
private abbrev D := Cert.deficient
private abbrev S := Cert.splitExp
private abbrev B := Cert.branchNext
private abbrev m8 := ExpWitness.mod8
private abbrev ct := ExpWitness.cattaneo

private def mod8Floor (p : ℕ) : ℕ :=
  if p % 8 = 5 then 6 else if p % 8 = 3 then 4 else 2

private def certFloorAux (p : ℕ) : List PrimeFloorEntry → ℕ
  | [] => 2
  | e :: rest => if e.p == p then e.floor else certFloorAux p rest

private def minFloorCop105 (p : ℕ) : ℕ :=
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

private lemma minFloorCop105_le_factorization {N p : ℕ} (h_qpn : IsQuasiperfect N)
    (hp : p ∈ N.primeFactors) : minFloorCop105 p ≤ N.factorization p := by
  unfold minFloorCop105
  exact Nat.max_le.mpr
    ⟨mod8Floor_le_factorization h_qpn hp,
      certFloorAux_le_factorization h_qpn hp improvedPrimeFloorTable
        (fun e he hmem => improvedPrimeFloorTable_sound e he h_qpn hmem)⟩

/-- Forced 19-prime prefix `[11..83]` for `gcd(N, 105) = 1` and `ω(N) ≤ 27`. -/
def P19_cop105 : List ℕ :=
  [11, 13, 17, 19, 23, 29, 31, 37, 41, (42 + 1), 47, 53, 59, 61, 67, 71, 73, 79, 83]

/-- First 28 primes coprime to `105` (`[11..131]`). -/
def P28_cop105 : List ℕ :=
  [11, 13, 17, 19, 23, 29, 31, 37, 41, (42 + 1), 47, 53, 59, 61, 67, 71, 73, 79, 83,
   89, 97, 101, 103, 107, 109, 113, 127, 131]

private lemma prod_ratio_lt_of_list (ps : List ℕ) (a b : ℕ)
    (h_nodup : ps.Nodup) (h_ge2 : ∀ p ∈ ps, 2 ≤ p) (hb : 0 < b)
    (h_nat : b * ps.prod < a * (ps.map (· - 1)).prod) :
    ∏ p ∈ ps.toFinset, ((p : ℚ) / ((p : ℚ) - 1)) < (a : ℚ) / (b : ℚ) := by
  have h_den_pos : (0 : ℚ) < ∏ p ∈ ps.toFinset, ((p : ℚ) - 1) := by
    apply Finset.prod_pos
    intro p hp
    have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast h_ge2 p (List.mem_toFinset.mp hp)
    linarith
  have hb_pos : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  rw [Finset.prod_div_distrib, div_lt_div_iff₀ h_den_pos hb_pos]
  have h_num : (∏ p ∈ ps.toFinset, (p : ℚ)) = (ps.prod : ℚ) := by
    rw [← Nat.cast_prod, List.prod_toFinset (fun p => p) h_nodup]
    simp
  have h_den : (∏ p ∈ ps.toFinset, ((p : ℚ) - 1)) =
      (((ps.map (fun p : ℕ => p - 1)).prod : ℕ) : ℚ) := by
    have h_eq : (∏ p ∈ ps.toFinset, ((p : ℚ) - 1)) =
        ∏ p ∈ ps.toFinset, (((p - 1 : ℕ) : ℚ)) := by
      apply Finset.prod_congr rfl
      intro p hp
      have hp1 : 1 ≤ p := by have := h_ge2 p (List.mem_toFinset.mp hp); omega
      rw [Nat.cast_sub hp1, Nat.cast_one]
    rw [h_eq, ← Nat.cast_prod, List.prod_toFinset (fun p : ℕ => p - 1) h_nodup]
  rw [h_num, h_den, mul_comm (ps.prod : ℚ) (b : ℚ)]
  exact_mod_cast h_nat

private lemma qpn_coprime_105_omega_le_27_P19_subset {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_cop : N.gcd 105 = 1) (h_le27 : N.primeFactors.card ≤ 27) :
    ∀ q ∈ P19_cop105, q ∈ N.primeFactors := by
  intro q hq_mem
  by_contra hq_not
  let S' : Finset ℕ := insert q N.primeFactors
  have h_card : S'.card ≤ P28_cop105.toFinset.card := by
    have hcard28 : P28_cop105.toFinset.card = 28 := by decide
    rw [Finset.card_insert_of_notMem hq_not]
    omega
  have hq_prime : q.Prime := (by decide : ∀ r ∈ P19_cop105, r.Prime) q hq_mem
  have hq_ge11 : 11 ≤ q := (by decide : ∀ r ∈ P19_cop105, 11 ≤ r) q hq_mem
  have hq_le83 : q ≤ 83 := (by decide : ∀ r ∈ P19_cop105, r ≤ 83) q hq_mem
  have h_ge2 : ∀ p ∈ S', 2 ≤ p := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hpN
    · exact hq_prime.two_le
    · exact (Nat.prime_of_mem_primeFactors hpN).two_le
  have h_head : ∀ p ∈ S', p ≤ 132 → p ∈ P28_cop105.toFinset := by
    intro p hp hle
    have h_dec : ∀ r ∈ Finset.Icc 11 132, r.Prime → r ∈ P28_cop105.toFinset := by decide
    rcases Finset.mem_insert.mp hp with rfl | hpN
    · exact h_dec p (Finset.mem_Icc.mpr ⟨hq_ge11, hle⟩) hq_prime
    · exact h_dec p (Finset.mem_Icc.mpr ⟨qpn_coprime_105_primes_ge_11 h_qpn h_cop p hpN, hle⟩)
        (Nat.prime_of_mem_primeFactors hpN)
  have h_le_prod := prod_ratio_le_of_head_subset S' P28_cop105.toFinset 133
    (by decide) h_ge2 h_head
    (by decide : ∀ p ∈ P28_cop105.toFinset, 2 ≤ p ∧ p ≤ 133 - 2)
    h_card
  have h_split :
      ∏ p ∈ S', ((p : ℚ) / ((p : ℚ) - 1)) =
        ((q : ℚ) / ((q : ℚ) - 1)) *
          ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) :=
    Finset.prod_insert hq_not
  have hq_ratio : (83 : ℚ) / 82 ≤ (q : ℚ) / ((q : ℚ) - 1) := by
    have hq_ge11' : (11 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hq_ge11
    have hq_le83' : (q : ℚ) ≤ 83 := by exact_mod_cast hq_le83
    rw [div_le_div_iff₀ (by norm_num) (by linarith)]
    linarith
  have h_gt2 : (2 : ℚ) < ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) :=
    qpn_prod_ratio_gt_two h_qpn
  have h_lt :
      ∏ p ∈ P28_cop105.toFinset, ((p : ℚ) / ((p : ℚ) - 1)) < (166 : ℚ) / 82 :=
    prod_ratio_lt_of_list P28_cop105 166 82 (by decide) (by decide) (by decide) (by decide)
  have h_prod_gt :
      (166 : ℚ) / 82 < ∏ p ∈ S', ((p : ℚ) / ((p : ℚ) - 1)) := by
    rw [h_split]
    have h1 : (83 : ℚ) / 82 * 2 < (83 : ℚ) / 82 *
        ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := by
      nlinarith
    have h2 : (83 : ℚ) / 82 * ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) ≤
        ((q : ℚ) / ((q : ℚ) - 1)) * ∏ p ∈ N.primeFactors, ((p : ℚ) / ((p : ℚ) - 1)) := by
      nlinarith
    linarith
  linarith

/-- Initial entry state for the forced 19-prime prefix `P19_cop105 = {11, ..., 83}`
    with certified valuation floors. -/
private def esP19 : List Entry :=
  P19_cop105.map (fun p => { p := p, e := minFloorCop105 p, fixed := false })

/-- Pure-kernel certificate refuting `gcd(N, 105) = 1 ∧ ω(N) ≤ 27` from `esP19`,
    `lastP = 83`, and `rem = 8`. -/
private def coprime105Cert : Cert :=
  (B [(89, 2, [], (B [(97, 2, [], (B [(101, 6, [(2, m8), (4, m8)], (B [(103, 2, [], (B [(107, 4,
  [(2, m8)], (B [(109, 6, [(2, m8), (4, m8)], (B [(113, 10, [(2, (ct 13)), (4, m8), (6, m8), (8,
  (ct 13))], (B [(127, 2, [], A), (131, 8, [(2, m8), (4, (ct 5)), (6, m8)], A), (137, 10, [(2, (ct
  7)), (4, m8), (6, m8), (8, (ct 7))], A), (139, 4, [(2, m8)], A), (149, 6, [(2, m8), (4, m8)],
  A), (151, 6, [(2, (ct 7)), (4, (ct 5))], A), (157, 6, [(2, m8), (4, m8)], A), (163, 4, [(2,
  m8)], A), (167, 2, [], A), (173, 6, [(2, m8), (4, m8)], A), (179, 4, [(2, m8)], A), (181, 6,
  [(2, m8), (4, m8)], A), (191, 6, [(2, (ct 7)), (4, (ct 5))], A), (193, 10, [(2, (ct 7)), (4,
  m8), (6, m8), (8, (ct 7))], A), (197, 8, [(2, m8), (4, m8), (6, (ct 7))], A), (199, 2, [], A),
  (211, 12, [(2, m8), (4, (ct 5)), (6, m8), (8, (ct 13)), (10, m8)], A), (223, 2, [], A), (227, 4,
  [(2, m8)], (S 10 8 [(4, m8), (6, m8)] (D [] 228) A)), (229, 6, [(2, m8), (4, m8)], (S 10 8 [(4,
  m8), (6, m8)] (D [] 230) A)), (233, 10, [(2, (ct 7)), (4, m8), (6, m8), (8, (ct 7))], (S 10 8
  [(4, m8), (6, m8)] (D [] 234) A))] 234 (D [239] 240))), (127, 2, [], (B [(131, 8, [(2, m8), (4,
  (ct 5)), (6, m8)], A), (137, 10, [(2, (ct 7)), (4, m8), (6, m8), (8, (ct 7))], A), (139, 4, [(2,
  m8)], A), (149, 6, [(2, m8), (4, m8)], A), (151, 6, [(2, (ct 7)), (4, (ct 5))], A), (157, 6,
  [(2, m8), (4, m8)], A), (163, 4, [(2, m8)], A), (167, 2, [], A), (173, 6, [(2, m8), (4, m8)],
  A), (179, 4, [(2, m8)], A), (181, 6, [(2, m8), (4, m8)], A), (191, 6, [(2, (ct 7)), (4, (ct
  5))], (S 10 8 [(4, m8), (6, m8)] (D [] 192) (S 14 6 [(4, (ct 5))] (S 16 8 [(4, m8), (6, m8)] (D
  [] 192) (S 23 8 [(4, (ct 5)), (6, (ct 7))] (S 24 8 [(4, m8), (6, m8)] (D [] 192) (S 7 8 [(4,
  m8), (6, m8)] (D [] 192) (S 6 8 [(4, m8), (6, m8)] (D [] 192) (S 4 4 [] (D [] 192) (S 1 4 [] (D
  [] 192) A))))) (S 24 8 [(4, m8), (6, m8)] (S 7 8 [(4, m8), (6, m8)] (D [] 192) (S 6 8 [(4, m8),
  (6, m8)] (D [] 192) (S 4 4 [] (D [] 192) (S 1 4 [] (S 12 6 [] (D [] 192) A) A)))) (S 7 8 [(4,
  m8), (6, m8)] (S 6 8 [(4, m8), (6, m8)] (S 4 4 [] (D [] 192) (S 1 4 [] (S 12 6 [] (D [] 192) A)
  A)) A) A)))) A)))] 192 (D [193] 194))), (131, 8, [(2, m8), (4, (ct 5)), (6, m8)], (B [(137, 10,
  [(2, (ct 7)), (4, m8), (6, m8), (8, (ct 7))], A), (139, 4, [(2, m8)], A), (149, 6, [(2, m8), (4,
  m8)], A), (151, 6, [(2, (ct 7)), (4, (ct 5))], A), (157, 6, [(2, m8), (4, m8)], A), (163, 4,
  [(2, m8)], A), (167, 2, [], A), (173, 6, [(2, m8), (4, m8)], A), (179, 4, [(2, m8)], (S 10 8
  [(4, m8), (6, m8)] (D [] 180) A)), (181, 6, [(2, m8), (4, m8)], (S 10 8 [(4, m8), (6, m8)] (D []
  182) A))] 182 (D [191] 192))), (137, 10, [(2, (ct 7)), (4, m8), (6, m8), (8, (ct 7))], (B [(139,
  4, [(2, m8)], A), (149, 6, [(2, m8), (4, m8)], A), (151, 6, [(2, (ct 7)), (4, (ct 5))], A),
  (157, 6, [(2, m8), (4, m8)], A), (163, 4, [(2, m8)], A), (167, 2, [], (S 10 8 [(4, m8), (6, m8)]
  (S 14 6 [(4, (ct 5))] (D [] 168) (S 16 8 [(4, m8), (6, m8)] (D [] 168) A)) A)), (173, 6, [(2,
  m8), (4, m8)], (S 10 8 [(4, m8), (6, m8)] (D [] 174) (S 14 6 [(4, (ct 5))] (D [] 174) (S 16 8
  [(4, m8), (6, m8)] (D [] 174) (S 23 8 [(4, (ct 5)), (6, (ct 7))] (S 24 8 [(4, m8), (6, m8)] (D
  [] 174) (S 7 8 [(4, m8), (6, m8)] (S 6 8 [(4, m8), (6, m8)] (D [] 174) (S 4 4 [] (S 12 6 [] (S 9
  8 [] (D [] 174) A) A) A)) A)) (S 24 8 [(4, m8), (6, m8)] (S 7 8 [(4, m8), (6, m8)] (S 6 8 [(4,
  m8), (6, m8)] (S 4 4 [] (D [] 174) A) A) A) A))))))] 174 (D [179] 180))), (139, 4, [(2, m8)], (B
  [(149, 6, [(2, m8), (4, m8)], A), (151, 6, [(2, (ct 7)), (4, (ct 5))], A), (157, 6, [(2, m8),
  (4, m8)], A), (163, 4, [(2, m8)], (S 10 8 [(4, m8), (6, m8)] (S 14 6 [(4, (ct 5))] (S 16 8 [(4,
  m8), (6, m8)] (S 23 8 [(4, (ct 5)), (6, (ct 7))] (S 24 8 [(4, m8), (6, m8)] (D [] 164) (S 7 8
  [(4, m8), (6, m8)] (S 6 8 [(4, m8), (6, m8)] (D [] 164) (S 4 4 [] (D [] 164) A)) (S 6 8 [(4,
  m8), (6, m8)] (S 4 4 [] (D [] 164) A) A))) (S 24 8 [(4, m8), (6, m8)] (S 7 8 [(4, m8), (6, m8)]
  (S 6 8 [(4, m8), (6, m8)] (D [] 164) (S 4 4 [] (D [] 164) A)) (S 6 8 [(4, m8), (6, m8)] (S 4 4
  [] (S 12 6 [] (D [] 164) A) A) A)) A)) A) A) A)), (167, 2, [], (S 10 8 [(4, m8), (6, m8)] (D []
  168) A))] 168 (D [173] 174))), (149, 6, [(2, m8), (4, m8)], (B [(151, 6, [(2, (ct 7)), (4, (ct
  5))], A), (157, 6, [(2, m8), (4, m8)], (S 10 8 [(4, m8), (6, m8)] (D [] 158) (S 14 6 [(4, (ct
  5))] (D [] 158) (S 16 8 [(4, m8), (6, m8)] (D [] 158) (S 23 8 [(4, (ct 5)), (6, (ct 7))] (S 24 8
  [(4, m8), (6, m8)] (S 7 8 [(4, m8), (6, m8)] (D [] 158) (S 6 8 [(4, m8), (6, m8)] (D [] 158) (S
  4 4 [] (D [] 158) A))) (S 7 8 [(4, m8), (6, m8)] (S 6 8 [(4, m8), (6, m8)] (S 4 4 [] (D [] 158)
  A) A) A)) (S 24 8 [(4, m8), (6, m8)] (S 7 8 [(4, m8), (6, m8)] (S 6 8 [(4, m8), (6, m8)] (S 4 4
  [] (D [] 158) A) A) A) A))))))] 158 (D [163] 164)))] 150 (D [151, 157] 158))), (113, 10, [(2,
  (ct 13)), (4, m8), (6, m8), (8, (ct 13))], (B [(127, 2, [], (B [(131, 8, [(2, m8), (4, (ct 5)),
  (6, m8)], A), (137, 10, [(2, (ct 7)), (4, m8), (6, m8), (8, (ct 7))], A), (139, 4, [(2, m8)],
  A), (149, 6, [(2, m8), (4, m8)], A), (151, 6, [(2, (ct 7)), (4, (ct 5))], A), (157, 6, [(2, m8),
  (4, m8)], A), (163, 4, [(2, m8)], A), (167, 2, [], A), (173, 6, [(2, m8), (4, m8)], (S 10 8 [(4,
  m8), (6, m8)] (S 14 6 [(4, (ct 5))] (S 16 8 [(4, m8), (6, m8)] (S 23 8 [(4, (ct 5)), (6, (ct
  7))] (S 24 8 [(4, m8), (6, m8)] (D [] 174) (S 7 8 [(4, m8), (6, m8)] (S 6 8 [(4, m8), (6, m8)]
  (D [] 174) (S 4 4 [] (D [] 174) A)) (S 6 8 [(4, m8), (6, m8)] (S 4 4 [] (S 1 4 [] (D [] 174) A)
  A) A))) (S 24 8 [(4, m8), (6, m8)] (S 7 8 [(4, m8), (6, m8)] (S 6 8 [(4, m8), (6, m8)] (S 4 4 []
  (D [] 174) (S 1 4 [] (D [] 174) (S 12 6 [] (D [] 174) (S 9 8 [] (D [] 174) (S 17 8 [(6, m8)] (D
  [] 174) A))))) (S 4 4 [] (S 1 4 [] (D [] 174) A) A)) (S 6 8 [(4, m8), (6, m8)] (S 4 4 [] (S 1 4
  [] (S 12 6 [] (D [] 174) (S 9 8 [] (S 17 8 [(6, m8)] (D [] 174) A) A)) A) A) A)) A)) A) A) A)),
  (179, 4, [(2, m8)], (S 10 8 [(4, m8), (6, m8)] (D [] 180) A))] 180 (D [181] 182))), (131, 8,
  [(2, m8), (4, (ct 5)), (6, m8)], (B [(137, 10, [(2, (ct 7)), (4, m8), (6, m8), (8, (ct 7))], A),
  (139, 4, [(2, m8)], A), (149, 6, [(2, m8), (4, m8)], A), (151, 6, [(2, (ct 7)), (4, (ct 5))],
  A), (157, 6, [(2, m8), (4, m8)], A), (163, 4, [(2, m8)], A), (167, 2, [], (S 10 8 [(4, m8), (6,
  m8)] (S 14 6 [(4, (ct 5))] (D [] 168) (S 16 8 [(4, m8), (6, m8)] (S 23 8 [(4, (ct 5)), (6, (ct
  7))] (S 24 8 [(4, m8), (6, m8)] (D [] 168) (S 7 8 [(4, m8), (6, m8)] (S 6 8 [(4, m8), (6, m8)]
  (D [] 168) (S 4 4 [] (S 0 4 [] (D [] 168) (S 12 6 [] (D [] 168) A)) A)) A)) (S 24 8 [(4, m8),
  (6, m8)] (S 7 8 [(4, m8), (6, m8)] (S 6 8 [(4, m8), (6, m8)] (S 4 4 [] (D [] 168) (S 0 4 [] (D
  [] 168) (S 12 6 [] (S 9 8 [] (S 17 8 [(6, m8)] (D [] 168) (S 22 8 [(6, m8)] (D [] 168) (S 25 6
  [] (S 26 8 [(6, m8)] (D [] 168) (S 4 6 [] (S 3 8 [(6, m8)] (D [] 168) A) A)) A))) A) A))) (S 4 4
  [] (S 0 4 [] (S 12 6 [] (D [] 168) A) A) A)) A) A)) A)) A)), (173, 6, [(2, m8), (4, m8)], (S 10
  8 [(4, m8), (6, m8)] (D [] 174) (S 14 6 [(4, (ct 5))] (D [] 174) (S 16 8 [(4, m8), (6, m8)] (D
  [] 174) A))))] 174 (D [179] 180))), (137, 10, [(2, (ct 7)), (4, m8), (6, m8), (8, (ct 7))], (B
  [(139, 4, [(2, m8)], A), (149, 6, [(2, m8), (4, m8)], A), (151, 6, [(2, (ct 7)), (4, (ct 5))],
  A), (157, 6, [(2, m8), (4, m8)], A), (163, 4, [(2, m8)], (S 10 8 [(4, m8), (6, m8)] (D [] 164)
  (S 14 6 [(4, (ct 5))] (S 16 8 [(4, m8), (6, m8)] (D [] 164) (S 23 8 [(4, (ct 5)), (6, (ct 7))]
  (D [] 164) (S 24 8 [(4, m8), (6, m8)] (D [] 164) (S 7 8 [(4, m8), (6, m8)] (D [] 164) (S 6 8
  [(4, m8), (6, m8)] (D [] 164) (S 4 4 [] (D [] 164) A)))))) A)))] 164 (D [167] 168))), (139, 4,
  [(2, m8)], (B [(149, 6, [(2, m8), (4, m8)], A), (151, 6, [(2, (ct 7)), (4, (ct 5))], A), (157,
  6, [(2, m8), (4, m8)], (S 10 8 [(4, m8), (6, m8)] (D [] 158) A))] 158 (D [163] 164)))] 140 (D
  [149, 151] 152))), (127, 2, [], (B [(131, 8, [(2, m8), (4, (ct 5)), (6, m8)], (B [(137, 10, [(2,
  (ct 7)), (4, m8), (6, m8), (8, (ct 7))], A), (139, 4, [(2, m8)], A)] 140 (D [149] 150))), (137,
  10, [(2, (ct 7)), (4, m8), (6, m8), (8, (ct 7))], (B [(139, 4, [(2, m8)], (S 10 8 [(4, m8), (6,
  m8)] (D [] 140) A))] 140 (D [149] 150)))] 138 (D [139, 149] 150)))] 128 (D [131, 137, 139]
  140))), (109, 6, [(2, m8), (4, m8)], (B [(113, 10, [(2, (ct 13)), (4, m8), (6, m8), (8, (ct
  13))], (B [(127, 2, [], (B [(131, 8, [(2, m8), (4, (ct 5)), (6, m8)], A), (137, 10, [(2, (ct
  7)), (4, m8), (6, m8), (8, (ct 7))], A), (139, 4, [(2, m8)], A), (149, 6, [(2, m8), (4, m8)],
  A), (151, 6, [(2, (ct 7)), (4, (ct 5))], A), (157, 6, [(2, m8), (4, m8)], A), (163, 4, [(2,
  m8)], A), (167, 2, [], A), (173, 6, [(2, m8), (4, m8)], (S 10 8 [(4, m8), (6, m8)] (D [] 174)
  A))] 174 (D [179] 180))), (131, 8, [(2, m8), (4, (ct 5)), (6, m8)], (B [(137, 10, [(2, (ct 7)),
  (4, m8), (6, m8), (8, (ct 7))], A), (139, 4, [(2, m8)], A), (149, 6, [(2, m8), (4, m8)], A),
  (151, 6, [(2, (ct 7)), (4, (ct 5))], A), (157, 6, [(2, m8), (4, m8)], A), (163, 4, [(2, m8)], (S
  10 8 [(4, m8), (6, m8)] (D [] 164) A)), (167, 2, [], (S 10 8 [(4, m8), (6, m8)] (D [] 168) (S 14
  6 [(4, (ct 5))] (S 16 8 [(4, m8), (6, m8)] (S 23 8 [(4, (ct 5)), (6, (ct 7))] (D [] 168) (S 24 8
  [(4, m8), (6, m8)] (D [] 168) (S 7 8 [(4, m8), (6, m8)] (S 6 8 [(4, m8), (6, m8)] (D [] 168) (S
  4 4 [] (D [] 168) A)) (S 6 8 [(4, m8), (6, m8)] (S 4 4 [] (S 0 4 [] (D [] 168) (S 12 6 [] (D []
  168) A)) A) A)))) A) A)))] 168 (D [173] 174))), (137, 10, [(2, (ct 7)), (4, m8), (6, m8), (8,
  (ct 7))], (B [(139, 4, [(2, m8)], A), (149, 6, [(2, m8), (4, m8)], A), (151, 6, [(2, (ct 7)),
  (4, (ct 5))], A), (157, 6, [(2, m8), (4, m8)], (S 10 8 [(4, m8), (6, m8)] (D [] 158) A))] 158 (D
  [163] 164))), (139, 4, [(2, m8)], (B [(149, 6, [(2, m8), (4, m8)], A), (151, 6, [(2, (ct 7)),
  (4, (ct 5))], (S 10 8 [(4, m8), (6, m8)] (S 14 6 [(4, (ct 5))] (S 16 8 [(4, m8), (6, m8)] (D []
  152) A) A) A))] 152 (D [157] 158)))] 140 (D [149, 151] 152))), (127, 2, [], (B [(131, 8, [(2,
  m8), (4, (ct 5)), (6, m8)], (B [(137, 10, [(2, (ct 7)), (4, m8), (6, m8), (8, (ct 7))], A),
  (139, 4, [(2, m8)], A)] 140 (D [149] 150)))] 132 (D [137, 139] 140)))] 128 (D [131, 137, 139]
  140))), (113, 10, [(2, (ct 13)), (4, m8), (6, m8), (8, (ct 13))], (B [(127, 2, [], (B [(131, 8,
  [(2, m8), (4, (ct 5)), (6, m8)], (B [(137, 10, [(2, (ct 7)), (4, m8), (6, m8), (8, (ct 7))], (S
  10 8 [(4, m8), (6, m8)] (D [] 138) A))] 138 (D [139] 140)))] 132 (D [137, 139] 140)))] 128 (D
  [131, 137, 139] 140)))] 114 (D [127, 131, 137, 139] 140))), (107, 4, [(2, m8)], (B [(109, 6,
  [(2, m8), (4, m8)], (B [(113, 10, [(2, (ct 13)), (4, m8), (6, m8), (8, (ct 13))], (B [(127, 2,
  [], (B [(131, 8, [(2, m8), (4, (ct 5)), (6, m8)], A), (137, 10, [(2, (ct 7)), (4, m8), (6, m8),
  (8, (ct 7))], A), (139, 4, [(2, m8)], A), (149, 6, [(2, m8), (4, m8)], A), (151, 6, [(2, (ct
  7)), (4, (ct 5))], A), (157, 6, [(2, m8), (4, m8)], A), (163, 4, [(2, m8)], (S 10 8 [(4, m8),
  (6, m8)] (D [] 164) A))] 164 (D [167] 168))), (131, 8, [(2, m8), (4, (ct 5)), (6, m8)], (B
  [(137, 10, [(2, (ct 7)), (4, m8), (6, m8), (8, (ct 7))], A), (139, 4, [(2, m8)], A), (149, 6,
  [(2, m8), (4, m8)], A), (151, 6, [(2, (ct 7)), (4, (ct 5))], A), (157, 6, [(2, m8), (4, m8)], (S
  10 8 [(4, m8), (6, m8)] (D [] 158) A))] 158 (D [163] 164))), (137, 10, [(2, (ct 7)), (4, m8),
  (6, m8), (8, (ct 7))], (B [(139, 4, [(2, m8)], A), (149, 6, [(2, m8), (4, m8)], (S 10 8 [(4,
  m8), (6, m8)] (D [] 150) A))] 150 (D [151] 152)))] 138 (D [139, 149] 150))), (127, 2, [], (B
  [(131, 8, [(2, m8), (4, (ct 5)), (6, m8)], (B [(137, 10, [(2, (ct 7)), (4, m8), (6, m8), (8, (ct
  7))], (S 10 8 [(4, m8), (6, m8)] (D [] 138) (S 14 6 [(4, (ct 5))] (D [] 138) (S 16 8 [(4, m8),
  (6, m8)] (S 23 8 [(4, (ct 5)), (6, (ct 7))] (S 24 8 [(4, m8), (6, m8)] (S 7 8 [(4, m8), (6, m8)]
  (D [] 138) (S 6 8 [(4, m8), (6, m8)] (D [] 138) (S 2 4 [] (D [] 138) A))) (S 7 8 [(4, m8), (6,
  m8)] (S 6 8 [(4, m8), (6, m8)] (S 2 4 [] (D [] 138) A) A) A)) (S 24 8 [(4, m8), (6, m8)] (S 7 8
  [(4, m8), (6, m8)] (S 6 8 [(4, m8), (6, m8)] (S 2 4 [] (D [] 138) A) A) A) A)) A))))] 138 (D
  [139] 140)))] 132 (D [137, 139] 140)))] 128 (D [131, 137, 139] 140)))] 110 (D [113, 127, 131,
  137] 138)))] 108 (D [109, 113, 127, 131, 137] 138))), (103, 2, [], (B [(107, 4, [(2, m8)], (B
  [(109, 6, [(2, m8), (4, m8)], (B [(113, 10, [(2, (ct 13)), (4, m8), (6, m8), (8, (ct 13))], (B
  [(127, 2, [], (B [(131, 8, [(2, m8), (4, (ct 5)), (6, m8)], A), (137, 10, [(2, (ct 7)), (4, m8),
  (6, m8), (8, (ct 7))], A), (139, 4, [(2, m8)], A), (149, 6, [(2, m8), (4, m8)], A), (151, 6,
  [(2, (ct 7)), (4, (ct 5))], A), (157, 6, [(2, m8), (4, m8)], (S 10 8 [(4, m8), (6, m8)] (D []
  158) A))] 158 (D [163] 164))), (131, 8, [(2, m8), (4, (ct 5)), (6, m8)], (B [(137, 10, [(2, (ct
  7)), (4, m8), (6, m8), (8, (ct 7))], A), (139, 4, [(2, m8)], A), (149, 6, [(2, m8), (4, m8)], (S
  10 8 [(4, m8), (6, m8)] (S 14 6 [(4, (ct 5))] (D [] 150) (S 16 8 [(4, m8), (6, m8)] (D [] 150)
  A)) A)), (151, 6, [(2, (ct 7)), (4, (ct 5))], (S 10 8 [(4, m8), (6, m8)] (D [] 152) A))] 152 (D
  [157] 158))), (137, 10, [(2, (ct 7)), (4, m8), (6, m8), (8, (ct 7))], (B [(139, 4, [(2, m8)],
  A)] 140 (D [149] 150)))] 138 (D [139, 149] 150)))] 114 (D [127, 131, 137] 138)))] 110 (D [113,
  127, 131, 137] 138)))] 108 (D [109, 113, 127, 131, 137] 138)))] 104 (D [107, 109, 113, 127, 131,
  137] 138))), (101, 6, [(2, m8), (4, m8)], (B [(103, 2, [], (B [(107, 4, [(2, m8)], (B [(109, 6,
  [(2, m8), (4, m8)], (B [(113, 10, [(2, (ct 13)), (4, m8), (6, m8), (8, (ct 13))], (B [(127, 2,
  [], (B [(131, 8, [(2, m8), (4, (ct 5)), (6, m8)], A), (137, 10, [(2, (ct 7)), (4, m8), (6, m8),
  (8, (ct 7))], A), (139, 4, [(2, m8)], A), (149, 6, [(2, m8), (4, m8)], (S 10 8 [(4, m8), (6,
  m8)] (D [] 150) (S 14 6 [(4, (ct 5))] (S 16 8 [(4, m8), (6, m8)] (D [] 150) A) A)))] 150 (D
  [151] 152))), (131, 8, [(2, m8), (4, (ct 5)), (6, m8)], (B [(137, 10, [(2, (ct 7)), (4, m8), (6,
  m8), (8, (ct 7))], A), (139, 4, [(2, m8)], A)] 140 (D [149] 150)))] 132 (D [137, 139] 140)))]
  114 (D [127, 131, 137] 138)))] 110 (D [113, 127, 131, 137] 138)))] 108 (D [109, 113, 127, 131,
  137] 138)))] 104 (D [107, 109, 113, 127, 131, 137] 138)))] 102 (D [103, 107, 109, 113, 127, 131,
  137] 138))), (97, 2, [], (B [(101, 6, [(2, m8), (4, m8)], (B [(103, 2, [], (B [(107, 4, [(2,
  m8)], (B [(109, 6, [(2, m8), (4, m8)], (B [(113, 10, [(2, (ct 13)), (4, m8), (6, m8), (8, (ct
  13))], (B [(127, 2, [], (B [(131, 8, [(2, m8), (4, (ct 5)), (6, m8)], (S 10 8 [(4, m8), (6, m8)]
  (D [] 132) (S 14 6 [(4, (ct 5))] (S 16 8 [(4, m8), (6, m8)] (D [] 132) (S 23 8 [(4, (ct 5)), (6,
  (ct 7))] (S 24 8 [(4, m8), (6, m8)] (S 7 8 [(4, m8), (6, m8)] (D [] 132) (S 5 4 [] (D [] 132) (S
  1 4 [] (S 12 6 [] (S 9 8 [] (D [] 132) (S 17 8 [(6, m8)] (S 22 8 [(6, m8)] (S 25 6 [] (D [] 132)
  (S 26 8 [(6, m8)] (D [] 132) (S 9 14 [(10, m8), (12, m8)] (S 5 6 [] (S 4 8 [(6, m8)] (D [] 132)
  A) A) A))) A) A)) A) A))) A) A)) A)))] 132 (D [137] 138)))] 128 (D [131, 137] 138)))] 114 (D
  [127, 131, 137] 138)))] 110 (D [113, 127, 131, 137] 138)))] 108 (D [109, 113, 127, 131, 137]
  138)))] 104 (D [107, 109, 113, 127, 131, 137] 138)))] 102 (D [103, 107, 109, 113, 127, 131, 137]
  138)))] 98 (D [101, 103, 107, 109, 113, 127, 131, 137] 138))

private theorem coprime105Cert_ok :
    verifyCert 30 coprime105Cert esP19 83 8 = true := rfl

/-- Unconditional 28-factor lower bound for all quasiperfect numbers coprime to `105`.
    Proved purely by Lean 4 kernel reduction (`rfl`) via the forced 19-prime prefix
    `[11..83]` and the pure-kernel `HagisCohenVerifier` refutation tree. -/
@[ualbf_core_theorem]
theorem qpn_coprime_105_omega_ge_28 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_cop : N.gcd 105 = 1) : 28 ≤ N.primeFactors.card := by
  by_contra h_lt
  have h_le27 : N.primeFactors.card ≤ 27 := by omega
  have h_sub : ∀ q ∈ P19_cop105, q ∈ N.primeFactors :=
    qpn_coprime_105_omega_le_27_P19_subset h_qpn h_cop h_le27
  have h_map_p : esP19.map (·.p) = P19_cop105 := by
    simp [esP19, Function.comp_def]
  have hs : ValidState N esP19 83 8 := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · rw [h_map_p]; decide
    · intro x hx
      simp only [esP19, List.mem_map] at hx
      obtain ⟨p, hp_mem, rfl⟩ := hx
      have hp_fac : p ∈ N.primeFactors := h_sub p hp_mem
      exact ⟨hp_fac, minFloorCop105_le_factorization h_qpn hp_fac, fun h => by cases h⟩
    · intro x hx
      simp only [esP19, List.mem_map] at hx
      obtain ⟨p, hp_mem, rfl⟩ := hx
      have h_le : ∀ q ∈ P19_cop105, q ≤ 83 := by decide
      exact h_le p hp_mem
    · intro p hp
      by_cases h83 : p ≤ 83
      · left
        rw [h_map_p]
        have h_dec : ∀ r ∈ Finset.Icc 11 83, r.Prime → r ∈ P19_cop105 := by decide
        exact h_dec p (Finset.mem_Icc.mpr ⟨qpn_coprime_105_primes_ge_11 h_qpn h_cop p hp, h83⟩)
          (Nat.prime_of_mem_primeFactors hp)
      · right
        omega
    · rw [h_map_p]
      have h_sub_fin : P19_cop105.toFinset ⊆ N.primeFactors := by
        intro q hq
        exact h_sub q (List.mem_toFinset.mp hq)
      rw [Finset.card_sdiff_of_subset h_sub_fin]
      have hcard19 : P19_cop105.toFinset.card = 19 := by decide
      omega
  exact verifyCert_sound h_qpn 30 coprime105Cert esP19 83 8 coprime105Cert_ok hs

/-- Pure odd-square magnitude floor for `gcd(N, 105) = 1` (`ω(N) ≥ 28`,
    exact 97-digit product `11^2 * 13^2 * ... * 131^2 ≈ 6.271 × 10^96`). -/
@[ualbf_core_theorem]
theorem qpn_lower_bound_coprime_105_sq_28 {N : ℕ} (h_qpn : IsQuasiperfect N)
    (h_cop : N.gcd 105 = 1) :
    6271362963264193381894512999076339578650923569910150930022176003764469387894547169004130911367209 ≤
      N :=
  le_trans
    (by decide :
      6271362963264193381894512999076339578650923569910150930022176003764469387894547169004130911367209 ≤
        (P28_cop105.map (· ^ 2)).prod)
    (qpn_prod_sq_ge_of_prime_chain h_qpn P28_cop105 (by decide)
      (by
        have h28 := qpn_coprime_105_omega_ge_28 h_qpn h_cop
        have hlen : P28_cop105.length = 28 := by decide
        omega)
      (qpn_coprime_105_primes_ge_11 h_qpn h_cop))

end UALBF.QPN.HagisCohen
