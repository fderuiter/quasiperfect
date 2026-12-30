import Quasiperfect.SieveSoundness.PrimeCursor

/-!
# Valuation Cursor, Tile Partitioning, and Direct Rejection Soundness
-/

namespace UALBF.QPN.SieveSoundness

open UALBF UALBF.QPN.Obstruction UALBF.QPN.Bipartition

/-- Valuation rejection `(z % pe = 0 ∧ z % (pe * q) ≠ 0)` is equivalent to
    `pe ∣ z` together with non-zero quotient residue `(z / pe) % q ≠ 0`. -/
theorem valuation_reject_iff_quotient_mod_ne_zero {z pe q : ℕ}
    (hpe : 0 < pe) :
    (z % pe = 0 ∧ z % (pe * q) ≠ 0) ↔ (pe ∣ z ∧ (z / pe) % q ≠ 0) := by
  constructor
  · rintro ⟨hmod_pe, hmod_peq⟩
    have hdvd : pe ∣ z := Nat.dvd_of_mod_eq_zero hmod_pe
    refine ⟨hdvd, ?_⟩
    intro hq0
    apply hmod_peq
    have hq_dvd : q ∣ z / pe := Nat.dvd_of_mod_eq_zero hq0
    rcases hq_dvd with ⟨k, hk⟩
    have hz : z = pe * q * k := by
      have h1 : pe * (z / pe) = z := Nat.mul_div_cancel' hdvd
      calc z = pe * (z / pe) := h1.symm
        _ = pe * (q * k) := by rw [hk]
        _ = pe * q * k := by ring
    rw [hz, Nat.mul_mod_right]
  · rintro ⟨hdvd, hq_ne⟩
    refine ⟨Nat.mod_eq_zero_of_dvd hdvd, ?_⟩
    intro hmod_peq
    apply hq_ne
    have hpeq_dvd : pe * q ∣ z := Nat.dvd_of_mod_eq_zero hmod_peq
    rcases hpeq_dvd with ⟨k, hk⟩
    have hdiv : z / pe = q * k := by
      rw [hk, Nat.mul_assoc, Nat.mul_div_cancel_left _ hpe]
    rw [hdiv, Nat.mul_mod_right]

/-- Reducing `step_z` modulo `pe * q` before dividing by `g = gcd(step_z, pe)` preserves
    the quotient-residue increment `delta_a` modulo `q`. -/
theorem valuation_delta_a_mod_eq {s pe q : ℕ} (hpe : 0 < pe) :
    ((s % (pe * q)) / Nat.gcd s pe) % q = (s / Nat.gcd s pe) % q := by
  set g := Nat.gcd s pe
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right s hpe
  have hg_dvd_pe : g ∣ pe := Nat.gcd_dvd_right s pe
  have hg_dvd_peq : g ∣ pe * q := dvd_mul_of_dvd_left hg_dvd_pe q
  have hs_decomp : s = (pe * q) * (s / (pe * q)) + s % (pe * q) :=
    (Nat.div_add_mod s (pe * q)).symm
  have hpe_eq : pe = g * (pe / g) := (Nat.mul_div_cancel' hg_dvd_pe).symm
  have hdiv_eq : s / g = (pe / g) * q * (s / (pe * q)) + (s % (pe * q)) / g := by
    have hmul : (pe * q) * (s / (pe * q)) = g * ((pe / g) * q * (s / (pe * q))) := by
      calc (pe * q) * (s / (pe * q)) = (g * (pe / g) * q) * (s / (pe * q)) := by rw [← hpe_eq]
        _ = g * ((pe / g) * q * (s / (pe * q))) := by ring
    conv_lhs => rw [hs_decomp, hmul]
    rw [Nat.mul_add_div hg_pos]
  rw [hdiv_eq]
  have hq_mul : (pe / g) * q * (s / (pe * q)) = q * ((pe / g) * (s / (pe * q))) := by ring
  rw [hq_mul, Nat.mul_add_mod]

/-- Advancing a valuation cursor by one stride `stride = pe / gcd(s, pe)` adds
    `delta_a = (s / gcd(s, pe)) % q` modulo `q` to the quotient residue `(z / pe) % q`. -/
theorem valuation_quotient_step {z s pe q : ℕ} (hpe : 0 < pe) (hz : pe ∣ z) :
    ((z + (pe / Nat.gcd s pe) * s) / pe) % q =
      ((z / pe) % q + (s / Nat.gcd s pe) % q) % q := by
  set g := Nat.gcd s pe
  have hg_dvd_s : g ∣ s := Nat.gcd_dvd_left s pe
  have hg_dvd_pe : g ∣ pe := Nat.gcd_dvd_right s pe
  have hstep_mul : (pe / g) * s = pe * (s / g) := by
    have hs_eq : s = g * (s / g) := (Nat.mul_div_cancel' hg_dvd_s).symm
    have hpe_eq : pe = (pe / g) * g := (Nat.div_mul_cancel hg_dvd_pe).symm
    calc (pe / g) * s = (pe / g) * (g * (s / g)) := by conv_lhs => arg 2; rw [hs_eq]
      _ = ((pe / g) * g) * (s / g) := by ring
      _ = pe * (s / g) := by rw [← hpe_eq]
  have hz_eq : z = pe * (z / pe) := (Nat.mul_div_cancel' hz).symm
  have hdiv : (z + (pe / g) * s) / pe = z / pe + s / g := by
    rw [hstep_mul]
    conv_lhs => rw [hz_eq]
    rw [← Nat.mul_add, Nat.mul_div_cancel_left _ hpe]
  rw [hdiv, Nat.add_mod]

/-- Iterated quotient-residue advancement: after `j` strides from a hit `z`, the quotient residue
    equals `((z / pe) % q + j * ((s / gcd(s, pe)) % q)) % q`. -/
theorem valuation_quotient_iter {z s pe q : ℕ} (hpe : 0 < pe) (hz : pe ∣ z) (j : ℕ) :
    ((z + j * (pe / Nat.gcd s pe) * s) / pe) % q =
      ((z / pe) % q + j * ((s / Nat.gcd s pe) % q)) % q := by
  set stride := pe / Nat.gcd s pe
  set delta_a := (s / Nat.gcd s pe) % q
  induction j with
  | zero => simp
  | succ j ih =>
    have h_dvd_j : pe ∣ (z + j * stride * s) := by
      have h_next : IsNextHitOffset z s pe 0 0 := ⟨by simpa using hz, fun _ hu => by omega⟩
      have h_iter := (prime_stride_iter_hits hpe h_next j).1
      simpa [stride, Nat.mul_assoc] using h_iter
    have h_step := valuation_quotient_step (s := s) (q := q) hpe h_dvd_j
    have h_eq : z + (j + 1) * stride * s = (z + j * stride * s) + stride * s := by ring
    rw [h_eq, h_step, ih]
    have h_mod :
        (((z / pe) % q + j * delta_a) % q + delta_a) % q =
          ((z / pe) % q + (j + 1) * delta_a) % q := by
      rw [Nat.mod_add_mod]
      congr 1
      ring
    exact h_mod

/-- Persistent valuation-stride cursor advancement on a tile miss (`off ≥ tile_len`):
    no offset in `[t, t + tile_len)` is rejected by `(pe, pe * q)`, and `(off - tile_len, a)`
    remains the exact cursor state for tile `t + tile_len`. -/
theorem valuation_cursor_miss_advance {z_0 s pe q t tile_len off a : ℕ}
    (hpe : 0 < pe)
    (h_next : IsNextHitOffset z_0 s pe t off)
    (ha : a = ((z_0 + (t + off) * s) / pe) % q)
    (h_miss : tile_len ≤ off) :
    (∀ u < tile_len, ¬ ((z_0 + (t + u) * s) % pe = 0 ∧ (z_0 + (t + u) * s) % (pe * q) ≠ 0)) ∧
      IsNextHitOffset z_0 s pe (t + tile_len) (off - tile_len) ∧
      a = ((z_0 + (t + tile_len + (off - tile_len)) * s) / pe) % q := by
  have hpm := prime_cursor_miss_advance h_next h_miss
  refine ⟨?_, hpm.2, ?_⟩
  · intro u hu hrej
    exact hpm.1 u hu ((valuation_reject_iff_quotient_mod_ne_zero hpe).mp hrej).1
  · have h_idx : t + tile_len + (off - tile_len) = t + off := by omega
    rw [h_idx]
    exact ha

/-- Persistent valuation-stride cursor advancement on a tile hit (`off < tile_len`):
    stepping `m_steps` times by `stride = pe / gcd(s, pe)` and advancing `a` by
    `delta_a = (s / gcd(s, pe)) % q` modulo `q` rejects the exact set of illegal offsets in
    `[t, t + tile_len)` and leaves `(off + m_steps * stride - tile_len, (a + m_steps * delta_a) % q)`
    as the exact cursor state for tile `t + tile_len`. -/
theorem valuation_cursor_hit_advance {z_0 s pe q t tile_len off a m_steps : ℕ}
    (hpe : 0 < pe)
    (h_next : IsNextHitOffset z_0 s pe t off)
    (ha : a = ((z_0 + (t + off) * s) / pe) % q)
    (h_reach : tile_len ≤ off + m_steps * (pe / Nat.gcd s pe))
    (h_min : ∀ j < m_steps, off + j * (pe / Nat.gcd s pe) < tile_len) :
    (∀ u < tile_len,
        ((z_0 + (t + u) * s) % pe = 0 ∧ (z_0 + (t + u) * s) % (pe * q) ≠ 0) ↔
          ∃ j < m_steps,
            u = off + j * (pe / Nat.gcd s pe) ∧
              (a + j * ((s / Nat.gcd s pe) % q)) % q ≠ 0) ∧
      IsNextHitOffset z_0 s pe (t + tile_len)
        (off + m_steps * (pe / Nat.gcd s pe) - tile_len) ∧
      (a + m_steps * ((s / Nat.gcd s pe) % q)) % q =
        ((z_0 + (t + tile_len + (off + m_steps * (pe / Nat.gcd s pe) - tile_len)) * s) / pe) % q := by
  set stride := pe / Nat.gcd s pe
  set delta_a := (s / Nat.gcd s pe) % q
  have hph := prime_cursor_hit_advance hpe h_next h_reach h_min
  refine ⟨?_, hph.2, ?_⟩
  · intro u hu_tile
    rw [valuation_reject_iff_quotient_mod_ne_zero hpe]
    constructor
    · rintro ⟨hdvd, hq_ne⟩
      rcases (hph.1 u hu_tile).mp hdvd with ⟨j, hj, rfl⟩
      refine ⟨j, hj, rfl, ?_⟩
      have h_eq :
          z_0 + (t + (off + j * stride)) * s =
            (z_0 + (t + off) * s) + j * stride * s := by
        ring
      have h_iter := valuation_quotient_iter (s := s) (q := q) hpe h_next.1 j
      rw [h_eq, h_iter, ← ha] at hq_ne
      exact hq_ne
    · rintro ⟨j, hj, rfl, ha_ne⟩
      refine ⟨(hph.1 _ hu_tile).mpr ⟨j, hj, rfl⟩, ?_⟩
      have h_eq :
          z_0 + (t + (off + j * stride)) * s =
            (z_0 + (t + off) * s) + j * stride * s := by
        ring
      have h_iter := valuation_quotient_iter (s := s) (q := q) hpe h_next.1 j
      rw [h_eq, h_iter, ← ha]
      exact ha_ne
  · have h_idx :
        t + tile_len + (off + m_steps * stride - tile_len) =
          t + (off + m_steps * stride) := by
      omega
    rw [h_idx]
    have h_eq :
        z_0 + (t + (off + m_steps * stride)) * s =
          (z_0 + (t + off) * s) + m_steps * stride * s := by
      ring
    rw [h_eq, valuation_quotient_iter (s := s) (q := q) hpe h_next.1 m_steps, ← ha]

/-- Disjoint tile-partition coverage: splitting `[0, n)` at `L ≤ n` partitions every index
    into either `[0, L)` or `{L + u | u < n - L}`, with the two halves disjoint. -/
theorem tile_partition_disjoint_cover {n L k : ℕ} (hL : L ≤ n) :
    (k < n ↔ k < L ∨ ∃ u < n - L, k = L + u) ∧
      ¬ (k < L ∧ ∃ u < n - L, k = L + u) := by
  constructor
  · constructor
    · intro hk
      by_cases hlt : k < L
      · exact Or.inl hlt
      · exact Or.inr ⟨k - L, by omega, by omega⟩
    · rintro (hlt | ⟨u, hu, rfl⟩)
      · omega
      · omega
  · rintro ⟨hlt, u, _hu, rfl⟩
    omega

/-- Range concatenation for contiguous tiles: `List.range (a + b)` equals
    `List.range a ++ (List.range b).map (a + ·)`. -/
lemma list_range_add_eq (a b : ℕ) :
    List.range (a + b) = List.range a ++ (List.range b).map (a + ·) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, List.range_succ, List.range_succ, List.map_append,
      List.map_singleton, ← List.append_assoc, ih]

/-- Build the list of tile index ranges starting at `base` for a list of tile lengths. -/
def tileRanges : ℕ → List ℕ → List (List ℕ)
  | _, [] => []
  | base, len :: rest => (List.range len).map (base + ·) :: tileRanges (base + len) rest

/-- Flattening contiguous tile ranges reproduces the exact full-chunk index list in order. -/
theorem tileRanges_flatten_eq (base : ℕ) (lens : List ℕ) :
    (tileRanges base lens).flatten = (List.range lens.sum).map (base + ·) := by
  induction lens generalizing base with
  | nil => simp [tileRanges]
  | cons len rest ih =>
    simp only [tileRanges, List.flatten_cons, List.sum_cons]
    rw [ih (base + len), list_range_add_eq len rest.sum, List.map_append]
    congr 1
    rw [List.map_map]
    apply List.map_congr_left
    intro x _
    dsimp only [Function.comp_apply]
    omega

/-- Per-tile survivor drain equivalence: filtering survivors within each disjoint tile and
    concatenating the per-tile drains produces the exact same ordered survivor list as
    filtering the entire chunk in a single pass. -/
theorem tile_drain_filter_eq (p : ℕ → Bool) (lens : List ℕ) :
    ((tileRanges 0 lens).map (List.filter p)).flatten = (List.range lens.sum).filter p := by
  rw [← List.filter_flatten, tileRanges_flatten_eq 0 lens]
  simp

/-- Per-tile pruned-count equivalence: summing per-tile pruned counts across disjoint tiles
    equals the chunk-wide pruned count. -/
theorem tile_drain_count_eq (p : ℕ → Bool) (lens : List ℕ) :
    ((tileRanges 0 lens).map (List.countP p)).sum = (List.range lens.sum).countP p := by
  have h_sum_countP :
      ∀ ls : List (List ℕ), (ls.map (List.countP p)).sum = ls.flatten.countP p := by
    intro ls
    induction ls with
    | nil => simp
    | cons l ls' ih_ls =>
      simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.countP_append, ih_ls]
  rw [h_sum_countP, tileRanges_flatten_eq 0 lens]
  simp

/-- Narrow-width direct valuation rejection equivalence: for any unsigned bit-width bound `B`
    (such as `2^64` or `2^128`), when `z < B`, `pe < B`, and `pe1 < B`, reducing the operands
    modulo `B` yields the exact same direct rejection predicate as unbounded arithmetic. -/
theorem narrow_width_direct_reject_equiv {B z pe pe1 : ℕ}
    (hz : z < B) (hpe : pe < B) (hpe1 : pe1 < B) :
    (((z % B) % (pe1 % B)) % (pe % B) = 0 ∧ (z % B) % (pe1 % B) ≠ 0) ↔
      ((z % pe1) % pe = 0 ∧ z % pe1 ≠ 0) := by
  rw [Nat.mod_eq_of_lt hz, Nat.mod_eq_of_lt hpe, Nat.mod_eq_of_lt hpe1]

/-- Exact `UInt64` fast-path soundness for `is_rejected_direct`: when `z`, `pe`, and `pe1`
    fit in `UInt64`, native `UInt64` modular checks are equivalent to unbounded `ℕ` checks. -/
theorem uint64_direct_reject_equiv (z pe pe1 : UInt64) :
    ((z % pe1) % pe == 0 && (z % pe1) != 0) = true ↔
      ((z.toNat % pe1.toNat) % pe.toNat = 0 ∧ z.toNat % pe1.toNat ≠ 0) := by
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · have h1' := congrArg UInt64.toNat h1
      simpa [UInt64.toNat_mod] using h1'
    · intro h0
      apply h2
      apply UInt64.ext
      simpa [UInt64.toNat_mod] using h0
  · rintro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · apply UInt64.ext
      simpa [UInt64.toNat_mod] using h1
    · intro h0
      apply h2
      have h0' := congrArg UInt64.toNat h0
      simpa [UInt64.toNat_mod] using h0'

end UALBF.QPN.SieveSoundness
