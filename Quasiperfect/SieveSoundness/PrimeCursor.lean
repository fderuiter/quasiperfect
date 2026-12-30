import Quasiperfect.SieveSoundness.Raycast

/-!
# Prime-Stride Cursor Soundness for Tiled Raycast Sieves
-/

namespace UALBF.QPN.SieveSoundness

open UALBF UALBF.QPN.Obstruction UALBF.QPN.Bipartition

/-!
## Persistent Stride Cursor, Tile-Drain, and Narrow-Width Soundness

Kernel-verified soundness lemmas for Phase 4 persistent per-chunk stride cursors,
per-tile survivor draining, and narrow-width direct valuation rejection.
-/

/-- Branchless modular addition used to advance valuation quotient residues `a` by `delta_a`
    modulo `q` without division. -/
def addMod (q a delta_a : ℕ) : ℕ :=
  if a ≥ q - delta_a then a - (q - delta_a) else a + delta_a

/-- Equivalence of `addMod` with `(a + delta_a) % q` whenever `a < q` and `delta_a < q`. -/
theorem addMod_eq_mod {q a delta_a : ℕ} (ha : a < q) (hd : delta_a < q) :
    addMod q a delta_a = (a + delta_a) % q := by
  unfold addMod
  split_ifs with h
  · have hsum : a + delta_a = q + (a - (q - delta_a)) := by omega
    have hlt : a - (q - delta_a) < q := by omega
    rw [hsum, Nat.add_mod_left, Nat.mod_eq_of_lt hlt]
  · have hlt : a + delta_a < q := by omega
    exact (Nat.mod_eq_of_lt hlt).symm

/-- Predicate stating that `off` is the smallest non-negative offset from tile start `t`
    at which `m ∣ (z_0 + (t + off) * s)`. -/
def IsNextHitOffset (z_0 s m t off : ℕ) : Prop :=
  m ∣ (z_0 + (t + off) * s) ∧ ∀ u < off, ¬ (m ∣ (z_0 + (t + u) * s))

/-- Exact step period for divisibility along `z + k * s`: when `m > 0`, `g = gcd s m`,
    and `stride = m / g`, any hit `m ∣ z` repeats at `z + stride * s` and never occurs
    at any strictly intermediate offset `0 < u < stride`. -/
theorem prime_stride_dvd_step {z s m : ℕ} (hm : 0 < m) (hz : m ∣ z) :
    m ∣ (z + (m / Nat.gcd s m) * s) ∧
      ∀ u, 0 < u → u < m / Nat.gcd s m → ¬ (m ∣ (z + u * s)) := by
  set g := Nat.gcd s m
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right s hm
  have hg_dvd_s : g ∣ s := Nat.gcd_dvd_left s m
  have hg_dvd_m : g ∣ m := Nat.gcd_dvd_right s m
  constructor
  · apply dvd_add hz
    rcases hg_dvd_s with ⟨s', hs'⟩
    have hm_eq : m = (m / g) * g := (Nat.div_mul_cancel hg_dvd_m).symm
    refine ⟨s', ?_⟩
    calc (m / g) * s = (m / g) * (g * s') := by rw [hs']
      _ = ((m / g) * g) * s' := by ring
      _ = m * s' := by rw [← hm_eq]
  · intro u hu_pos hu_lt h_dvd_sum
    have h_dvd_us : m ∣ u * s := (Nat.dvd_add_right hz).mp h_dvd_sum
    rcases hg_dvd_s with ⟨s', hs'⟩
    have hm_eq : m = g * (m / g) := (Nat.mul_div_cancel' hg_dvd_m).symm
    have h_cop : Nat.Coprime (m / g) s' := by
      have hcop_raw : Nat.Coprime (s / g) (m / g) := Nat.coprime_div_gcd_div_gcd hg_pos
      have hs'_eq : s / g = s' := by
        rw [hs', Nat.mul_div_cancel_left s' hg_pos]
      rw [hs'_eq] at hcop_raw
      exact hcop_raw.symm
    have h_stride_dvd_us' : (m / g) ∣ u * s' := by
      rcases h_dvd_us with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have hmul : g * (u * s') = g * ((m / g) * k) := by
        calc g * (u * s') = u * (g * s') := by ring
          _ = u * s := by rw [← hs']
          _ = m * k := hk
          _ = g * (m / g) * k := by rw [← hm_eq]
          _ = g * ((m / g) * k) := by ring
      exact Nat.eq_of_mul_eq_mul_left hg_pos hmul
    have h_stride_dvd_u : (m / g) ∣ u := h_cop.dvd_of_dvd_mul_right h_stride_dvd_us'
    have h_le : m / g ≤ u := Nat.le_of_dvd hu_pos h_stride_dvd_u
    omega

/-- Persistent prime-stride cursor advancement on a tile miss (`off ≥ tile_len`):
    no offset in `[t, t + tile_len)` is divisible by `m`, and `off - tile_len` is the
    exact next hit offset for tile `t + tile_len`. -/
theorem prime_cursor_miss_advance {z_0 s m t tile_len off : ℕ}
    (h_next : IsNextHitOffset z_0 s m t off)
    (h_miss : tile_len ≤ off) :
    (∀ u < tile_len, ¬ (m ∣ (z_0 + (t + u) * s))) ∧
      IsNextHitOffset z_0 s m (t + tile_len) (off - tile_len) := by
  refine ⟨fun u hu => h_next.2 u (Nat.lt_of_lt_of_le hu h_miss), ?_, ?_⟩
  · have h_idx : t + tile_len + (off - tile_len) = t + off := by omega
    rw [h_idx]
    exact h_next.1
  · intro u hu
    have h_idx : t + tile_len + u = t + (tile_len + u) := by omega
    rw [h_idx]
    exact h_next.2 (tile_len + u) (by omega)

/-- Stepping a persistent cursor by `j * stride` preserves divisibility and skips no hits. -/
theorem prime_stride_iter_hits {z_0 s m t off : ℕ}
    (hm : 0 < m)
    (h_next : IsNextHitOffset z_0 s m t off) :
    ∀ j : ℕ,
      m ∣ (z_0 + (t + (off + j * (m / Nat.gcd s m))) * s) ∧
        ∀ u, off + j * (m / Nat.gcd s m) < u →
          u < off + (j + 1) * (m / Nat.gcd s m) →
          ¬ (m ∣ (z_0 + (t + u) * s)) := by
  set stride := m / Nat.gcd s m
  intro j
  induction j with
  | zero =>
    have h0 : m ∣ (z_0 + (t + (off + 0 * stride)) * s) := by
      simpa using h_next.1
    refine ⟨h0, ?_⟩
    intro u hu_gt hu_lt
    have hstep := (prime_stride_dvd_step (s := s) hm h_next.1).2 (u - off) (by omega) (by omega)
    have h_eq : z_0 + (t + u) * s = z_0 + (t + off) * s + (u - off) * s := by
      have htu : t + u = (t + off) + (u - off) := by omega
      rw [htu]
      ring
    rw [h_eq]
    exact hstep
  | succ j ih =>
    have h_cur : m ∣ (z_0 + (t + (off + (j + 1) * stride)) * s) := by
      have hstep := (prime_stride_dvd_step (s := s) hm ih.1).1
      have h_eq :
          z_0 + (t + (off + (j + 1) * stride)) * s =
            z_0 + (t + (off + j * stride)) * s + stride * s := by
        ring
      rw [h_eq]
      exact hstep
    refine ⟨h_cur, ?_⟩
    intro u hu_gt hu_lt
    have h_next_mul : (j + 1 + 1) * stride = (j + 1) * stride + stride := by ring
    have hstep := (prime_stride_dvd_step (s := s) hm h_cur).2
      (u - (off + (j + 1) * stride)) (by omega) (by omega)
    have h_eq :
        z_0 + (t + u) * s =
          z_0 + (t + (off + (j + 1) * stride)) * s + (u - (off + (j + 1) * stride)) * s := by
      have htu : t + u = (t + (off + (j + 1) * stride)) + (u - (off + (j + 1) * stride)) := by
        omega
      rw [htu]
      ring
    rw [h_eq]
    exact hstep

/-- Persistent prime-stride cursor advancement on a tile hit (`off < tile_len`):
    stepping `m_steps` times by `stride = m / gcd s m` until `off + m_steps * stride ≥ tile_len`
    (with the last visited hit `off + (m_steps - 1) * stride < tile_len`) marks the exact set of
    divisible offsets in `[t, t + tile_len)` and produces the exact next hit offset
    `(off + m_steps * stride) - tile_len` for tile `t + tile_len`. -/
theorem prime_cursor_hit_advance {z_0 s m t tile_len off m_steps : ℕ}
    (hm : 0 < m)
    (h_next : IsNextHitOffset z_0 s m t off)
    (h_reach : tile_len ≤ off + m_steps * (m / Nat.gcd s m))
    (h_min : ∀ j < m_steps, off + j * (m / Nat.gcd s m) < tile_len) :
    (∀ u < tile_len,
        (m ∣ (z_0 + (t + u) * s)) ↔
          ∃ j < m_steps, u = off + j * (m / Nat.gcd s m)) ∧
      IsNextHitOffset z_0 s m (t + tile_len)
        (off + m_steps * (m / Nat.gcd s m) - tile_len) := by
  have h_stride_pos : 0 < m / Nat.gcd s m := by
    have hg_le : Nat.gcd s m ≤ m := Nat.gcd_le_right s hm
    exact Nat.div_pos hg_le (Nat.gcd_pos_of_pos_right s hm)
  have h_iter := prime_stride_iter_hits hm h_next
  constructor
  · intro u hu_tile
    constructor
    · intro h_dvd
      have h_ge_off : off ≤ u := by
        by_contra hlt
        exact h_next.2 u (by omega) h_dvd
      let j := (u - off) / (m / Nat.gcd s m)
      have hj_mul_le : off + j * (m / Nat.gcd s m) ≤ u := by
        have h1 : j * (m / Nat.gcd s m) ≤ u - off := Nat.div_mul_le_self (u - off) (m / Nat.gcd s m)
        omega
      have hu_lt_next : u < off + (j + 1) * (m / Nat.gcd s m) := by
        have hdiv : u - off < (j + 1) * (m / Nat.gcd s m) := by
          have h1 := Nat.lt_div_mul_add (a := u - off) h_stride_pos
          rw [Nat.add_mul, Nat.one_mul]
          exact h1
        omega
      have hu_eq : u = off + j * (m / Nat.gcd s m) := by
        by_contra hne
        exact (h_iter j).2 u (by omega) hu_lt_next h_dvd
      have hj_lt : j < m_steps := by
        by_contra hge
        have hge' : m_steps ≤ j := by omega
        have hmul : m_steps * (m / Nat.gcd s m) ≤ j * (m / Nat.gcd s m) :=
          Nat.mul_le_mul_right (m / Nat.gcd s m) hge'
        omega
      exact ⟨j, hj_lt, hu_eq⟩
    · rintro ⟨j, _hj, rfl⟩
      exact (h_iter j).1
  · constructor
    · have h_idx :
          t + tile_len + (off + m_steps * (m / Nat.gcd s m) - tile_len) =
            t + (off + m_steps * (m / Nat.gcd s m)) := by
        omega
      rw [h_idx]
      exact (h_iter m_steps).1
    · intro u hu_lt
      have h_idx : t + tile_len + u = t + (tile_len + u) := by omega
      rw [h_idx]
      by_cases h_lt_off : tile_len + u < off
      · exact h_next.2 (tile_len + u) h_lt_off
      · have h_pos_steps : 0 < m_steps := by
          by_contra h0
          have hm0 : m_steps = 0 := by omega
          rw [hm0, Nat.zero_mul, Nat.add_zero] at h_reach hu_lt
          omega
        have h_prev_lt : off + (m_steps - 1) * (m / Nat.gcd s m) < tile_len :=
          h_min (m_steps - 1) (by omega)
        have h_eq_succ : (m_steps - 1) + 1 = m_steps := by omega
        have h_gap := (h_iter (m_steps - 1)).2 (tile_len + u) (by omega) (by rw [h_eq_succ]; omega)
        exact h_gap

end UALBF.QPN.SieveSoundness
