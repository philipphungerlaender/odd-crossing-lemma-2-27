module

public import OddCrossing.Theorems

/-!
**The crossing lemma and other consequences** of the two main inequalities. The proofs choose the parameters `r` or `p` and `q`. They do not use anything else about the
independent odd crossing number. Only in the last section we use its definition.
-/

@[expose] public section

noncomputable section
open Finset OAI.Paper170
open scoped BigOperators Classical

namespace OddCrossing

section AllGraphs

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) {n e : ℝ}

/-- **The crossing lemma** for graphs with `n` vertices and `e ≥ 3 * n` edges. -/
theorem crossing_lemma (hn : n = Fintype.card V) (he : e = Fintype.card E) (h : 3 * n ≤ e) :
    e * (e - 3 * n) * (2 * e - 3 * n) / (27 * n ^ 2) ≤ independentOddCrossingNumber G := by
  -- the parameter `r` is the integer part of `2 * e / (3 * n)`
  have hE := two_mul_edges_le G
  rw [← hn, ← he] at hE
  have hn0 : 0 ≤ n := by rw [hn]; exact Nat.cast_nonneg _
  rcases hn0.eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  obtain ⟨x, hx⟩ : ∃ x, x = 2 * e / (3 * n) := ⟨_, rfl⟩
  have hex : e = 3 / 2 * x * n := by rw [hx]; field_simp
  have hx2 : 2 ≤ x := le_of_mul_le_mul_right (by linarith : 2 * n ≤ x * n) hpos
  obtain ⟨r, hr⟩ : ∃ r : ℕ, r = ⌊x⌋₊ := ⟨_, rfl⟩
  have hr1 : (r : ℝ) ≤ x := by rw [hr]; exact Nat.floor_le (by linarith)
  have hr2 : x < r + 1 := by rw [hr]; exact Nat.lt_floor_add_one x
  have hlt : r < Fintype.card V := by
    have h1 : 3 * x ≤ n - 1 := by
      have h2 : 3 * x * n ≤ (n - 1) * n := by rw [hex] at hE; linarith
      exact le_of_mul_le_mul_right h2 hpos
    have h2 : (r : ℝ) < Fintype.card V := by rw [← hn]; linarith
    exact_mod_cast h2
  refine le_trans ?_ (all_graphs G hn he r hlt)
  rw [Nat.cast_choose_two]
  -- the difference is a sum of nonnegative numbers
  have h1 : (r : ℝ) * (r - 1) / 2 * (e - (r + 1) * n) - e * (e - 3 * n) * (2 * e - 3 * n) / (27 * n ^ 2) =
      (x - r) * (r + 1 - x) * (x + 2 * r - 2) / 4 * n := by
    rw [hex]; field_simp; ring
  have h2 : 0 ≤ (x - r) * (r + 1 - x) * (x + 2 * r - 2) / 4 * n :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by norm_num)) hn0
  have h3 : 0 ≤ (r : ℝ) * (r - 1) / 2 * (r + 2).choose 2 :=
    mul_nonneg (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)) (Nat.cast_nonneg _)
  linarith

/-- The crossing lemma for graphs with at least `c * n` edges. For large `c` the first factor is close to `2 / 27`. -/
theorem crossing_lemma_ratio (hn : n = Fintype.card V) (he : e = Fintype.card E) {c : ℝ} (hc : 3 ≤ c) (h : c * n ≤ e) :
    (c - 3) * (2 * c - 3) / (27 * c ^ 2) * (e ^ 3 / n ^ 2) ≤ independentOddCrossingNumber G := by
  have hn0 : 0 ≤ n := by rw [hn]; exact Nat.cast_nonneg _
  rcases hn0.eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  refine le_trans ?_ (crossing_lemma G hn he (le_trans (mul_le_mul_of_nonneg_right hc hn0) h))
  have hc0 : 0 < c := by linarith
  have he0 : 0 < e := lt_of_lt_of_le (mul_pos hc0 hpos) h
  have h1 : (c - 3) * e ≤ c * (e - 3 * n) := by linarith
  have h2 : (2 * c - 3) * e ≤ c * (2 * e - 3 * n) := by linarith
  have h3 : (c - 3) * e * ((2 * c - 3) * e) ≤ c * (e - 3 * n) * (c * (2 * e - 3 * n)) :=
    mul_le_mul h1 h2 (mul_nonneg (by linarith) he0.le) (le_trans (mul_nonneg (by linarith) he0.le) h1)
  have h4 : (c - 3) * (2 * c - 3) / (27 * c ^ 2) * (e ^ 3 / n ^ 2) = e / (27 * n ^ 2 * c ^ 2) * ((c - 3) * e * ((2 * c - 3) * e)) := by field_simp
  have h5 : e * (e - 3 * n) * (2 * e - 3 * n) / (27 * n ^ 2) = e / (27 * n ^ 2 * c ^ 2) * (c * (e - 3 * n) * (c * (2 * e - 3 * n))) := by field_simp
  rw [h4, h5]
  exact mul_le_mul_of_nonneg_left h3 (by positivity)

end AllGraphs

/-- **Every constant below `2 / 27`** is possible for all graphs with sufficiently many edges, `e ≥ C * n`. -/
theorem crossing_lemma_constant {k : ℝ} (hk : k < 2 / 27) :
    ∃ C : ℝ, ∀ (V E : Type) [Fintype V] [Fintype E] (G : Graph V E) (n e : ℝ), n = Fintype.card V → e = Fintype.card E → C * n ≤ e →
      k * (e ^ 3 / n ^ 2) ≤ independentOddCrossingNumber G := by
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = 2 / 27 - k := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; linarith
  refine ⟨3 + 1 / (3 * θ), fun V E _ _ G n e hn he h => ?_⟩
  have hc : (3 : ℝ) ≤ 3 + 1 / (3 * θ) := le_add_of_nonneg_right (by positivity)
  refine le_trans ?_ (crossing_lemma_ratio G hn he hc h)
  have he0 : 0 ≤ e := by rw [he]; exact Nat.cast_nonneg _
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  obtain ⟨c, hcd⟩ : ∃ c, c = 3 + 1 / (3 * θ) := ⟨_, rfl⟩
  rw [← hcd] at hc ⊢
  have hc0 : 0 < c := by linarith
  have h1 : 1 ≤ 3 * θ * c := by
    rw [hcd, mul_add, mul_one_div_cancel (by positivity)]
    linarith
  rw [le_div_iff₀ (by positivity), show k = 2 / 27 - θ by rw [hθ]; ring]
  nlinarith

section Bipartite

variable {A B E : Type} [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E) (hG : ∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft)
include hG

/-- **The crossing lemma for bipartite graphs** with `n` vertices and `e` edges. -/
theorem crossing_lemma_bipartite {n e : ℝ} (hn : n = Fintype.card (A ⊕ B)) (he : e = Fintype.card E) :
    (e - 2 * n) * (2 * e - n) ^ 2 / (27 * n ^ 2) ≤ independentOddCrossingNumber G := by
  -- the parameters `p` and `q` are equal or consecutive
  have hw : (0 : ℝ) ≤ independentOddCrossingNumber G := Nat.cast_nonneg _
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = Fintype.card A := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = Fintype.card B := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; exact Nat.cast_nonneg _
  have hb0 : 0 ≤ b := by rw [hb]; exact Nat.cast_nonneg _
  rw [Fintype.card_sum, Nat.cast_add, ← ha, ← hb] at hn
  have hn0 : 0 ≤ n := by linarith
  -- for at most `2 * n` edges the left-hand side is not positive
  rcases le_or_gt e (2 * n) with h | h
  · exact le_trans (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)) (by positivity)) hw
  have hE : e ≤ a * b := by rw [he, ha, hb]; exact card_edges_bipartite hG
  have hpos : 0 < n := by
    rcases hn0.eq_or_lt with h0 | h0
    · have h1 : a = 0 := by linarith
      rw [h1, zero_mul] at hE
      linarith
    · exact h0
  obtain ⟨x, hx⟩ : ∃ x, x = 2 * e / (3 * n) := ⟨_, rfl⟩
  have hex : e = 3 / 2 * x * n := by rw [hx]; field_simp
  have hx1 : 4 / 3 < x := lt_of_mul_lt_mul_right (by linarith : 4 / 3 * n < x * n) hn0
  have h3 : (e - 2 * n) * (2 * e - n) ^ 2 / (27 * n ^ 2) = (3 / 2 * x - 2) * (x - 1 / 3) ^ 2 / 3 * n := by
    rw [hex]; field_simp; ring
  rw [h3]
  -- the number `3 / 2 * x` is smaller than the sizes of the classes
  have hP : 0 < a * b := by linarith
  have hap : 0 < a := pos_of_mul_pos_left hP hb0
  have hbp : 0 < b := pos_of_mul_pos_right hP ha0
  have hxa : 3 / 2 * x < a := lt_of_mul_lt_mul_right (by rw [hex, hn] at hE; nlinarith : 3 / 2 * x * b < a * b) hb0
  have hxb : 3 / 2 * x < b := lt_of_mul_lt_mul_right (by rw [hex, hn] at hE; nlinarith : 3 / 2 * x * a < b * a) ha0
  obtain ⟨p, hp⟩ : ∃ p : ℕ, p = ⌊x - 1 / 3⌋₊ := ⟨_, rfl⟩
  have hp1 : (p : ℝ) ≤ x - 1 / 3 := by rw [hp]; exact Nat.floor_le (by linarith)
  have hp2 : x - 4 / 3 < p := by
    have h1 := Nat.lt_floor_add_one (x - 1 / 3)
    rw [← hp] at h1; linarith
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hpa : p < Fintype.card A := by
    have h1 : (p : ℝ) < Fintype.card A := by rw [← ha]; linarith
    exact_mod_cast h1
  have hpb : p < Fintype.card B := by
    have h1 : (p : ℝ) < Fintype.card B := by rw [← hb]; linarith
    exact_mod_cast h1
  rcases le_or_gt (x - 1) p with hd | hd
  · -- `p = x - 2 / 3 + δ` with `|δ| ≤ 1 / 3`, and `q = p`
    refine le_trans ?_ (bipartite_graphs G hG ha hb he p p (Or.inl hpa))
    obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = p - (x - 2 / 3) := ⟨_, rfl⟩
    have hpδ : (p : ℝ) = x - 2 / 3 + δ := by rw [hδ]; ring
    have h5 : (p : ℝ) * p * (e - (p + 1) * a - (p + 1) * b) = (3 / 2 * x - 2) * (x - 1 / 3) ^ 2 / 3 * n +
        (1 / 3 - δ) * ((1 / 3 + δ) * (3 / 2 * x - 1) + ((δ + 1 / 6) ^ 2 + 1 / 12)) * n := by rw [hex, hn, hpδ]; ring
    have h6 : 0 ≤ (1 / 3 - δ) * ((1 / 3 + δ) * (3 / 2 * x - 1) + ((δ + 1 / 6) ^ 2 + 1 / 12)) * n := by
      have h7 : 0 ≤ (1 / 3 + δ) * (3 / 2 * x - 1) := mul_nonneg (by linarith) (by linarith)
      exact mul_nonneg (mul_nonneg (by linarith) (by positivity)) hn0
    have h7 : 0 ≤ (p : ℝ) * p * ((p + 1) * (p + 1)) := by positivity
    linarith
  · -- `p + 1 / 2 = x - 2 / 3 + δ` with `|δ| ≤ 1 / 6`, and the free factor `p + 1` belongs to the larger class
    have key : (p : ℝ) * (p + 1) * (e - (p + 1) * n - n / 2) ≤ independentOddCrossingNumber G := by
      have h7 : 0 ≤ (p : ℝ) * (p + 1) * ((p + 1) * (p + 1 + 1)) := by positivity
      rcases le_total a b with hab | hab
      · refine le_trans ?_ (bipartite_graphs G hG ha hb he p (p + 1) (Or.inl hpa))
        have h4 : (p : ℝ) * (p + 1) * (e - (p + 1) * n - n / 2) ≤ (p : ℝ) * (p + 1) * (e - (p + 1 + 1) * a - (p + 1) * b) :=
          mul_le_mul_of_nonneg_left (by rw [hn]; linarith) (by positivity)
        push_cast
        linarith
      · refine le_trans ?_ (bipartite_graphs G hG ha hb he (p + 1) p (Or.inr hpb))
        have h4 : (p : ℝ) * (p + 1) * (e - (p + 1) * n - n / 2) ≤ (p : ℝ) * (p + 1) * (e - (p + 1) * a - (p + 1 + 1) * b) :=
          mul_le_mul_of_nonneg_left (by rw [hn]; linarith) (by positivity)
        push_cast
        linarith
    refine le_trans ?_ key
    obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = p + 1 / 2 - (x - 2 / 3) := ⟨_, rfl⟩
    have hpδ : (p : ℝ) = x - 7 / 6 + δ := by rw [hδ]; ring
    have h5 : (p : ℝ) * (p + 1) * (e - (p + 1) * n - n / 2) = (3 / 2 * x - 2) * (x - 1 / 3) ^ 2 / 3 * n +
        (1 / 6 + δ) * ((1 / 6 - δ) * (3 / 2 * x - 1) + (2 / 9 + δ / 6 - δ ^ 2)) * n := by rw [hex, hpδ]; ring
    have h6 : 0 ≤ (1 / 6 + δ) * ((1 / 6 - δ) * (3 / 2 * x - 1) + (2 / 9 + δ / 6 - δ ^ 2)) * n := by
      have h7 : 0 ≤ (1 / 6 - δ) * (3 / 2 * x - 1) := mul_nonneg (by linarith) (by linarith)
      have h8 : δ ^ 2 ≤ (1 / 6) ^ 2 := sq_le_sq' (by linarith) (by linarith)
      exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) hn0
    linarith

/-- The crossing lemma for bipartite graphs with at least `c * n` edges. For large `c` the first factor is close to `4 / 27`. -/
theorem crossing_lemma_bipartite_ratio {n e : ℝ} (hn : n = Fintype.card (A ⊕ B)) (he : e = Fintype.card E) {c : ℝ} (hc : 2 ≤ c) (h : c * n ≤ e) :
    (c - 2) * (2 * c - 1) ^ 2 / (27 * c ^ 3) * (e ^ 3 / n ^ 2) ≤ independentOddCrossingNumber G := by
  have hn0 : 0 ≤ n := by rw [hn]; exact Nat.cast_nonneg _
  rcases hn0.eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  refine le_trans ?_ (crossing_lemma_bipartite G hG hn he)
  have hc0 : 0 < c := by linarith
  have he0 : 0 < e := lt_of_lt_of_le (mul_pos hc0 hpos) h
  have h1 : (c - 2) * e ≤ c * (e - 2 * n) := by linarith
  have h2 : (2 * c - 1) * e ≤ c * (2 * e - n) := by linarith
  have h3 : (c - 2) * e * ((2 * c - 1) * e) ^ 2 ≤ c * (e - 2 * n) * (c * (2 * e - n)) ^ 2 :=
    mul_le_mul h1 (pow_le_pow_left₀ (mul_nonneg (by linarith) he0.le) h2 2) (by positivity) (le_trans (mul_nonneg (by linarith) he0.le) h1)
  have h4 : (c - 2) * (2 * c - 1) ^ 2 / (27 * c ^ 3) * (e ^ 3 / n ^ 2) = 1 / (27 * n ^ 2 * c ^ 3) * ((c - 2) * e * ((2 * c - 1) * e) ^ 2) := by field_simp
  have h5 : (e - 2 * n) * (2 * e - n) ^ 2 / (27 * n ^ 2) = 1 / (27 * n ^ 2 * c ^ 3) * (c * (e - 2 * n) * (c * (2 * e - n)) ^ 2) := by field_simp
  rw [h4, h5]
  exact mul_le_mul_of_nonneg_left h3 (by positivity)

/-- **The crossing lemma for bipartite graphs with `m` and `n` vertices in the two classes.** -/
theorem crossing_lemma_classes {m n e : ℝ} (hm : m = Fintype.card A) (hn : n = Fintype.card B) (he : e = Fintype.card E) (h : m + n ≤ e) :
    (e - m - n) ^ 3 / (27 * (m * n)) - (m ^ 2 + m * n + n ^ 2) / (12 * (m * n)) * (e - m - n) - (m + n) / 8 ≤ independentOddCrossingNumber G := by
  have hE : e ≤ m * n := by rw [he, hm, hn]; exact card_edges_bipartite hG
  have hm0 : 0 ≤ m := by rw [hm]; exact Nat.cast_nonneg _
  have hn0 : 0 ≤ n := by rw [hn]; exact Nat.cast_nonneg _
  -- if there are no edges, then there are no vertices
  rcases (mul_nonneg hm0 hn0).eq_or_lt with h0 | h0
  · have h1 : m = 0 := by linarith
    have h2 : n = 0 := by linarith
    rw [h1, h2]; simp
  replace hm0 : 0 < m := pos_of_mul_pos_left h0 hn0
  replace hn0 : 0 < n := pos_of_mul_pos_right h0 hm0.le
  have hm1 : 1 ≤ m := by rw [hm] at hm0 ⊢; exact_mod_cast hm0
  have hn1 : 1 ≤ n := by rw [hn] at hn0 ⊢; exact_mod_cast hn0
  obtain ⟨x, hx⟩ : ∃ x, x = e - m - n := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; linarith
  rw [← hx]
  -- the parameters `p` and `q` are the integers closest to `x / (3 * n)` and `x / (3 * m)`
  have near : ∀ y : ℝ, 0 ≤ y → ∃ (p : ℕ) (δ : ℝ), (p : ℝ) = y + δ ∧ -(1 / 2) ≤ δ ∧ δ ≤ 1 / 2 := by
    intro y hy
    have h1 := Nat.floor_le (by linarith : 0 ≤ y + 1 / 2)
    have h2 := Nat.lt_floor_add_one (y + 1 / 2)
    exact ⟨⌊y + 1 / 2⌋₊, ⌊y + 1 / 2⌋₊ - y, by ring, by linarith, by linarith⟩
  obtain ⟨p, δ, hp, hδ1, hδ2⟩ := near (x / (3 * n)) (by positivity)
  obtain ⟨q, η, hq, hη1, hη2⟩ := near (x / (3 * m)) (by positivity)
  have hpm : p < Fintype.card A := by
    have h1 : x / (3 * n) ≤ m / 3 := by rw [div_le_div_iff₀ (by positivity) (by norm_num), hx]; nlinarith
    have h2 : (p : ℝ) < Fintype.card A := by rw [← hm]; linarith
    exact_mod_cast h2
  refine le_trans ?_ (bipartite_graphs G hG hm hn he p q (Or.inl hpm))
  have hδ : δ ^ 2 ≤ 1 / 4 := by nlinarith
  have hη : η ^ 2 ≤ 1 / 4 := by nlinarith
  have hδη : δ * η ≤ 1 / 4 := by nlinarith [sq_nonneg (δ - η)]
  have h1 : (p : ℝ) * q * (e - (q + 1) * m - (p + 1) * n) = x ^ 3 / (27 * (m * n)) - x / (3 * (m * n)) * (δ ^ 2 * n ^ 2 + η ^ 2 * m ^ 2 + δ * η * (m * n)) -
      δ * η * (η * m + δ * n) := by
    rw [hp, hq, show e = x + m + n by rw [hx]; ring]; field_simp; ring
  have h2 : x / (3 * (m * n)) * (δ ^ 2 * n ^ 2 + η ^ 2 * m ^ 2 + δ * η * (m * n)) ≤ (m ^ 2 + m * n + n ^ 2) / (12 * (m * n)) * x := by
    rw [show (m ^ 2 + m * n + n ^ 2) / (12 * (m * n)) * x = x / (3 * (m * n)) * (1 / 4 * n ^ 2 + 1 / 4 * m ^ 2 + 1 / 4 * (m * n)) by field_simp; ring]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    gcongr
  have h3 : δ * η * (η * m + δ * n) ≤ (m + n) / 8 := by
    have h4 : δ * η ^ 2 ≤ 1 / 8 := by nlinarith [sq_nonneg η]
    have h5 : δ ^ 2 * η ≤ 1 / 8 := by nlinarith [sq_nonneg δ]
    nlinarith
  have h4 : 0 ≤ (p : ℝ) * q * ((p + 1) * (q + 1)) := by positivity
  linarith

end Bipartite

/-- **Every constant below `4 / 27`** is possible for all bipartite graphs with sufficiently many edges, `e ≥ C * n`. -/
theorem crossing_lemma_constant_bipartite {k : ℝ} (hk : k < 4 / 27) :
    ∃ C : ℝ, ∀ (A B E : Type) [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E) (n e : ℝ), (∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft) →
      n = Fintype.card (A ⊕ B) → e = Fintype.card E → C * n ≤ e → k * (e ^ 3 / n ^ 2) ≤ independentOddCrossingNumber G := by
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = 4 / 27 - k := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; linarith
  refine ⟨2 + 4 / (9 * θ), fun A B E _ _ _ G n e hG hn he h => ?_⟩
  have hc : (2 : ℝ) ≤ 2 + 4 / (9 * θ) := le_add_of_nonneg_right (by positivity)
  refine le_trans ?_ (crossing_lemma_bipartite_ratio G hG hn he hc h)
  have he0 : 0 ≤ e := by rw [he]; exact Nat.cast_nonneg _
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  obtain ⟨c, hcd⟩ : ∃ c, c = 2 + 4 / (9 * θ) := ⟨_, rfl⟩
  rw [← hcd] at hc ⊢
  have hc0 : 0 < c := by linarith
  have h1 : 4 / 9 ≤ θ * c := by
    rw [hcd, mul_add, show θ * (4 / (9 * θ)) = 4 / 9 by field_simp]
    linarith
  rw [le_div_iff₀ (by positivity), show k = 4 / 27 - θ by rw [hθ]; ring]
  have h2 : 4 / 9 * c ^ 2 ≤ θ * c * c ^ 2 := mul_le_mul_of_nonneg_right h1 (by positivity)
  nlinarith

/-- **Every constant below `1 / 27`** is possible for all bipartite graphs with `m` and `n` vertices in the two classes, `e ≥ C * m` and `e ≥ C * n`. -/
theorem crossing_lemma_constant_classes {k : ℝ} (hk : k < 1 / 27) :
    ∃ C : ℝ, ∀ (A B E : Type) [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E) (m n e : ℝ), (∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft) →
      m = Fintype.card A → n = Fintype.card B → e = Fintype.card E → C * m ≤ e → C * n ≤ e → k * (e ^ 3 / (m * n)) ≤ independentOddCrossingNumber G := by
  obtain ⟨y, hy0, hy1, hy2⟩ : ∃ y : ℝ, 0 < y ∧ y ≤ 1 / 2 ∧ y ≤ 2 * (1 / 27 - k) :=
    ⟨min (1 / 2) (2 * (1 / 27 - k)), lt_min (by norm_num) (by linarith), min_le_left _ _, min_le_right _ _⟩
  refine ⟨1 / y, fun A B E _ _ _ G m n e hG hm hn he h1 h2 => ?_⟩
  have hm0 : 0 ≤ m := by rw [hm]; exact Nat.cast_nonneg _
  have hn0 : 0 ≤ n := by rw [hn]; exact Nat.cast_nonneg _
  have he0 : 0 ≤ e := by rw [he]; exact Nat.cast_nonneg _
  have h1' : m ≤ y * e := by rw [one_div_mul_eq_div, div_le_iff₀ hy0] at h1; linarith
  have h2' : n ≤ y * e := by rw [one_div_mul_eq_div, div_le_iff₀ hy0] at h2; linarith
  rcases (mul_nonneg hm0 hn0).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  have h3 : y * e ≤ 1 / 2 * e := mul_le_mul_of_nonneg_right hy1 he0
  refine le_trans ?_ (crossing_lemma_classes G hG hm hn he (by linarith))
  obtain ⟨x, hx⟩ : ∃ x, x = e - m - n := ⟨_, rfl⟩
  rw [← hx]
  have hx0 : 0 ≤ (1 - 2 * y) * e := mul_nonneg (by linarith) he0
  have hx1 : (1 - 2 * y) * e ≤ x := by rw [hx]; linarith
  have h4 : (1 - 6 * y) * e ^ 3 ≤ x ^ 3 := by
    refine le_trans ?_ (pow_le_pow_left₀ hx0 hx1 3)
    rw [mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h5 : 0 ≤ 4 * y ^ 2 * (3 - 2 * y) := mul_nonneg (by positivity) (by linarith)
    linarith
  have h5 : (m ^ 2 + m * n + n ^ 2) * x ≤ 3 * y ^ 2 * e ^ 3 := by
    have h6 : m ^ 2 + m * n + n ^ 2 ≤ 3 * (y * e) ^ 2 := by nlinarith
    calc (m ^ 2 + m * n + n ^ 2) * x ≤ 3 * (y * e) ^ 2 * e := mul_le_mul h6 (by linarith) (hx0.trans hx1) (by positivity)
      _ = 3 * y ^ 2 * e ^ 3 := by ring
  have h7 : m * n * (m + n) ≤ 2 * y ^ 3 * e ^ 3 := by
    calc m * n * (m + n) ≤ (y * e * (y * e)) * (2 * (y * e)) :=
          mul_le_mul (mul_le_mul h1' h2' hn0 (by positivity)) (by linarith) (by positivity) (by positivity)
      _ = 2 * y ^ 3 * e ^ 3 := by ring
  have h8 : k * (e ^ 3 / (m * n)) = k * e ^ 3 / (m * n) := by ring
  have hm' : m ≠ 0 := left_ne_zero_of_mul h0.ne'
  have hn' : n ≠ 0 := right_ne_zero_of_mul h0.ne'
  have h9 : x ^ 3 / (27 * (m * n)) - (m ^ 2 + m * n + n ^ 2) / (12 * (m * n)) * x - (m + n) / 8 =
      (x ^ 3 / 27 - (m ^ 2 + m * n + n ^ 2) * x / 12 - m * n * (m + n) / 8) / (m * n) := by field_simp
  rw [h8, h9]
  refine div_le_div_of_nonneg_right ?_ h0.le
  have h10 : (6 / 27 * y + y ^ 2 / 4 + y ^ 3 / 4) * e ^ 3 ≤ (1 / 27 - k) * e ^ 3 := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h11 : y ^ 2 ≤ 1 / 2 * y := by nlinarith
    have h12 : y ^ 3 ≤ 1 / 4 * y := by nlinarith
    linarith
  linarith

/-! ### Complete graphs and complete bipartite graphs -/

/-- **Complete graphs** with `n` vertices. The division and the subtraction in this formula are the ones of natural numbers, so `n / 2` is the integer part. -/
theorem complete_graph {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (hG : ∀ u v, u ≠ v → Adjacent G u v) {n : ℕ} (hn : n = Fintype.card V) :
    n / 2 * ((n - 1) / 2) * ((n - 2) / 2) * ((n - 3) / 2) ≤ 4 * independentOddCrossingNumber G := by
  have key : ∀ r : ℕ, r < n → (r : ℝ) * (r - 1) * (n - r - 1) * (n - r - 2) ≤ 4 * independentOddCrossingNumber G := by
    intro r hr
    have h1 := all_graphs G rfl rfl r (by rw [← hn]; exact hr)
    rw [complete_edges hG, ← hn, Nat.cast_choose_two, Nat.cast_choose_two] at h1
    push_cast at h1
    linarith
  obtain ⟨k, h⟩ : ∃ k, n = 2 * k ∨ n = 2 * k + 1 := ⟨n / 2, by omega⟩
  rcases k with _ | _ | k
  · rcases h with rfl | rfl <;> simp
  · rcases h with rfl | rfl <;> simp
  · have h1 := key (k + 2) (by omega)
    rcases h with h | h
    · rw [show n / 2 = k + 2 by omega, show (n - 1) / 2 = k + 1 by omega, show (n - 2) / 2 = k + 1 by omega, show (n - 3) / 2 = k by omega]
      have h2 : ((k + 2 : ℕ) : ℝ) * ((k + 2 : ℕ) - 1) * (n - (k + 2 : ℕ) - 1) * (n - (k + 2 : ℕ) - 2) = (((k + 2) * (k + 1) * (k + 1) * k : ℕ) : ℝ) := by
        rw [h]; push_cast; ring
      rw [h2] at h1
      exact_mod_cast h1
    · rw [show n / 2 = k + 2 by omega, show (n - 1) / 2 = k + 2 by omega, show (n - 2) / 2 = k + 1 by omega, show (n - 3) / 2 = k + 1 by omega]
      have h2 : ((k + 2 : ℕ) : ℝ) * ((k + 2 : ℕ) - 1) * (n - (k + 2 : ℕ) - 1) * (n - (k + 2 : ℕ) - 2) = (((k + 2) * (k + 2) * (k + 1) * (k + 1) : ℕ) : ℝ) := by
        rw [h]; push_cast; ring
      rw [h2] at h1
      exact_mod_cast h1

/-- **Complete bipartite graphs** with `m` and `n` vertices in the two classes. The division and the subtraction are the ones of natural numbers. -/
theorem complete_bipartite {A B E : Type} [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E) (hG : ∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft)
    (hc : ∀ a b, Adjacent G (Sum.inl a) (Sum.inr b)) {m n : ℕ} (hm : m = Fintype.card A) (hn : n = Fintype.card B) :
    m / 2 * ((m - 1) / 2) * (n / 2 * ((n - 1) / 2)) ≤ independentOddCrossingNumber G := by
  have half : ∀ m : ℕ, 1 ≤ m → ((m / 2 * ((m - 1) / 2) : ℕ) : ℝ) = (m / 2 : ℕ) * ((m : ℝ) - (m / 2 : ℕ) - 1) := by
    intro m hm
    have h1 : ((m - 1) / 2 : ℕ) + m / 2 + 1 = m := by omega
    have h2 : (((m - 1) / 2 : ℕ) : ℝ) + (m / 2 : ℕ) + 1 = m := by exact_mod_cast h1
    rw [Nat.cast_mul, show (((m - 1) / 2 : ℕ) : ℝ) = (m : ℝ) - (m / 2 : ℕ) - 1 by linarith]
  rcases Nat.eq_zero_or_pos m with h0 | h0
  · rw [h0]; simp
  rcases Nat.eq_zero_or_pos n with h1 | h1
  · rw [h1]; simp
  have h2 := bipartite_graphs G hG rfl rfl rfl (m / 2) (n / 2) (Or.inl (by rw [← hm]; omega))
  rw [complete_bipartite_edges hG hc, ← hm, ← hn] at h2
  have h3 : ((m / 2 * ((m - 1) / 2) * (n / 2 * ((n - 1) / 2)) : ℕ) : ℝ) ≤ independentOddCrossingNumber G := by
    rw [Nat.cast_mul, half m h0, half n h1]
    refine le_trans (le_of_eq ?_) h2
    ring
  exact_mod_cast h3

/-! ### Few crossings on every edge -/

/-- If every edge crosses at most `k` edges without a common endpoint an odd number of times, then there are at most `k * e / 2` odd pairs. -/
theorem two_mul_independentOddCrossingNumber_le {V E : Type} [Fintype E] {G : Graph V E} (D : AdmissibleDrawing G) {k : ℕ}
    (hk : ∀ e, {f | Independent G e f ∧ Odd (crossings D e f)}.ncard ≤ k) : 2 * independentOddCrossingNumber G ≤ k * Fintype.card E := by
  refine le_trans (Nat.mul_le_mul_left 2 (Nat.sInf_le (Set.mem_range_self D))) ?_
  rw [← two_mul_independentOddCount, Nat.card_eq_fintype_card, Fintype.card_subtype, card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ)
    fun _ _ => mem_coe.mpr (mem_univ _)]
  calc ∑ e, ((univ.filter fun ef : E × E => Independent G ef.1 ef.2 ∧ Odd (crossings D ef.1 ef.2)).filter fun x => x.1 = e).card
      ≤ ∑ _e : E, k := sum_le_sum fun e _ => ?_
    _ = k * Fintype.card E := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]
  refine le_trans ?_ (hk e)
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn Prod.snd ?_ ?_ (Set.toFinite _)
  · rintro ⟨e', f⟩ h
    obtain ⟨h1, rfl⟩ := mem_filter.mp (mem_coe.mp h)
    exact (mem_filter.mp h1).2
  · rintro ⟨e₁, f₁⟩ h ⟨e₂, f₂⟩ h' hf
    obtain ⟨-, rfl⟩ := mem_filter.mp (mem_coe.mp h)
    obtain ⟨-, h1⟩ := mem_filter.mp (mem_coe.mp h')
    exact Prod.ext h1.symm hf

/-- **Few odd crossings on every edge.** If a graph with `n` vertices has a drawing in which every edge crosses at most `k` edges without a common endpoint an odd number of
times, then it has at most `(9 + 3 √(12 k + 1)) / 4 * n` edges. The other crossings are not restricted. -/
theorem few_odd_crossings {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} (D : AdmissibleDrawing G) (k : ℕ)
    (hk : ∀ e, {f | Independent G e f ∧ Odd (crossings D e f)}.ncard ≤ k) {n e : ℝ} (hn : n = Fintype.card V) (he : e = Fintype.card E) :
    e ≤ (9 + 3 * √(12 * k + 1)) / 4 * n := by
  have hw : (2 * independentOddCrossingNumber G : ℝ) ≤ k * e := by rw [he]; exact_mod_cast two_mul_independentOddCrossingNumber_le D hk
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = √(12 * k + 1) := ⟨_, rfl⟩
  rw [← hs]
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hs2 : s ^ 2 = 12 * k + 1 := by rw [hs, Real.sq_sqrt (by positivity)]
  have hs1 : 1 ≤ s := by rw [hs]; exact Real.one_le_sqrt.mpr (by linarith)
  have hn0 : 0 ≤ n := by rw [hn]; exact Nat.cast_nonneg _
  rcases hn0.eq_or_lt with h0 | hpos
  · have h3 := two_mul_edges_le G
    rw [← hn, ← he, ← h0] at h3
    rw [← h0]
    linarith
  by_contra hcon
  push Not at hcon
  obtain ⟨x, hx⟩ : ∃ x, x = e / n := ⟨_, rfl⟩
  have hex : e = x * n := by rw [hx]; field_simp
  have hxs : (9 + 3 * s) / 4 < x := by rw [hex] at hcon; exact lt_of_mul_lt_mul_right hcon hn0
  have hx0 : 0 < x := by linarith
  have h3 := crossing_lemma G hn he (by rw [hex]; exact mul_le_mul_of_nonneg_right (by linarith) hn0)
  have h5 : e * (e - 3 * n) * (2 * e - 3 * n) / (27 * n ^ 2) = (x - 3) * (2 * x - 3) / 27 * (x * n) := by rw [hex]; field_simp
  have h6 : (x - 3) * (2 * x - 3) / 27 * (x * n) ≤ k / 2 * (x * n) := by rw [← h5, ← hex]; linarith
  have h7 : (x - 3) * (2 * x - 3) / 27 ≤ k / 2 := le_of_mul_le_mul_right h6 (mul_pos hx0 hpos)
  have h8 : (3 * s) ^ 2 < (4 * x - 9) ^ 2 := pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
  nlinarith

/-- **Few odd crossings on every edge of a bipartite graph.** -/
theorem few_odd_crossings_bipartite {A B E : Type} [Fintype A] [Fintype B] [Fintype E] {G : Graph (A ⊕ B) E} (hG : ∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft)
    (D : AdmissibleDrawing G) (k : ℕ) (hk : ∀ e, {f | Independent G e f ∧ Odd (crossings D e f)}.ncard ≤ k) {n e : ℝ}
    (hn : n = Fintype.card (A ⊕ B)) (he : e = Fintype.card E) : e ≤ (3 + √(27 / 2 * k + 1)) / 2 * n := by
  have hw : (2 * independentOddCrossingNumber G : ℝ) ≤ k * e := by rw [he]; exact_mod_cast two_mul_independentOddCrossingNumber_le D hk
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = √(27 / 2 * k + 1) := ⟨_, rfl⟩
  rw [← hs]
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hs2 : s ^ 2 = 27 / 2 * k + 1 := by rw [hs, Real.sq_sqrt (by positivity)]
  have hs1 : 1 ≤ s := by rw [hs]; exact Real.one_le_sqrt.mpr (by linarith)
  have hn0 : 0 ≤ n := by rw [hn]; positivity
  rcases hn0.eq_or_lt with h0 | hpos
  · have h3 := two_mul_edges_le G
    rw [← hn, ← he, ← h0] at h3
    rw [← h0]; linarith
  by_contra hcon
  push Not at hcon
  obtain ⟨x, hx⟩ : ∃ x, x = e / n := ⟨_, rfl⟩
  have hex : e = x * n := by rw [hx]; field_simp
  have hxs : (3 + s) / 2 < x := by rw [hex] at hcon; exact lt_of_mul_lt_mul_right hcon hn0
  have hx0 : 0 < x := by linarith
  have h3 := crossing_lemma_bipartite G hG hn he
  have h5 : (e - 2 * n) * (2 * e - n) ^ 2 / (27 * n ^ 2) = (x - 2) * (2 * x - 1) ^ 2 / 27 * n := by rw [hex]; field_simp
  have h6 : (x - 2) * (2 * x - 1) ^ 2 / 27 * n ≤ k * x / 2 * n := by
    rw [← h5, show (k : ℝ) * x / 2 * n = k * e / 2 by rw [hex]; ring]; linarith
  have h7 : (x - 2) * (2 * x - 1) ^ 2 / 27 ≤ k * x / 2 := le_of_mul_le_mul_right h6 hpos
  -- `(2 * x - 1) ^ 2 ≥ 4 * x * (x - 1)`
  have h8 : (x - 2) * (4 * x * (x - 1)) ≤ (x - 2) * (2 * x - 1) ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
  have h9 : (x - 2) * (x - 1) * x ≤ 27 / 8 * k * x := by linarith
  have h10 : (x - 2) * (x - 1) ≤ 27 / 8 * k := le_of_mul_le_mul_right h9 hx0
  have h11 : s ^ 2 < (2 * x - 3) ^ 2 := pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
  nlinarith

end OddCrossing
