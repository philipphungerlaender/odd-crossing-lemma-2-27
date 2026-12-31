import OddCrossing.Graphs.AllGraphs
import OddCrossing.Graphs.Bipartite

/-!
The bounds for complete graphs and for complete bipartite graphs, for crossing matrices of every genus `γ`. The parameters are multiples of the number
`ξ = 2 / (3 + √(4 * γ + 1))`. We have `ξ = 1 / 2` for the plane, `ξ = (3 - √5) / 2` for the projective plane, and `ξ = 1 / 3` for the torus and the
Klein bottle.
-/

noncomputable section
open Finset OAI.Paper170
open scoped Classical BigOperators

namespace OddCrossing

theorem ratio_spec {γ : ℕ} {ξ : ℝ} (hξ : ξ = 2 / (3 + √(4 * γ + 1))) : 0 < ξ ∧ ξ ≤ 1 / 2 ∧ (2 - γ) * ξ ^ 2 = 3 * ξ - 1 := by
  obtain ⟨q, hq⟩ : ∃ q, q = √(4 * (γ : ℝ) + 1) := ⟨_, rfl⟩
  have h0 : (0 : ℝ) ≤ γ := Nat.cast_nonneg _
  have h1 : 1 ≤ q := by rw [hq]; exact Real.one_le_sqrt.mpr (by linarith)
  have h2 : q ^ 2 = 4 * γ + 1 := by rw [hq]; exact Real.sq_sqrt (by linarith)
  rw [hξ, ← hq]
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  · have h3 : (γ : ℝ) = (q ^ 2 - 1) / 4 := by linarith
    rw [h3]; field_simp; ring

section CompleteGraph

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} {γ : ℕ} {J : E → E → ZMod 2}

/-- In a complete graph with `n` vertices all degrees are `n - 1`. -/
theorem degree_complete (hG : ∀ u v, u ≠ v → Adjacent G u v) (v : V) : degree G v + 1 = Fintype.card V := by
  refine le_antisymm (degree_lt_card G v) ?_
  have h1 : ∀ u : {u // ¬u = v}, ∃ f : {f // dA G f = v}, dB G f.val = u.val := by
    rintro ⟨u, hu⟩
    obtain ⟨e, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ := hG u v hu
    · exact ⟨⟨(e, false), by simp [dA, h3]⟩, by simp [dB, h2]⟩
    · exact ⟨⟨(e, true), by simp [dA, h2]⟩, by simp [dB, h3]⟩
  choose φ hφ using h1
  have h2 : Fintype.card {u // ¬u = v} ≤ Fintype.card {f // dA G f = v} :=
    Fintype.card_le_of_injective φ fun x y h => Subtype.ext (by rw [← hφ x, ← hφ y, h])
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq] at h2
  rw [← card_fiber, Nat.card_eq_fintype_card]
  omega

/-- **Complete graphs.** The parameter is `s = ξ * n / 2`. -/
theorem graph_complete_bound (hJ : IsCrossingMatrix G γ J) (hG : ∀ u v, u ≠ v → Adjacent G u v) {n ξ : ℝ} (hn : n = Fintype.card V)
    (hξ : ξ = 2 / (3 + √(4 * γ + 1))) :
    ξ ^ 2 * (1 - ξ) / 8 * n ^ 4 - (2 * ξ + 1) / 8 * n ^ 3 ≤ (oddEntries G J : ℝ) / 2 := by
  obtain ⟨h1, h2, h3⟩ := ratio_spec hξ
  have hn0 : 0 ≤ n := by rw [hn]; exact Nat.cast_nonneg _
  rcases le_or_gt (ξ * n) 2 with h4 | h4
  · -- the left-hand side is not positive
    refine le_trans ?_ (by positivity : (0 : ℝ) ≤ (oddEntries G J : ℝ) / 2)
    have h5 : ξ ^ 2 * (1 - ξ) / 8 * n ^ 4 - (2 * ξ + 1) / 8 * n ^ 3 = n ^ 3 / 8 * (ξ * (1 - ξ) * (ξ * n) - (2 * ξ + 1)) := by ring
    rw [h5]
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) ?_
    have h6 : ξ * (1 - ξ) * (ξ * n) ≤ ξ * (1 - ξ) * 2 := mul_le_mul_of_nonneg_left h4 (mul_nonneg h1.le (by linarith))
    nlinarith
  · have hn4 : 4 < n := by
      by_contra h5
      have h6 : ξ * n ≤ ξ * 4 := mul_le_mul_of_nonneg_left (not_lt.mp h5) h1.le
      linarith
    obtain ⟨e, he⟩ : ∃ e : ℝ, e = Fintype.card E := ⟨_, rfl⟩
    have hd : ∀ v, (degree G v : ℝ) = n - 1 := by
      intro v
      have h5 : (degree G v : ℝ) + 1 = n := by rw [hn]; exact_mod_cast degree_complete hG v
      linarith
    have h5 : e = n * (n - 1) / 2 := by
      have h6 : (∑ v, (degree G v : ℝ)) = 2 * e := by rw [he]; exact_mod_cast sum_degree G
      rw [sum_congr rfl fun v _ => hd v, sum_const, card_univ, nsmul_eq_mul, ← hn] at h6
      linarith
    have h6 : ξ * n ≤ 1 / 2 * n := mul_le_mul_of_nonneg_right h2 hn0
    have h7 := graph_parameter_bound hJ (s := ξ * n / 2) hn he (by linarith) (by linarith)
    rw [sum_congr rfl fun v _ => by rw [hd v], sum_const, card_univ, nsmul_eq_mul, ← hn, h5] at h7
    refine le_trans ?_ h7
    have h8 : 0 ≤ (2 * ξ + 3) / 8 * n ^ 2 - n / 4 := by
      have h9 : (2 * ξ + 3) / 8 * n ^ 2 - n / 4 = n * ((2 * ξ + 3) * n - 2) / 8 := by ring
      rw [h9]
      have h10 : 0 ≤ ξ * n := by positivity
      exact div_nonneg (mul_nonneg hn0 (by linarith)) (by norm_num)
    linear_combination h8 - (ξ ^ 2 * n ^ 4 / 8) * h3

end CompleteGraph

section CompleteBipartite

variable {A B E : Type} [Fintype A] [Fintype B] [Fintype E] {G : Graph (A ⊕ B) E} {γ : ℕ} {J : E → E → ZMod 2}

omit [Fintype B] in
/-- In a complete bipartite graph the degrees in the second class are equal to the number of vertices in the first class. -/
theorem degree_complete_bipartite (hG : ∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft) (hc : ∀ a b, Adjacent G (Sum.inl a) (Sum.inr b)) (x : B) :
    degree G (Sum.inr x) = Fintype.card A := by
  rw [← card_fiber, Nat.card_eq_fintype_card]
  apply le_antisymm
  · have h1 : ∀ f : {f // dA G f = Sum.inr x}, ∃ i : A, dB G f.val = Sum.inl i := by
      rintro ⟨⟨e, s⟩, h⟩
      have h2 := hG e
      cases s <;> simp only [dA, dB, Bool.false_eq_true, ite_false, ite_true] at h ⊢ <;> rw [h] at h2 <;> simp at h2
      · exact Sum.isLeft_iff.mp h2
      · exact Sum.isLeft_iff.mp h2
    choose φ hφ using h1
    exact Fintype.card_le_of_injective φ fun f g h =>
      Subtype.ext (double_injective _ _ (f.property.trans g.property.symm) (by rw [hφ f, hφ g, h]))
  · have h1 : ∀ i : A, ∃ f : {f // dA G f = Sum.inr x}, dB G f.val = Sum.inl i := by
      intro i
      obtain ⟨e, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ := hc i x
      · exact ⟨⟨(e, false), by simp [dA, h3]⟩, by simp [dB, h2]⟩
      · exact ⟨⟨(e, true), by simp [dA, h2]⟩, by simp [dB, h3]⟩
    choose φ hφ using h1
    exact Fintype.card_le_of_injective φ fun i j h => Sum.inl_injective (by rw [← hφ i, ← hφ j, h])

/-- The matrix, the number of edges and the degrees of a complete bipartite graph in terms of the classes. -/
theorem exists_completeMatrix (hJ : IsCrossingMatrix G γ J) (hG : ∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft)
    (hc : ∀ a b, Adjacent G (Sum.inl a) (Sum.inr b)) :
    ∃ (a : E → A) (b : E → B), (∀ f g, a f = a g → b f = b g → f = g) ∧ TwoSidedMatrix γ a b J ∧ oddCard a b J = oddEntries G J ∧
      (∀ x, degB b x = Fintype.card A) ∧ (Fintype.card E : ℝ) = Fintype.card A * Fintype.card B := by
  obtain ⟨a, b, hab, h1, h2, h3, h4⟩ := exists_bipartiteMatrix hG hJ.form hJ.adjacent_left
  have h5 : ∀ x, degB b x = Fintype.card A := fun x => (h4 x).symm.trans (degree_complete_bipartite hG hc x)
  refine ⟨a, b, h1, ⟨h2, fun f g h6 h7 => hJ.adjacent _ _ h6 fun h' => ((hab.independent Sum.inl_injective Sum.inr_injective
    (fun _ _ => Sum.inl_ne_inr) f g).mp h').2 h7⟩, h3, h5, ?_⟩
  rw [← sum_degB (b := b), sum_congr rfl fun x _ => h5 x, sum_const, card_univ, smul_eq_mul]
  push_cast; ring

/-- **Complete bipartite graphs.** The parameters are `r = ξ * m₂` and `t = ξ * m₁`. -/
theorem bipartite_complete_bound (hJ : IsCrossingMatrix G γ J) (hG : ∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft)
    (hc : ∀ a b, Adjacent G (Sum.inl a) (Sum.inr b)) {m₁ m₂ ξ : ℝ} (hm₁ : m₁ = Fintype.card A) (hm₂ : m₂ = Fintype.card B)
    (hξ : ξ = 2 / (3 + √(4 * γ + 1))) :
    ξ ^ 2 * (1 - ξ) / 2 * (m₁ ^ 2 * m₂ ^ 2) - ξ * (1 - ξ) / 2 * (m₁ * m₂ ^ 2) - m₁ * (m₁ - 1) * m₂ / 4 ≤ (oddEntries G J : ℝ) / 2 := by
  obtain ⟨h1, h2, h3⟩ := ratio_spec hξ
  have h0 : (0 : ℝ) ≤ (oddEntries G J : ℝ) / 2 := by positivity
  have hm₁0 : 0 ≤ m₁ := by rw [hm₁]; exact Nat.cast_nonneg _
  have hm₂0 : 0 ≤ m₂ := by rw [hm₂]; exact Nat.cast_nonneg _
  rcases hm₂0.eq_or_lt with h4 | h4
  · rw [← h4]; simpa using h0
  rcases lt_or_ge (ξ * m₁) (1 / 2) with h5 | h5
  · -- the left-hand side is not positive
    refine le_trans ?_ h0
    have h6 : 0 ≤ m₁ * (m₁ - 1) := by
      rcases Nat.eq_zero_or_pos (Fintype.card A) with h7 | h7
      · rw [hm₁, h7]; simp
      · have h8 : (1 : ℝ) ≤ m₁ := by rw [hm₁]; exact_mod_cast h7
        exact mul_nonneg hm₁0 (by linarith)
    have h7 : 0 ≤ ξ * (1 - ξ) / 2 * (m₁ * m₂ ^ 2) * (1 - ξ * m₁) :=
      mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg h1.le (by linarith)) (by norm_num)) (by positivity)) (by linarith)
    have h8 : 0 ≤ m₁ * (m₁ - 1) * m₂ := mul_nonneg h6 hm₂0
    linear_combination h7 + h8 / 4
  · obtain ⟨a, b, -, -, -, -, h6⟩ := exists_completeMatrix hJ hG hc
    rw [← hm₁, ← hm₂] at h6
    have h7 := bipartite_parameter_bound hG hJ (r := ξ * m₂) (t := ξ * m₁) hm₁ hm₂ rfl (by positivity)
      (by linarith [mul_le_mul_of_nonneg_right h2 hm₂0]) h5
    rw [sum_congr rfl fun x _ => by rw [degree_complete_bipartite hG hc x], sum_const, card_univ, nsmul_eq_mul, h6, ← hm₁, ← hm₂] at h7
    refine le_trans (le_of_eq ?_) h7
    linear_combination -(ξ ^ 2 * (m₁ ^ 2 * m₂ ^ 2) / 2) * h3

end CompleteBipartite

end OddCrossing
