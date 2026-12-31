import OddCrossing.Graphs.BipartiteMatrix
import OddCrossing.Drawing.Matrix

/-! The bounds for bipartite graphs, for all crossing matrices. -/

set_option linter.unusedSectionVars false

noncomputable section
open Finset Module OAI OAI.Paper170 OAI.Paper170Geometry
open scoped Classical BigOperators

namespace OddCrossing

variable {A B E : Type} [Fintype A] [Fintype B] [Fintype E] {G : Graph (A ⊕ B) E} {γ : ℕ} {J : E → E → ZMod 2}

/-- The number of pairs with a common endpoint in the second class in terms of the degrees. -/
theorem adjCard_eq {a : E → A} {b : E → B} (hinj : ∀ f g, a f = a g → b f = b g → f = g) :
    (adjCard a b : ℝ) = ∑ x, (degB b x : ℝ) * ((degB b x : ℝ) - 1) := by
  have h1 : (adjCard a b : ℝ) = ∑ f, ∑ g, ((if b g = b f then (1 : ℝ) else 0) - if g = f then 1 else 0) := by
    unfold adjCard
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, Fintype.sum_prod_type]
    push_cast
    apply sum_congr rfl; intro f _
    apply sum_congr rfl; intro g _
    by_cases h2 : g = f
    · subst h2; simp
    · by_cases h3 : b g = b f
      · have h4 : a f ≠ a g := fun h => h2 (hinj _ _ h.symm h3)
        simp [h2, h3, h4]
      · have h4 : ¬b f = b g := fun h => h3 h.symm
        simp [h2, h3, h4]
  have h2 : ∀ f, (∑ g, ((if b g = b f then (1 : ℝ) else 0) - if g = f then 1 else 0)) = (degB b (b f) : ℝ) - 1 := by
    intro f
    rw [sum_sub_distrib]
    unfold degB
    rw [card_filter]; push_cast; simp
  rw [h1, sum_congr rfl fun f _ => h2 f]
  have h3 : ∀ f, (degB b (b f) : ℝ) - 1 = ∑ x, if b f = x then ((degB b x : ℝ) - 1) else 0 := by intro f; simp
  rw [sum_congr rfl fun f _ => h3 f, sum_comm]
  apply sum_congr rfl; intro x _
  rw [← sum_filter, sum_const, nsmul_eq_mul]; rfl

/-- A matrix for a bipartite graph in terms of the classes. The second condition is only used for edges with a common endpoint in the first class. -/
theorem exists_bipartiteMatrix (hG : ∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft) (hJ : HasCrossingForm G γ J)
    (hA : ∀ e f, e ≠ f → ∀ v : A, (G.src e = Sum.inl v ∨ G.dst e = Sum.inl v) → (G.src f = Sum.inl v ∨ G.dst f = Sum.inl v) → J e f + J f e = 1) :
    ∃ (a : E → A) (b : E → B), Ends G Sum.inl Sum.inr id a b ∧ (∀ f g, a f = a g → b f = b g → f = g) ∧ BipartiteCrossingMatrix γ a b J ∧
      oddCard a b J = oddEntries G J ∧ ∀ x, degree G (Sum.inr x) = degB b x := by
  obtain ⟨a, b, hab⟩ := exists_ends G hG
  have h1 : ∀ e, G.src e = Sum.inl (a e) ∨ G.dst e = Sum.inl (a e) := fun e => (hab e).imp (fun h => h.1) fun h => h.2
  refine ⟨a, b, hab, hab.injective, ⟨form_of_ends hab hJ, fun e f h2 h3 => hA e f h2 (a e) (h1 e) (h3 ▸ h1 f)⟩, oddCard_ends hab J, fun x => ?_⟩
  unfold degB OddCrossing.degree
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, ← Fintype.card_subtype]
  apply Fintype.card_congr
  apply Equiv.subtypeEquivRight
  intro e
  rcases hab e with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [id] at h1 h2 <;> simp [h1, h2]

/-- In a crossing matrix the second condition holds for the common endpoints in the first class. -/
theorem IsCrossingMatrix.adjacent_left (hJ : IsCrossingMatrix G γ J) (e f : E) (h : e ≠ f) (v : A) (he : G.src e = Sum.inl v ∨ G.dst e = Sum.inl v)
    (hf : G.src f = Sum.inl v ∨ G.dst f = Sum.inl v) : J e f + J f e = 1 := by
  refine hJ.adjacent e f h fun h' => ?_
  rcases he with h1 | h1 <;> rcases hf with h2 | h2
  · exact h'.1 (h1.trans h2.symm)
  · exact h'.2.1 (h1.trans h2.symm)
  · exact h'.2.2.1 (h1.trans h2.symm)
  · exact h'.2.2.2 (h1.trans h2.symm)

/-- A crossing matrix of a bipartite graph in terms of the classes. -/
theorem exists_twoSidedMatrix (hG : ∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft) (hJ : IsCrossingMatrix G γ J) :
    ∃ (a : E → A) (b : E → B), (∀ f g, a f = a g → b f = b g → f = g) ∧ TwoSidedMatrix γ a b J ∧
      oddCard a b J = oddEntries G J ∧ ∀ x, degree G (Sum.inr x) = degB b x := by
  obtain ⟨a, b, hab, h1, h2, h3, h4⟩ := exists_bipartiteMatrix hG hJ.form hJ.adjacent_left
  exact ⟨a, b, h1, ⟨h2, fun f g h5 h6 => hJ.adjacent _ _ h5 fun h' => ((hab.independent Sum.inl_injective Sum.inr_injective
    (fun _ _ => Sum.inl_ne_inr) f g).mp h').2 h6⟩, h3, h4⟩

/-- **The main inequality for a matrix of a bipartite graph,** for every genus. -/
theorem bipartite_matrix_bound (hG : ∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft) (hJ : HasCrossingForm G γ J)
    (hA : ∀ e f, e ≠ f → ∀ v : A, (G.src e = Sum.inl v ∨ G.dst e = Sum.inl v) → (G.src f = Sum.inl v ∨ G.dst f = Sum.inl v) → J e f + J f e = 1)
    {m₁ m₂ e r t : ℝ} (hm₁ : m₁ = Fintype.card A) (hm₂ : m₂ = Fintype.card B) (he : e = Fintype.card E) (hr : 0 < r) (hrm : r ≤ m₂)
    (ht : 1 / 2 ≤ t) :
    (2 * t - 1) * r * (e - r * m₁) - 2 * t ^ 2 * r * (m₂ - (1 - γ / 2) * r) ≤
      oddEntries G J + 1 / 2 * ∑ x : B, (degree G (Sum.inr x) : ℝ) * (degree G (Sum.inr x) - 1) := by
  obtain ⟨a, b, -, hinj, hJ', h1, h2⟩ := exists_bipartiteMatrix hG hJ hA
  have h3 := real_bound hinj hJ' hr (hrm.trans hm₂.le) ht
  rw [h1, adjCard_eq hinj, ← hm₁, ← hm₂, ← he] at h3
  simp only [h2]
  linarith

/-- **The bound for bipartite graphs with two free parameters,** for every genus. -/
theorem bipartite_parameter_bound (hG : ∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft) (hJ : IsCrossingMatrix G γ J)
    {m₁ m₂ e r t : ℝ} (hm₁ : m₁ = Fintype.card A) (hm₂ : m₂ = Fintype.card B) (he : e = Fintype.card E) (hr : 0 < r) (hrm : r ≤ m₂)
    (ht : 1 / 2 ≤ t) :
    r * t * (e - r * m₁ - t * m₂ + (1 - γ / 2) * (r * t)) - r / 2 * (e - r * m₁) -
      1 / 4 * ∑ x : B, (degree G (Sum.inr x) : ℝ) * (degree G (Sum.inr x) - 1) ≤ (oddEntries G J : ℝ) / 2 := by
  have h1 := bipartite_matrix_bound hG hJ.form hJ.adjacent_left hm₁ hm₂ he hr hrm ht
  linarith

/-- The bound in terms of the degrees in the second class. -/
theorem bipartite_degree_bound (hγ : γ ≤ 2) (hG : ∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft)
    (hJ : IsCrossingMatrix G γ J) {m₁ m₂ e : ℝ} (hm₁ : m₁ = Fintype.card A) (hm₂ : m₂ = Fintype.card B)
    (he : e = Fintype.card E) :
    e ^ 3 / (27 * (m₁ * m₂)) - e ^ 2 / (9 * m₁) -
      1 / 4 * ∑ x : B, (degree G (Sum.inr x) : ℝ) * ((degree G (Sum.inr x) : ℝ) - 1) ≤ (oddEntries G J : ℝ) / 2 := by
  obtain ⟨a, b, hinj, hJ', h1, h2⟩ := exists_twoSidedMatrix hG hJ
  have h3 := adjCard_eq hinj
  simp only [h2]
  rw [← h3]
  have h0 : (0 : ℝ) ≤ (oddEntries G J : ℝ) / 2 := by positivity
  have h0' : (0 : ℝ) ≤ adjCard a b := Nat.cast_nonneg _
  have he0 : 0 ≤ e := by rw [he]; exact Nat.cast_nonneg _
  have hm₁0 : 0 ≤ m₁ := by rw [hm₁]; exact Nat.cast_nonneg _
  have hm₂0 : 0 ≤ m₂ := by rw [hm₂]; exact Nat.cast_nonneg _
  rcases hm₁0.eq_or_lt with h5 | h5
  · rw [← h5]; simp only [zero_mul, mul_zero, div_zero]; linarith
  rcases hm₂0.eq_or_lt with h6 | h6
  · rw [← h6]; simp only [mul_zero, div_zero]
    have : 0 ≤ e ^ 2 / (9 * m₁) := by positivity
    linarith
  have h7 := bipartite_bound hγ hinj hJ' hm₁ hm₂ he h5 h6
  rw [h1] at h7
  have h8 : 2 * e ^ 3 / (27 * (m₁ * m₂)) = 2 * (e ^ 3 / (27 * (m₁ * m₂))) := by ring
  have h9 : 2 * e ^ 2 / (9 * m₁) = 2 * (e ^ 2 / (9 * m₁)) := by ring
  rw [h8, h9] at h7
  linarith

/-- The bipartite crossing lemma with an explicit error term. -/
theorem bipartite_explicit_bound (hγ : γ ≤ 2) (hG : ∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft)
    (hJ : IsCrossingMatrix G γ J) {m₁ m₂ e : ℝ} (hm₁ : m₁ = Fintype.card A) (hm₂ : m₂ = Fintype.card B)
    (he : e = Fintype.card E) :
    1 / 27 * (e ^ 3 / (m₁ * m₂)) * (1 - 15 * √√(max m₁ m₂ / e)) ≤ (oddEntries G J : ℝ) / 2 := by
  have h0 : (0 : ℝ) ≤ (oddEntries G J : ℝ) / 2 := by positivity
  have he0 : 0 ≤ e := by rw [he]; exact Nat.cast_nonneg _
  have hm₁0 : 0 ≤ m₁ := by rw [hm₁]; exact Nat.cast_nonneg _
  have hm₂0 : 0 ≤ m₂ := by rw [hm₂]; exact Nat.cast_nonneg _
  rcases hm₁0.eq_or_lt with h5 | h5
  · rw [← h5]; simpa using h0
  rcases hm₂0.eq_or_lt with h6 | h6
  · rw [← h6]; simpa using h0
  rcases he0.eq_or_lt with h7 | h7
  · rw [← h7]; simpa using h0
  obtain ⟨m, hm⟩ : ∃ m, m = max m₁ m₂ := ⟨_, rfl⟩
  have hmm₁ : m₁ ≤ m := by rw [hm]; exact le_max_left _ _
  have hmm₂ : m₂ ≤ m := by rw [hm]; exact le_max_right _ _
  have hm0 : 0 < m := lt_of_lt_of_le h5 hmm₁
  rw [← hm]
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 15 * √√(m / e) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδ]
    have := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity : 0 < m / e))
    positivity
  have hδ4 : δ ^ 4 * e = 50625 * m := by
    have h8 : √√(m / e) ^ 4 = m / e := by
      calc √√(m / e) ^ 4 = (√√(m / e) ^ 2) ^ 2 := by ring
        _ = √(m / e) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
        _ = m / e := Real.sq_sqrt (by positivity)
    rw [hδ, mul_pow, h8]; field_simp; norm_num
  rw [← hδ]
  by_cases h8 : δ ≤ 1
  · obtain ⟨a, b, hinj, hJ', h1, h2⟩ := exists_twoSidedMatrix hG hJ
    have h9 := bipartite_explicit_aux hγ hδ0 h8 _ A B E a b J hinj hJ' rfl
      (by rw [hm₁] at h5; exact_mod_cast h5) (by rw [hm₂] at h6; exact_mod_cast h6) (by rw [he] at h7; exact_mod_cast h7)
      (by rw [← hm₁, ← he, hδ4]; linarith) (by rw [← hm₂, ← he, hδ4]; linarith)
    rw [h1, ← hm₁, ← hm₂, ← he] at h9
    have h10 : 1 / 27 * (e ^ 3 / (m₁ * m₂)) * (1 - δ) = (1 - δ) * (2 * e ^ 3 / (27 * (m₁ * m₂))) / 2 := by
      field_simp
    rw [h10]; linarith
  · push Not at h8
    refine le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) h0

/-- Every constant below `1 / 27` is possible for bipartite graphs. -/
theorem bipartite_constant_bound (hγ : γ ≤ 2) {k : ℝ} (hk : k < 1 / 27) :
    ∃ C : ℝ, ∀ (A B E : Type) [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E) (J : E → E → ZMod 2) (m₁ m₂ e : ℝ),
      IsCrossingMatrix G γ J → (∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft) → m₁ = Fintype.card A → m₂ = Fintype.card B →
        e = Fintype.card E → C * m₁ ≤ e → C * m₂ ≤ e → k * (e ^ 3 / (m₁ * m₂)) ≤ (oddEntries G J : ℝ) / 2 := by
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 1 - 27 * k := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  refine ⟨(15 / δ) ^ 4, fun A B E _ _ _ G J m₁ m₂ e hJ hG hm₁ hm₂ he h1 h2 => (le_trans ?_ (bipartite_explicit_bound hγ hG hJ hm₁ hm₂ he))⟩
  have he0 : 0 ≤ e := by rw [he]; exact Nat.cast_nonneg _
  have hm₁0 : 0 ≤ m₁ := by rw [hm₁]; exact Nat.cast_nonneg _
  have hm₂0 : 0 ≤ m₂ := by rw [hm₂]; exact Nat.cast_nonneg _
  have h3 : (15 / δ) ^ 4 * max m₁ m₂ ≤ e := by
    rcases le_total m₁ m₂ with h4 | h4
    · rw [max_eq_right h4]; exact h2
    · rw [max_eq_left h4]; exact h1
  generalize max m₁ m₂ = m at h3 ⊢
  have h4 : √√(m / e) ≤ δ / 15 := by
    rw [Real.sqrt_le_left (by positivity), Real.sqrt_le_left (by positivity)]
    rcases he0.eq_or_lt with h5 | h5
    · rw [← h5, div_zero]; positivity
    · rw [div_le_iff₀ h5]
      have h6 : ((δ / 15) ^ 2) ^ 2 * ((15 / δ) ^ 4 * m) ≤ ((δ / 15) ^ 2) ^ 2 * e := mul_le_mul_of_nonneg_left h3 (by positivity)
      have h7 : ((δ / 15) ^ 2) ^ 2 * ((15 / δ) ^ 4 * m) = m := by field_simp
      linarith
  have h5 : k ≤ 1 / 27 * (1 - 15 * √√(m / e)) := by rw [hδ] at h4; linarith
  calc k * (e ^ 3 / (m₁ * m₂)) ≤ 1 / 27 * (1 - 15 * √√(m / e)) * (e ^ 3 / (m₁ * m₂)) :=
        mul_le_mul_of_nonneg_right h5 (by positivity)
    _ = _ := by ring

/-- Regular bipartite graphs. Both classes have the same number of vertices. -/
theorem bipartite_regular_bound (hγ : γ ≤ 2) (hG : ∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft)
    (hJ : IsCrossingMatrix G γ J) (d : ℕ)
    (hd : ∀ v, degree G v = d) {n e : ℝ} (hn : n = Fintype.card (A ⊕ B)) (he : e = Fintype.card E) :
    4 / 27 * (e ^ 3 / n ^ 2) * (1 - 39 / 8 * (n / e)) ≤ (oddEntries G J : ℝ) / 2 := by
  have h0 : (0 : ℝ) ≤ (oddEntries G J : ℝ) / 2 := by positivity
  rcases (by rw [he]; exact Nat.cast_nonneg _ : 0 ≤ e).eq_or_lt with he0 | he0
  · rw [← he0]; simpa using h0
  obtain ⟨m₁, hm₁⟩ : ∃ m₁ : ℝ, m₁ = Fintype.card A := ⟨_, rfl⟩
  obtain ⟨m₂, hm₂⟩ : ∃ m₂ : ℝ, m₂ = Fintype.card B := ⟨_, rfl⟩
  have hn' : n = m₁ + m₂ := by rw [hn, hm₁, hm₂, Fintype.card_sum]; push_cast; rfl
  -- both classes meet all edges
  have h2 : m₂ * d = e := by
    obtain ⟨a, b, -, -, -, h3⟩ := exists_twoSidedMatrix hG hJ
    have h4 := sum_degB (b := b)
    rw [sum_congr rfl fun x _ => ((h3 x).symm.trans (hd _)), sum_const, card_univ, smul_eq_mul] at h4
    rw [hm₂, he]; exact_mod_cast h4
  have h1 : m₁ * d = e := by
    have h3 := sum_degree G
    rw [sum_congr rfl fun v _ => hd v, sum_const, card_univ, smul_eq_mul, Fintype.card_sum] at h3
    have h4 : (m₁ + m₂) * d = 2 * e := by rw [hm₁, hm₂, he]; exact_mod_cast h3
    linarith
  have hd0 : (0 : ℝ) < d := by
    rcases (Nat.cast_nonneg d : (0 : ℝ) ≤ d).eq_or_lt with h3 | h3
    · rw [← h3, mul_zero] at h2; exact absurd h2.symm he0.ne'
    · exact h3
  have h3 : m₁ = m₂ := mul_right_cancel₀ hd0.ne' (h1.trans h2.symm)
  subst h3
  have hm0 : 0 < m₁ := by
    by_contra h4
    have h5 : m₁ * d ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h4) hd0.le
    linarith
  have h4 := bipartite_degree_bound hγ hG hJ hm₁ hm₂ he
  have h5 : ∑ x : B, (degree G (Sum.inr x) : ℝ) * ((degree G (Sum.inr x) : ℝ) - 1) = m₁ * d * (d - 1) := by
    rw [sum_congr rfl fun v _ => by rw [hd _], sum_const, card_univ, nsmul_eq_mul, hm₂]; ring
  have h6 : (d : ℝ) = e / m₁ := by field_simp; linarith
  rw [h5, h1, h6] at h4
  refine le_trans ?_ h4
  have h7 : e ^ 3 / (27 * (m₁ * m₁)) - e ^ 2 / (9 * m₁) - 1 / 4 * (e * (e / m₁ - 1)) =
      4 / 27 * (e ^ 3 / n ^ 2) * (1 - 39 / 8 * (n / e)) + e / 4 := by rw [hn']; field_simp; ring
  rw [h7]; linarith

end OddCrossing
