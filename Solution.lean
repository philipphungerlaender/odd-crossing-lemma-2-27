import OddCrossing

/-!
# A crossing lemma with constant 2/27 for the independent odd crossing number: the theorems of the paper

The statements are the ones in `Challenge.lean`, in the same order.
-/

open OAI.Paper170
open scoped BigOperators Classical

namespace OddCrossing

noncomputable section

/-- The independent odd crossing number is at most the crossing number. So all lower bounds below also hold for the crossing number. -/
theorem independentOddCrossingNumber_le {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) :
    independentOddCrossingNumber G ≤ ordinaryCrossingNumber G := by
  obtain ⟨D₀⟩ := OAI.Paper170.admissible_drawing_exists G
  obtain ⟨D, hD⟩ := OAI.Paper170Geometry.crossingCount_attainment D₀
  rw [← hD]
  exact (Nat.sInf_le (Set.mem_range_self D)).trans (independentOddCount_le D)

/-- **The crossing lemma with the constant `2 / 27`, for all graphs.** -/
theorem crossing_lemma {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) {n e : ℝ} (hn : n = Fintype.card V)
    (he : e = Fintype.card E) : 2 / 27 * (e ^ 3 / n ^ 2) * (1 - 16 * √(n / e)) ≤ independentOddCrossingNumber G := by
  obtain ⟨J, hJ, hw⟩ := exists_best_matrix G
  rw [← hw]
  exact graph_explicit_bound (Nat.zero_le 2) hJ hn he

/-- **The crossing lemma for bipartite graphs.** The classes have `m₁` and `m₂` vertices. The last factor contains the fourth root of
`max m₁ m₂ / e`. -/
theorem crossing_lemma_bipartite {A B E : Type} [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E)
    (hG : ∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft) {m₁ m₂ e : ℝ} (hm₁ : m₁ = Fintype.card A) (hm₂ : m₂ = Fintype.card B)
    (he : e = Fintype.card E) :
    1 / 27 * (e ^ 3 / (m₁ * m₂)) * (1 - 15 * √√(max m₁ m₂ / e)) ≤ independentOddCrossingNumber G := by
  obtain ⟨J, hJ, hw⟩ := exists_best_matrix G
  rw [← hw]
  exact bipartite_explicit_bound (Nat.zero_le 2) hG hJ hm₁ hm₂ he

/-- Every constant below `2 / 27` is possible for all graphs with sufficiently many edges, `e ≥ C * n`. -/
theorem crossing_lemma_constant {k : ℝ} (hk : k < 2 / 27) :
    ∃ C : ℝ, ∀ (V E : Type) [Fintype V] [Fintype E] (G : Graph V E) (n e : ℝ), n = Fintype.card V → e = Fintype.card E →
      C * n ≤ e → k * (e ^ 3 / n ^ 2) ≤ independentOddCrossingNumber G := by
  obtain ⟨C, hC⟩ := graph_constant_bound (Nat.zero_le 2) hk
  refine ⟨C, fun V E _ _ G n e hn he h => ?_⟩
  obtain ⟨J, hJ, hw⟩ := exists_best_matrix G
  rw [← hw]
  exact hC V E G J n e hJ hn he h

/-- Every constant below `1 / 27` is possible for all bipartite graphs with `e ≥ C * m₁` and `e ≥ C * m₂`. -/
theorem crossing_lemma_constant_bipartite {k : ℝ} (hk : k < 1 / 27) :
    ∃ C : ℝ, ∀ (A B E : Type) [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E) (m₁ m₂ e : ℝ),
      (∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft) → m₁ = Fintype.card A → m₂ = Fintype.card B → e = Fintype.card E →
        C * m₁ ≤ e → C * m₂ ≤ e → k * (e ^ 3 / (m₁ * m₂)) ≤ independentOddCrossingNumber G := by
  obtain ⟨C, hC⟩ := bipartite_constant_bound (Nat.zero_le 2) hk
  refine ⟨C, fun A B E _ _ _ G m₁ m₂ e hG hm₁ hm₂ he h1 h2 => ?_⟩
  obtain ⟨J, hJ, hw⟩ := exists_best_matrix G
  rw [← hw]
  exact hC A B E G J m₁ m₂ e hJ hG hm₁ hm₂ he h1 h2

/-- **A bound for all graphs in terms of the degrees, with a free parameter `s`.** -/
theorem parameter_bound {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) {n e s : ℝ} (hn : n = Fintype.card V)
    (he : e = Fintype.card E) (hs : 1 ≤ s) (hsn : s ≤ (n - 1) / 2) :
    2 * s ^ 2 * (e - 2 * s * n + 2 * s ^ 2) - s * (e - s * n) - 1 / 8 * ∑ v, (degree G v : ℝ) * (degree G v - 1) ≤
      independentOddCrossingNumber G := by
  obtain ⟨J, hJ, hw⟩ := exists_best_matrix G
  have h1 := graph_parameter_bound hJ hn he hs hsn
  rw [Nat.cast_zero, sub_zero, hw] at h1
  exact h1

/-- **A bound for bipartite graphs in terms of the degrees in the second class, with two free parameters `r` and `t`.** -/
theorem parameter_bound_bipartite {A B E : Type} [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E)
    (hG : ∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft) {m₁ m₂ e r t : ℝ} (hm₁ : m₁ = Fintype.card A) (hm₂ : m₂ = Fintype.card B)
    (he : e = Fintype.card E) (hr : 0 < r) (hrm : r ≤ m₂) (ht : 1 / 2 ≤ t) :
    r * t * (e - r * m₁ - t * m₂ + r * t) - r / 2 * (e - r * m₁) -
      1 / 4 * ∑ x : B, (degree G (Sum.inr x) : ℝ) * (degree G (Sum.inr x) - 1) ≤ independentOddCrossingNumber G := by
  obtain ⟨J, hJ, hw⟩ := exists_best_matrix G
  have h1 := bipartite_parameter_bound hG hJ hm₁ hm₂ he hr hrm ht
  rw [Nat.cast_zero, zero_div, sub_zero, one_mul, hw] at h1
  exact h1

/-- A bound for all graphs in terms of the degrees, without a parameter. -/
theorem degree_bound {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) {n e : ℝ} (hn : n = Fintype.card V)
    (he : e = Fintype.card E) :
    2 * e ^ 3 / (27 * n ^ 2) - 2 * e ^ 2 / (9 * n) - 1 / 8 * ∑ v, (degree G v : ℝ) * (degree G v - 1) ≤
      independentOddCrossingNumber G := by
  obtain ⟨J, hJ, hw⟩ := exists_best_matrix G
  rw [← hw]
  exact graph_degree_bound (Nat.zero_le 2) hJ hn he

/-- A bound for bipartite graphs in terms of the degrees in the second class, without a parameter. -/
theorem degree_bound_bipartite {A B E : Type} [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E)
    (hG : ∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft) {m₁ m₂ e : ℝ} (hm₁ : m₁ = Fintype.card A) (hm₂ : m₂ = Fintype.card B)
    (he : e = Fintype.card E) :
    e ^ 3 / (27 * (m₁ * m₂)) - e ^ 2 / (9 * m₁) -
      1 / 4 * ∑ x : B, (degree G (Sum.inr x) : ℝ) * (degree G (Sum.inr x) - 1) ≤ independentOddCrossingNumber G := by
  obtain ⟨J, hJ, hw⟩ := exists_best_matrix G
  rw [← hw]
  exact bipartite_degree_bound (Nat.zero_le 2) hG hJ hm₁ hm₂ he

/-- **Regular graphs.** -/
theorem regular_bound {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (d : ℕ) (hd : ∀ v, degree G v = d) {n e : ℝ}
    (hn : n = Fintype.card V) (he : e = Fintype.card E) :
    2 / 27 * (e ^ 3 / n ^ 2) * (1 - 39 / 4 * (n / e)) ≤ independentOddCrossingNumber G := by
  obtain ⟨J, hJ, hw⟩ := exists_best_matrix G
  rw [← hw]
  exact graph_regular_bound (Nat.zero_le 2) hJ d hd hn he

/-- **Regular bipartite graphs.** -/
theorem regular_bound_bipartite {A B E : Type} [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E)
    (hG : ∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft) (d : ℕ) (hd : ∀ v, degree G v = d) {n e : ℝ}
    (hn : n = Fintype.card (A ⊕ B)) (he : e = Fintype.card E) :
    4 / 27 * (e ^ 3 / n ^ 2) * (1 - 39 / 8 * (n / e)) ≤ independentOddCrossingNumber G := by
  obtain ⟨J, hJ, hw⟩ := exists_best_matrix G
  rw [← hw]
  exact bipartite_regular_bound (Nat.zero_le 2) hG hJ d hd hn he

/-- **The subspaces of a tournament are semistable up to a small error.** Let `K` be an infinite field of characteristic two, let `T`
be a tournament on `V`, and let `1 ≤ b < |V|`. Then for every `ε > 0` and all sufficiently large `n` there are different elements
`x (p, i)` of `K` such that the sum of the dimensions of `F ∩ E_S` for the `2 |V|` sets `S = N(q)` and `S = N[q]` is at most
`2 b dim F + ε n` for all subspaces `F`. -/
theorem tournament_semistable {K V : Type} [Field K] [Infinite K] [CharP K 2] [Fintype V] {T : V → V → Prop} (hT : IsTournament T)
    {b : ℕ} (hb : 1 ≤ b) (hbV : b < Fintype.card V) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∃ x : V × Fin n → K, Function.Injective x ∧
      ∀ F : Submodule K (polynomialVectors x (n * b) × ((V × Fin n → K) ⧸ polynomialVectors x (n * b))),
        ∑ q, ((Module.finrank K ↥(F ⊓ rowSpace (polynomialVectors x (n * b)) {p | p ≠ q ∧ T p q}) : ℝ) +
          Module.finrank K ↥(F ⊓ rowSpace (polynomialVectors x (n * b)) {p | p = q ∨ T p q})) ≤
            2 * b * Module.finrank K F + ε * n :=
  exists_semistable_points hT hb hbV hε

/-- **The main inequality for a matrix of a bipartite graph.** The matrix `J` satisfies the first condition for a crossing matrix of genus `γ`, and the
second condition for edges with a common endpoint in the first class. For `γ = 0` these are the conditions (J1) and (J2) in the paper. The numbers `r`
and `t` with `0 < r ≤ m₂` and `t ≥ 1 / 2` are arbitrary. -/
theorem matrix_pairs_bound {A B E : Type} [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E)
    (hG : ∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft) {γ : ℕ} {J : E → E → ZMod 2} (hJ : HasCrossingForm G γ J)
    (hA : ∀ e f, e ≠ f → ∀ v : A, (G.src e = Sum.inl v ∨ G.dst e = Sum.inl v) → (G.src f = Sum.inl v ∨ G.dst f = Sum.inl v) → J e f + J f e = 1)
    {m₁ m₂ e r t : ℝ} (hm₁ : m₁ = Fintype.card A) (hm₂ : m₂ = Fintype.card B) (he : e = Fintype.card E) (hr : 0 < r) (hrm : r ≤ m₂)
    (ht : 1 / 2 ≤ t) :
    (2 * t - 1) * r * (e - r * m₁) - 2 * t ^ 2 * r * (m₂ - (1 - γ / 2) * r) ≤
      oddEntries G J + 1 / 2 * ∑ x : B, (degree G (Sum.inr x) : ℝ) * (degree G (Sum.inr x) - 1) :=
  bipartite_matrix_bound hG hJ hA hm₁ hm₂ he hr hrm ht

/-- **The main inequality for a drawing of a bipartite graph.** The numbers `r` and `t` with `0 < r ≤ m₂` and `t ≥ 1 / 2` are arbitrary. -/
theorem pairs_bound {A B E : Type} [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E)
    (hG : ∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft) (D : AdmissibleDrawing G) {m₁ m₂ e r t : ℝ} (hm₁ : m₁ = Fintype.card A)
    (hm₂ : m₂ = Fintype.card B) (he : e = Fintype.card E) (hr : 0 < r) (hrm : r ≤ m₂)
    (ht : 1 / 2 ≤ t) :
    (2 * t - 1) * r * (e - r * m₁) - 2 * t ^ 2 * r * (m₂ - r) ≤
      2 * independentOddCount D + 1 / 2 * ∑ x : B, (degree G (Sum.inr x) : ℝ) * (degree G (Sum.inr x) - 1) := by
  obtain ⟨J, hJ, h⟩ := exists_crossingMatrix D
  have h1 := bipartite_matrix_bound hG hJ.form hJ.adjacent_left hm₁ hm₂ he hr hrm ht
  rw [Nat.cast_zero, zero_div, sub_zero, one_mul] at h1
  linarith [oddEntries_eq D h]

/-! ### Statements for other surfaces

Let `S` be a closed surface of Euler genus `γ`. By Lemma 23 in the paper, every drawing of `G` on `S` gives a crossing matrix `J` of genus `γ` for which
`oddEntries G J / 2` is the number of unordered pairs of independent edges that cross an odd number of times. So the following statements give lower
bounds for this number for all drawings of `G` on `S`. -/

/-- **The bound for all graphs with a free parameter `s`, for every genus.** -/
theorem surface_parameter_bound {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) {γ : ℕ} {J : E → E → ZMod 2}
    (hJ : IsCrossingMatrix G γ J) {n e s : ℝ} (hn : n = Fintype.card V) (he : e = Fintype.card E) (hs : 1 ≤ s) (hsn : s ≤ (n - 1) / 2) :
    2 * s ^ 2 * (e - 2 * s * n + (2 - γ) * s ^ 2) - s * (e - s * n) - 1 / 8 * ∑ v, (degree G v : ℝ) * (degree G v - 1) ≤
      (oddEntries G J : ℝ) / 2 :=
  graph_parameter_bound hJ hn he hs hsn

/-- **The bound for bipartite graphs with two free parameters `r` and `t`, for every genus.** -/
theorem surface_parameter_bound_bipartite {A B E : Type} [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E)
    (hG : ∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft) {γ : ℕ} {J : E → E → ZMod 2} (hJ : IsCrossingMatrix G γ J) {m₁ m₂ e r t : ℝ}
    (hm₁ : m₁ = Fintype.card A) (hm₂ : m₂ = Fintype.card B) (he : e = Fintype.card E) (hr : 0 < r) (hrm : r ≤ m₂) (ht : 1 / 2 ≤ t) :
    r * t * (e - r * m₁ - t * m₂ + (1 - γ / 2) * (r * t)) - r / 2 * (e - r * m₁) -
      1 / 4 * ∑ x : B, (degree G (Sum.inr x) : ℝ) * (degree G (Sum.inr x) - 1) ≤ (oddEntries G J : ℝ) / 2 :=
  bipartite_parameter_bound hG hJ hm₁ hm₂ he hr hrm ht

/-- **The crossing lemma with the constant `2 / 27` for all graphs on the projective plane, the torus and the Klein bottle.** These are the closed
surfaces of Euler genus one and two. -/
theorem surface_crossing_lemma {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) {γ : ℕ} (hγ : γ ≤ 2) {J : E → E → ZMod 2}
    (hJ : IsCrossingMatrix G γ J) {n e : ℝ} (hn : n = Fintype.card V) (he : e = Fintype.card E) :
    2 / 27 * (e ^ 3 / n ^ 2) * (1 - 16 * √(n / e)) ≤ (oddEntries G J : ℝ) / 2 :=
  graph_explicit_bound hγ hJ hn he

/-- **The crossing lemma for bipartite graphs on these surfaces.** -/
theorem surface_crossing_lemma_bipartite {A B E : Type} [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E)
    (hG : ∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft) {γ : ℕ} (hγ : γ ≤ 2) {J : E → E → ZMod 2} (hJ : IsCrossingMatrix G γ J) {m₁ m₂ e : ℝ}
    (hm₁ : m₁ = Fintype.card A) (hm₂ : m₂ = Fintype.card B) (he : e = Fintype.card E) :
    1 / 27 * (e ^ 3 / (m₁ * m₂)) * (1 - 15 * √√(max m₁ m₂ / e)) ≤ (oddEntries G J : ℝ) / 2 :=
  bipartite_explicit_bound hγ hG hJ hm₁ hm₂ he

/-- Every constant below `2 / 27` is possible for all graphs on these surfaces with sufficiently many edges, `e ≥ C * n`. -/
theorem surface_crossing_lemma_constant {γ : ℕ} (hγ : γ ≤ 2) {k : ℝ} (hk : k < 2 / 27) :
    ∃ C : ℝ, ∀ (V E : Type) [Fintype V] [Fintype E] (G : Graph V E) (J : E → E → ZMod 2) (n e : ℝ), IsCrossingMatrix G γ J →
      n = Fintype.card V → e = Fintype.card E → C * n ≤ e → k * (e ^ 3 / n ^ 2) ≤ (oddEntries G J : ℝ) / 2 :=
  graph_constant_bound hγ hk

/-- Every constant below `1 / 27` is possible for all bipartite graphs on these surfaces with `e ≥ C * m₁` and `e ≥ C * m₂`. -/
theorem surface_crossing_lemma_constant_bipartite {γ : ℕ} (hγ : γ ≤ 2) {k : ℝ} (hk : k < 1 / 27) :
    ∃ C : ℝ, ∀ (A B E : Type) [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E) (J : E → E → ZMod 2) (m₁ m₂ e : ℝ),
      IsCrossingMatrix G γ J → (∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft) → m₁ = Fintype.card A → m₂ = Fintype.card B →
        e = Fintype.card E → C * m₁ ≤ e → C * m₂ ≤ e → k * (e ^ 3 / (m₁ * m₂)) ≤ (oddEntries G J : ℝ) / 2 :=
  bipartite_constant_bound hγ hk

/-- A bound for all graphs on these surfaces in terms of the degrees, without a parameter. -/
theorem surface_degree_bound {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) {γ : ℕ} (hγ : γ ≤ 2) {J : E → E → ZMod 2}
    (hJ : IsCrossingMatrix G γ J) {n e : ℝ} (hn : n = Fintype.card V) (he : e = Fintype.card E) :
    2 * e ^ 3 / (27 * n ^ 2) - 2 * e ^ 2 / (9 * n) - 1 / 8 * ∑ v, (degree G v : ℝ) * (degree G v - 1) ≤ (oddEntries G J : ℝ) / 2 :=
  graph_degree_bound hγ hJ hn he

/-- A bound for bipartite graphs on these surfaces in terms of the degrees in the second class, without a parameter. -/
theorem surface_degree_bound_bipartite {A B E : Type} [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E)
    (hG : ∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft) {γ : ℕ} (hγ : γ ≤ 2) {J : E → E → ZMod 2} (hJ : IsCrossingMatrix G γ J) {m₁ m₂ e : ℝ}
    (hm₁ : m₁ = Fintype.card A) (hm₂ : m₂ = Fintype.card B) (he : e = Fintype.card E) :
    e ^ 3 / (27 * (m₁ * m₂)) - e ^ 2 / (9 * m₁) - 1 / 4 * ∑ x : B, (degree G (Sum.inr x) : ℝ) * (degree G (Sum.inr x) - 1) ≤
      (oddEntries G J : ℝ) / 2 :=
  bipartite_degree_bound hγ hG hJ hm₁ hm₂ he

/-- **Regular graphs on these surfaces.** -/
theorem surface_regular_bound {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) {γ : ℕ} (hγ : γ ≤ 2) {J : E → E → ZMod 2}
    (hJ : IsCrossingMatrix G γ J) (d : ℕ) (hd : ∀ v, degree G v = d) {n e : ℝ} (hn : n = Fintype.card V) (he : e = Fintype.card E) :
    2 / 27 * (e ^ 3 / n ^ 2) * (1 - 39 / 4 * (n / e)) ≤ (oddEntries G J : ℝ) / 2 :=
  graph_regular_bound hγ hJ d hd hn he

/-- **Regular bipartite graphs on these surfaces.** -/
theorem surface_regular_bound_bipartite {A B E : Type} [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E)
    (hG : ∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft) {γ : ℕ} (hγ : γ ≤ 2) {J : E → E → ZMod 2} (hJ : IsCrossingMatrix G γ J) (d : ℕ)
    (hd : ∀ v, degree G v = d) {n e : ℝ} (hn : n = Fintype.card (A ⊕ B)) (he : e = Fintype.card E) :
    4 / 27 * (e ^ 3 / n ^ 2) * (1 - 39 / 8 * (n / e)) ≤ (oddEntries G J : ℝ) / 2 :=
  bipartite_regular_bound hγ hG hJ d hd hn he

/-- **A crossing lemma with an explicit constant for every closed surface** except the sphere. -/
theorem surface_bound_every_genus {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) {γ : ℕ} (hγ : 1 ≤ γ) {J : E → E → ZMod 2}
    (hJ : IsCrossingMatrix G γ J) {n e : ℝ} (hn : n = Fintype.card V) (he : e = Fintype.card E) (hen : 100 * (γ + 1) ^ 2 * n ≤ e) :
    3 / (64 * (γ + 1) ^ 2) * (e ^ 3 / n ^ 2) ≤ (oddEntries G J : ℝ) / 2 :=
  graph_small_constant hγ hJ hn he hen

/-- **Every constant below `2 / 27` is possible on every closed surface,** for all graphs with at least `C * n` and at most `δ * n ^ 2` edges. The
numbers `C` and `δ` depend only on `γ` and `k`. -/
theorem surface_constant_every_genus (γ : ℕ) {k : ℝ} (hk : k < 2 / 27) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ (V E : Type) [Fintype V] [Fintype E] (G : Graph V E) (J : E → E → ZMod 2) (n e : ℝ), IsCrossingMatrix G γ J →
      n = Fintype.card V → e = Fintype.card E → C * n ≤ e → e ≤ δ * n ^ 2 → k * (e ^ 3 / n ^ 2) ≤ (oddEntries G J : ℝ) / 2 :=
  graph_constant_every_genus γ hk

/-- **Complete graphs, for every genus.** For the plane we have `ξ = 1 / 2`, for the projective plane `ξ = (3 - √5) / 2`, and for the torus and the
Klein bottle `ξ = 1 / 3`. -/
theorem surface_complete_graph {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (hG : ∀ u v, u ≠ v → Adjacent G u v) {γ : ℕ}
    {J : E → E → ZMod 2} (hJ : IsCrossingMatrix G γ J) {n ξ : ℝ} (hn : n = Fintype.card V) (hξ : ξ = 2 / (3 + √(4 * γ + 1))) :
    ξ ^ 2 * (1 - ξ) / 8 * n ^ 4 - (1 + 2 * ξ) / 8 * n ^ 3 ≤ (oddEntries G J : ℝ) / 2 := by
  rw [add_comm 1 (2 * ξ)]
  exact graph_complete_bound hJ hG hn hξ

/-- **Complete bipartite graphs, for every genus.** -/
theorem surface_complete_bipartite {A B E : Type} [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E)
    (hG : ∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft) (hc : ∀ a b, Adjacent G (Sum.inl a) (Sum.inr b)) {γ : ℕ} {J : E → E → ZMod 2}
    (hJ : IsCrossingMatrix G γ J) {m₁ m₂ ξ : ℝ} (hm₁ : m₁ = Fintype.card A) (hm₂ : m₂ = Fintype.card B) (hξ : ξ = 2 / (3 + √(4 * γ + 1))) :
    ξ ^ 2 * (1 - ξ) / 2 * (m₁ ^ 2 * m₂ ^ 2) - ξ * (1 - ξ) / 2 * (m₁ * m₂ ^ 2) - m₁ * (m₁ - 1) * m₂ / 4 ≤ (oddEntries G J : ℝ) / 2 :=
  bipartite_complete_bound hJ hG hc hm₁ hm₂ hξ

/-- **Complete bipartite graphs with a small class, for every genus.** -/
theorem surface_complete_bipartite_small {A B E : Type} [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E)
    (hG : ∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft) (hc : ∀ a b, Adjacent G (Sum.inl a) (Sum.inr b)) {γ : ℕ} {J : E → E → ZMod 2}
    (hJ : IsCrossingMatrix G γ J) {m n : ℝ} (hm : m = Fintype.card A) (hn : n = Fintype.card B) (h3 : 3 ≤ m) :
    (m - 2) ^ 2 * n ^ 2 / (4 * (m - 2 + γ)) - (m - 1) * (m - 2) * n / 4 ≤ (oddEntries G J : ℝ) / 2 :=
  complete_bipartite_small hJ hG hc hm hn (by linarith)

end

end OddCrossing
