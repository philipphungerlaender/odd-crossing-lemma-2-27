import OddCrossing.Pairs.RealBound

/-! The crossing lemma for all bipartite graphs with an explicit error term, from the main inequality for the matrix of a
drawing. -/

set_option linter.unusedSectionVars false

noncomputable section
open Finset Module OAI OAI.Paper170 OAI.Paper170Geometry
open scoped Classical BigOperators

namespace OddCrossing

section Restrict

variable {A B E : Type} {a : E → A} {b : E → B} {J : E → E → ZMod 2} {γ : ℕ}

/-- The conditions for the matrix of a bipartite graph at the vertices of both classes. -/
structure TwoSidedMatrix (γ : ℕ) (a : E → A) (b : E → B) (J : E → E → ZMod 2) : Prop where
  matrix : BipartiteCrossingMatrix γ a b J
  adj' : ∀ f g, f ≠ g → b f = b g → J f g + J g f = 1

theorem TwoSidedMatrix.swap (h : TwoSidedMatrix γ a b J) : TwoSidedMatrix γ b a J := by
  obtain ⟨wA, wB, eA, eB, y, z, h1⟩ := h.matrix.form
  exact ⟨⟨⟨wB, wA, eB, eA, y, z, fun f g => by rw [h1]; ring⟩, h.adj'⟩, h.matrix.adj⟩

theorem TwoSidedMatrix.comap {A' B' E' : Type} (h : TwoSidedMatrix γ a b J) {a' : E' → A'} {b' : E' → B'} (α : A' → A) (β : B' → B)
    (η : E' → E) (hη : Function.Injective η)
    (ha : ∀ e, a (η e) = α (a' e)) (hb : ∀ e, b (η e) = β (b' e)) : TwoSidedMatrix γ a' b' fun f g => J (η f) (η g) :=
  ⟨h.matrix.comap α β η hη ha hb, fun f g h1 h2 => h.adj' _ _ (hη.ne h1) (by rw [hb, hb, h2])⟩

/-- The edges with the first endpoint in `P` and the second endpoint in `Q`. -/
abbrev Sub (a : E → A) (b : E → B) (P : Finset A) (Q : Finset B) : Type := {f // a f ∈ P ∧ b f ∈ Q}

def subA (a : E → A) (b : E → B) (P : Finset A) (Q : Finset B) (f : Sub a b P Q) : {x // x ∈ P} := ⟨a f.val, f.property.1⟩

def subB (a : E → A) (b : E → B) (P : Finset A) (Q : Finset B) (f : Sub a b P Q) : {x // x ∈ Q} := ⟨b f.val, f.property.2⟩

theorem TwoSidedMatrix.sub (h : TwoSidedMatrix γ a b J) (P : Finset A) (Q : Finset B) :
    TwoSidedMatrix γ (subA a b P Q) (subB a b P Q) fun f g => J f.val g.val :=
  h.comap Subtype.val Subtype.val Subtype.val Subtype.val_injective
    (fun _ => rfl) fun _ => rfl

theorem sub_inj (hinj : ∀ f g, a f = a g → b f = b g → f = g) (P : Finset A) (Q : Finset B) (f g : Sub a b P Q)
    (h1 : subA a b P Q f = subA a b P Q g) (h2 : subB a b P Q f = subB a b P Q g) : f = g :=
  Subtype.ext (hinj _ _ (congrArg Subtype.val h1) (congrArg Subtype.val h2))

variable [Fintype A] [Fintype B] [Fintype E]

theorem oddCard_sub_le (P : Finset A) (Q : Finset B) :
    oddCard (subA a b P Q) (subB a b P Q) (fun f g => J f.val g.val) ≤ oddCard a b J := by
  apply Nat.card_le_card_of_injective (fun fg => ⟨(fg.val.1.val, fg.val.2.val), fun h => fg.property.1 (Subtype.ext h),
    fun h => fg.property.2.1 (Subtype.ext h), fg.property.2.2⟩)
  intro x y h
  have h1 := Prod.mk.inj (congrArg Subtype.val h)
  exact Subtype.ext (Prod.ext (Subtype.ext h1.1) (Subtype.ext h1.2))

omit [Fintype A] [Fintype B] in
theorem oddCard_swap : oddCard b a J = oddCard a b J :=
  Nat.card_congr (Equiv.subtypeEquivRight fun _ => ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩)

/-- The number of the edges at a vertex of the second class. -/
def degB (b : E → B) (x : B) : ℕ := #{f | b f = x}

omit [Fintype A] in
theorem sum_degB : ∑ x, degB b x = Fintype.card E := by
  unfold degB
  rw [← card_eq_sum_card_fiberwise (f := b) (t := univ) (fun _ _ => mem_univ _), card_univ]

omit [Fintype A] [Fintype B] in
/-- The error term if all degrees in the second class are at most `Δ`. -/
theorem adjCard_le {Δ : ℝ} (hΔ : ∀ x, (degB b x : ℝ) ≤ Δ) : (adjCard a b : ℝ) ≤ Δ * Fintype.card E := by
  have h1 : adjCard a b ≤ ∑ f, degB b (b f) := by
    unfold adjCard degB
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, Fintype.sum_prod_type]
    apply sum_le_sum; intro f _
    rw [card_filter]
    apply sum_le_sum; intro g _
    by_cases h : b f = b g
    · rw [ite_eq_left h.symm]; split_ifs <;> simp
    · rw [ite_eq_right fun h' => h h'.2]; exact Nat.zero_le _
  calc (adjCard a b : ℝ) ≤ ∑ f, (degB b (b f) : ℝ) := by exact_mod_cast h1
    _ ≤ ∑ _f : E, Δ := sum_le_sum fun f _ => hΔ _
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]

omit [Fintype A] [Fintype B] in
theorem degB_sub_le (P : Finset A) (Q : Finset B) (x : {x // x ∈ Q}) : degB (subB a b P Q) x ≤ degB b x.val := by
  unfold degB
  apply card_le_card_of_injOn Subtype.val
  · intro f hf
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hf ⊢
    exact congrArg Subtype.val hf
  · exact Subtype.val_injective.injOn

omit [Fintype A] in
/-- The number of vertices of large degree. -/
theorem card_large_le {Δ : ℝ} {U : Finset B} (hU : ∀ x ∈ U, Δ ≤ degB b x) : #U * Δ ≤ Fintype.card E := by
  calc (#U : ℝ) * Δ = ∑ _x ∈ U, Δ := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ U, (degB b x : ℝ) := sum_le_sum hU
    _ ≤ ∑ x, (degB b x : ℝ) := sum_le_sum_of_subset_of_nonneg (subset_univ U) fun x _ _ => Nat.cast_nonneg _
    _ = _ := by exact_mod_cast sum_degB (b := b)

/-- The inequality with the best parameters. -/
theorem bipartite_bound (hγ : γ ≤ 2) (hinj : ∀ f g, a f = a g → b f = b g → f = g) (hJ : TwoSidedMatrix γ a b J)
    {m₁ m₂ e : ℝ} (h1 : m₁ = Fintype.card A) (h2 : m₂ = Fintype.card B) (he : e = Fintype.card E) (hm₁ : 0 < m₁)
    (hm₂ : 0 < m₂) : 2 * e ^ 3 / (27 * (m₁ * m₂)) - 2 * e ^ 2 / (9 * m₁) - (adjCard a b : ℝ) / 2 ≤ oddCard a b J := by
  have he0 : 0 ≤ e := by rw [he]; exact Nat.cast_nonneg _
  have h0 : (0 : ℝ) ≤ oddCard a b J := Nat.cast_nonneg _
  have h0' : (0 : ℝ) ≤ adjCard a b := Nat.cast_nonneg _
  have h4 : 2 * e ^ 3 / (27 * (m₁ * m₂)) - 2 * e ^ 2 / (9 * m₁) = 2 * e ^ 2 * (e - 3 * m₂) / (27 * (m₁ * m₂)) := by
    field_simp; ring
  by_cases h5 : e < 3 / 2 * m₂
  · have h6 : 2 * e ^ 2 * (e - 3 * m₂) / (27 * (m₁ * m₂)) ≤ 0 := by
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      apply mul_nonpos_of_nonneg_of_nonpos (by positivity); linarith
    rw [h4]; linarith
  · push Not at h5
    have he1 : 0 < e := by linarith
    have h6 := real_bound_weak hγ hinj hJ.matrix (r := e / (3 * m₁)) (t := e / (3 * m₂)) (by positivity) (by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith)
    rw [← h1, ← h2, ← he] at h6
    have h7 : 2 * (2 * (e / (3 * m₂)) - 1) * (e / (3 * m₁)) * (e - e / (3 * m₁) * m₁) -
        4 * (e / (3 * m₂)) ^ 2 * (e / (3 * m₁)) * m₂ = 2 * (2 * e ^ 2 * (e - 3 * m₂) / (27 * (m₁ * m₂))) := by
      field_simp; ring
    rw [h7] at h6
    rw [h4]; linarith

/-- The same for the edges between two sets. -/
theorem sub_bound (hγ : γ ≤ 2) (hinj : ∀ f g, a f = a g → b f = b g → f = g) (hJ : TwoSidedMatrix γ a b J)
    (P : Finset A) (Q : Finset B) {e Δ : ℝ} (he : e = Fintype.card (Sub a b P Q)) (hP : 0 < #P) (hQ : 0 < #Q)
    (hΔ : ∀ x ∈ Q, (degB b x : ℝ) ≤ Δ) :
    2 * e ^ 3 / (27 * (#P * #Q)) - 2 * e ^ 2 / (9 * #P) - Δ * e / 2 ≤ oddCard a b J := by
  have h1 := bipartite_bound hγ (sub_inj hinj P Q) (hJ.sub P Q) (m₁ := #P) (m₂ := #Q) (by rw [Fintype.card_coe])
    (by rw [Fintype.card_coe]) he (by exact_mod_cast hP) (by exact_mod_cast hQ)
  have h2 := adjCard_le (a := subA a b P Q) (b := subB a b P Q) (Δ := Δ) fun x =>
    (by exact_mod_cast degB_sub_le P Q x : (degB (subB a b P Q) x : ℝ) ≤ degB b x.val).trans (hΔ _ x.property)
  have h3 : (oddCard (subA a b P Q) (subB a b P Q) (fun f g => J f.val g.val) : ℝ) ≤ oddCard a b J := by
    exact_mod_cast oddCard_sub_le P Q
  rw [← he] at h2
  linarith

end Restrict

/-! ### The estimates in the three cases -/

section Estimates

variable {m₁ m₂ e δ : ℝ}

theorem error_estimate (hδ : 0 < δ) (he : 0 < e) (h : 50625 * m₁ ≤ δ ^ 4 * e) (hm₂ : 0 < m₂) (hm₁ : 0 < m₁) :
    3456 / δ ^ 3 * e / m₂ * e / 2 ≤ 47 / 100 * δ * (2 * e ^ 3 / (27 * (m₁ * m₂))) := by
  have h1 : 47 / 100 * δ * (2 * e ^ 3 / (27 * (m₁ * m₂))) - 3456 / δ ^ 3 * e / m₂ * e / 2 =
      e ^ 2 * (94 / 2700 * δ ^ 4 * e - 1728 * m₁) / (δ ^ 3 * m₁ * m₂) := by field_simp; ring
  have h2 : 0 ≤ e ^ 2 * (94 / 2700 * δ ^ 4 * e - 1728 * m₁) / (δ ^ 3 * m₁ * m₂) := by
    apply div_nonneg (mul_nonneg (by positivity) (by nlinarith)) (by positivity)
  linarith

theorem case_one {c n O : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (he : 0 < e) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (h1 : 50625 * m₁ ≤ δ ^ 4 * e) (h2 : 50625 * m₂ ≤ δ ^ 4 * e) (hn : 0 < n) (hn2 : n ≤ m₂)
    (hc : e - δ / 6 * e ≤ c) (hce : c ≤ e)
    (h : 2 * c ^ 3 / (27 * (m₁ * n)) - 2 * c ^ 2 / (9 * m₁) - 3456 / δ ^ 3 * e / m₂ * c / 2 ≤ O) :
    (1 - δ) * (2 * e ^ 3 / (27 * (m₁ * m₂))) ≤ O := by
  have hc0 : 0 ≤ c := by nlinarith
  have e1 : 2 * c ^ 3 / (27 * (m₁ * m₂)) ≤ 2 * c ^ 3 / (27 * (m₁ * n)) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have := mul_le_mul_of_nonneg_left hn2 hm₁.le
    linarith
  have e2 : (1 - δ / 2) * (2 * e ^ 3 / (27 * (m₁ * m₂))) ≤ 2 * c ^ 3 / (27 * (m₁ * m₂)) := by
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h3 : (e - δ / 6 * e) ^ 3 ≤ c ^ 3 := pow_le_pow_left₀ (by nlinarith) hc 3
    have h4 : (e - δ / 6 * e) ^ 3 = e ^ 3 * (1 - δ / 6) ^ 3 := by ring
    have h5 : 1 - δ / 2 ≤ (1 - δ / 6) ^ 3 := by nlinarith [sq_nonneg δ, mul_nonneg (sq_nonneg δ) (by linarith : 0 ≤ 3 - δ / 6)]
    have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ e ^ 3)
    rw [h4] at h3; linarith
  have e3 : 2 * c ^ 2 / (9 * m₁) ≤ δ / 100 * (2 * e ^ 3 / (27 * (m₁ * m₂))) := by
    have h3 : 2 * c ^ 2 / (9 * m₁) ≤ 2 * e ^ 2 / (9 * m₁) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      have := pow_le_pow_left₀ hc0 hce 2
      linarith
    refine h3.trans ?_
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have h4 : 300 * m₂ ≤ δ * e := by
      have h5 : δ ^ 4 ≤ δ := by
        calc δ ^ 4 = δ * δ ^ 3 := by ring
          _ ≤ δ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hδ.le hδ1) hδ.le
          _ = δ := mul_one δ
      have h6 := mul_le_mul_of_nonneg_right h5 he.le
      linarith
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 2 * e ^ 2 * m₁ * (9 / 100))
    linarith
  have e4 : 3456 / δ ^ 3 * e / m₂ * c / 2 ≤ 47 / 100 * δ * (2 * e ^ 3 / (27 * (m₁ * m₂))) := by
    refine le_trans ?_ (error_estimate hδ he h1 hm₂ hm₁)
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact mul_le_mul_of_nonneg_left hce (by positivity)
  have e5 : 0 ≤ δ * (2 * e ^ 3 / (27 * (m₁ * m₂))) := by positivity
  linarith

theorem case_two {c u n O : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (he : 0 < e) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (h1 : 50625 * m₁ ≤ δ ^ 4 * e) (h2 : 50625 * m₂ ≤ δ ^ 4 * e) (hn : 0 < n) (hn1 : n ≤ m₁) (hu : 0 < u)
    (hu2 : u * (3456 / δ ^ 3) ≤ m₂) (hc : δ / 12 * e ≤ c) (hce : c ≤ e)
    (h : 2 * c ^ 3 / (27 * (u * n)) - 2 * c ^ 2 / (9 * u) - 3456 / δ ^ 3 * e / m₁ * c / 2 ≤ O) :
    (1 - δ) * (2 * e ^ 3 / (27 * (m₁ * m₂))) ≤ O := by
  have hc0 : 0 < c := lt_of_lt_of_le (by positivity) hc
  have e0 : 6 * m₁ ≤ c := by
    refine le_trans ?_ hc
    have h5 : δ ^ 4 ≤ δ := by
      calc δ ^ 4 = δ * δ ^ 3 := by ring
        _ ≤ δ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hδ.le hδ1) hδ.le
        _ = δ := mul_one δ
    have h6 := mul_le_mul_of_nonneg_right h5 he.le
    linarith
  have e1 : c ^ 3 / (27 * (u * n)) ≤ 2 * c ^ 3 / (27 * (u * n)) - 2 * c ^ 2 / (9 * u) := by
    have h3 : 2 * c ^ 3 / (27 * (u * n)) - 2 * c ^ 2 / (9 * u) - c ^ 3 / (27 * (u * n)) =
        c ^ 2 * (c - 6 * n) / (27 * (u * n)) := by field_simp; ring
    have h4 : 0 ≤ c ^ 2 * (c - 6 * n) / (27 * (u * n)) := by
      apply div_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)
    linarith
  have e2 : 2 * e ^ 3 / (27 * (m₁ * m₂)) ≤ c ^ 3 / (27 * (u * n)) := by
    have h3 : (δ / 12 * e) ^ 3 ≤ c ^ 3 := pow_le_pow_left₀ (by positivity) hc 3
    have h4 : u * 3456 ≤ m₂ * δ ^ 3 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at hu2; exact hu2
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h5 : u * n * 3456 ≤ m₁ * (m₂ * δ ^ 3) := by
      calc u * n * 3456 = n * (u * 3456) := by ring
        _ ≤ m₁ * (m₂ * δ ^ 3) := mul_le_mul hn1 h4 (by positivity) hm₁.le
    have h6 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 27 * (m₁ * m₂))
    have h7 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ e ^ 3 / 64)
    have h8 : (δ / 12 * e) ^ 3 * (27 * (m₁ * m₂)) = e ^ 3 / 64 * (m₁ * (m₂ * δ ^ 3)) := by ring
    have h9 : 2 * e ^ 3 * (27 * (u * n)) = e ^ 3 / 64 * (u * n * 3456) := by ring
    linarith
  have e3 : 3456 / δ ^ 3 * e / m₁ * c / 2 ≤ 47 / 100 * δ * (2 * e ^ 3 / (27 * (m₁ * m₂))) := by
    have h3 := error_estimate hδ he h2 hm₁ hm₂
    rw [mul_comm m₂ m₁] at h3
    refine le_trans ?_ h3
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact mul_le_mul_of_nonneg_left hce (by positivity)
  have e5 : 0 ≤ δ * (2 * e ^ 3 / (27 * (m₁ * m₂))) := by positivity
  linarith

theorem case_three {c u₁ u₂ O : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (he : 0 < e) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hu₁ : 0 < u₁) (hu₂ : 0 < u₂) (h1 : u₁ * (3456 / δ ^ 3) ≤ m₁) (h2 : u₂ * (3456 / δ ^ 3) ≤ m₂)
    (hc : δ / 12 * e ≤ c) (h : (1 - δ) * (2 * c ^ 3 / (27 * (u₁ * u₂))) ≤ O) :
    (1 - δ) * (2 * e ^ 3 / (27 * (m₁ * m₂))) ≤ O := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by linarith)) h
  have h3 : (δ / 12 * e) ^ 3 ≤ c ^ 3 := pow_le_pow_left₀ (by positivity) hc 3
  have h4 : u₁ * 3456 ≤ m₁ * δ ^ 3 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at h1; exact h1
  have h5 : u₂ * 3456 ≤ m₂ * δ ^ 3 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at h2; exact h2
  have h6 : (u₁ * 3456) * (u₂ * 3456) ≤ (m₁ * δ ^ 3) * (m₂ * δ ^ 3) := mul_le_mul h4 h5 (by positivity) (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h7 := mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ 2 * (27 * (m₁ * m₂)))
  have h8 := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ e ^ 3)
  have h9 : δ ^ 6 ≤ δ ^ 3 := by
    calc δ ^ 6 = δ ^ 3 * δ ^ 3 := by ring
      _ ≤ δ ^ 3 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hδ.le hδ1) (by positivity)
      _ = δ ^ 3 := mul_one _
  have h10 := mul_le_mul_of_nonneg_left h9 (by positivity : 0 ≤ e ^ 3 * (m₁ * m₂))
  have h11 : (0 : ℝ) ≤ e ^ 3 * (u₁ * u₂) := by positivity
  nlinarith

end Estimates

/-- The bipartite crossing lemma for the matrix of a graph. -/
theorem bipartite_explicit_aux {γ : ℕ} (hγ : γ ≤ 2) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∀ (N : ℕ) (A B E : Type) [Fintype A] [Fintype B] [Fintype E] (a : E → A) (b : E → B) (J : E → E → ZMod 2),
    (∀ f g, a f = a g → b f = b g → f = g) → TwoSidedMatrix γ a b J → Fintype.card A + Fintype.card B = N →
    0 < Fintype.card A → 0 < Fintype.card B → 0 < Fintype.card E →
    50625 * (Fintype.card A : ℝ) ≤ δ ^ 4 * Fintype.card E → 50625 * (Fintype.card B : ℝ) ≤ δ ^ 4 * Fintype.card E →
      (1 - δ) * (2 * (Fintype.card E : ℝ) ^ 3 / (27 * (Fintype.card A * Fintype.card B))) ≤ oddCard a b J := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro A B E _ _ _ a b J hinj hJ hN hA hB hE h1 h2
    obtain ⟨m₁, hm₁⟩ : ∃ m : ℝ, m = Fintype.card A := ⟨_, rfl⟩
    obtain ⟨m₂, hm₂⟩ : ∃ m : ℝ, m = Fintype.card B := ⟨_, rfl⟩
    obtain ⟨e, he⟩ : ∃ e : ℝ, e = Fintype.card E := ⟨_, rfl⟩
    have hm₁0 : 0 < m₁ := by rw [hm₁]; exact_mod_cast hA
    have hm₂0 : 0 < m₂ := by rw [hm₂]; exact_mod_cast hB
    have he0 : 0 < e := by rw [he]; exact_mod_cast hE
    rw [← hm₁, ← he] at h1
    rw [← hm₂, ← he] at h2
    rw [← hm₁, ← hm₂, ← he]
    have hK : (1 : ℝ) < 3456 / δ ^ 3 := by
      rw [lt_div_iff₀ (by positivity)]
      have := pow_le_one₀ hδ.le hδ1 (n := 3)
      linarith
    -- the vertices of large degree in both classes
    obtain ⟨U₁, hU₁⟩ : ∃ U : Finset A, U = univ.filter fun x => 3456 / δ ^ 3 * e / m₁ < (degB a x : ℝ) := ⟨_, rfl⟩
    obtain ⟨U₂, hU₂⟩ : ∃ U : Finset B, U = univ.filter fun x => 3456 / δ ^ 3 * e / m₂ < (degB b x : ℝ) := ⟨_, rfl⟩
    have hd₁ : ∀ x ∈ U₁ᶜ, (degB a x : ℝ) ≤ 3456 / δ ^ 3 * e / m₁ := fun x hx => by
      rw [hU₁, mem_compl, mem_filter] at hx
      by_contra h'; push Not at h'; exact hx ⟨mem_univ x, h'⟩
    have hd₂ : ∀ x ∈ U₂ᶜ, (degB b x : ℝ) ≤ 3456 / δ ^ 3 * e / m₂ := fun x hx => by
      rw [hU₂, mem_compl, mem_filter] at hx
      by_contra h'; push Not at h'; exact hx ⟨mem_univ x, h'⟩
    have hu₁ : (#U₁ : ℝ) * (3456 / δ ^ 3) ≤ m₁ := by
      have h3 := card_large_le (b := a) (U := U₁) (Δ := 3456 / δ ^ 3 * e / m₁) fun x hx => by
        rw [hU₁] at hx; exact (mem_filter.mp hx).2.le
      rw [← he] at h3
      have h4 : (#U₁ : ℝ) * (3456 / δ ^ 3 * e / m₁) = (#U₁ * (3456 / δ ^ 3)) * (e / m₁) := by ring
      have h5 : e = m₁ * (e / m₁) := by field_simp
      rw [h4] at h3
      nth_rw 2 [h5] at h3
      exact le_of_mul_le_mul_right h3 (by positivity)
    have hu₂ : (#U₂ : ℝ) * (3456 / δ ^ 3) ≤ m₂ := by
      have h3 := card_large_le (b := b) (U := U₂) (Δ := 3456 / δ ^ 3 * e / m₂) fun x hx => by
        rw [hU₂] at hx; exact (mem_filter.mp hx).2.le
      rw [← he] at h3
      have h4 : (#U₂ : ℝ) * (3456 / δ ^ 3 * e / m₂) = (#U₂ * (3456 / δ ^ 3)) * (e / m₂) := by ring
      have h5 : e = m₂ * (e / m₂) := by field_simp
      rw [h4] at h3
      nth_rw 2 [h5] at h3
      exact le_of_mul_le_mul_right h3 (by positivity)
    have hlt : ∀ {u m : ℝ}, 0 ≤ u → 0 < m → u * (3456 / δ ^ 3) ≤ m → u < m := by
      intro u m hu hm h3
      rcases hu.eq_or_lt with h4 | h4
      · rw [← h4]; exact hm
      · have := mul_lt_mul_of_pos_left hK h4
        linarith
    have hv₁ : (#U₁ : ℝ) < m₁ := hlt (Nat.cast_nonneg _) hm₁0 hu₁
    have hv₂ : (#U₂ : ℝ) < m₂ := hlt (Nat.cast_nonneg _) hm₂0 hu₂
    have hw₁ : 0 < #U₁ᶜ := by
      rw [card_compl]; rw [hm₁] at hv₁
      have : #U₁ < Fintype.card A := by exact_mod_cast hv₁
      omega
    have hw₂ : 0 < #U₂ᶜ := by
      rw [card_compl]; rw [hm₂] at hv₂
      have : #U₂ < Fintype.card B := by exact_mod_cast hv₂
      omega
    -- the numbers of edges
    have c1 : Fintype.card (Sub a b univ U₂ᶜ) + (Fintype.card (Sub b a U₂ U₁ᶜ) + Fintype.card (Sub a b U₁ U₂)) =
        Fintype.card E := by
      simp only [Sub, Fintype.card_subtype]
      rw [card_filter, card_filter, card_filter, ← sum_add_distrib, ← sum_add_distrib, ← card_univ, card_eq_sum_ones]
      apply sum_congr rfl; intro f _
      by_cases c1 : a f ∈ U₁ <;> by_cases c2 : b f ∈ U₂ <;> simp [c1, c2]
    have c2 : (Fintype.card (Sub a b univ U₂ᶜ) : ℝ) + ((Fintype.card (Sub b a U₂ U₁ᶜ) : ℝ) +
        Fintype.card (Sub a b U₁ U₂)) = e := by rw [he]; exact_mod_cast c1
    have p1 : (0 : ℝ) ≤ Fintype.card (Sub a b univ U₂ᶜ) := Nat.cast_nonneg _
    have p2 : (0 : ℝ) ≤ Fintype.card (Sub b a U₂ U₁ᶜ) := Nat.cast_nonneg _
    have p3 : (0 : ℝ) ≤ Fintype.card (Sub a b U₁ U₂) := Nat.cast_nonneg _
    by_cases k1 : (Fintype.card (Sub b a U₂ U₁ᶜ) : ℝ) + Fintype.card (Sub a b U₁ U₂) ≤ δ / 6 * e
    · -- few edges at the vertices of large degree in the second class
      have h3 := sub_bound hγ hinj hJ univ U₂ᶜ rfl (by rw [card_univ]; exact hA) hw₂ hd₂
      rw [card_univ, ← hm₁] at h3
      exact case_one hδ hδ1 he0 hm₁0 hm₂0 h1 h2 (by exact_mod_cast hw₂) (by
        rw [hm₂]; exact_mod_cast card_le_univ _) (by linarith) (by linarith) h3
    push Not at k1
    by_cases k2 : δ / 12 * e ≤ (Fintype.card (Sub b a U₂ U₁ᶜ) : ℝ)
    · -- the edges between `U₂` and the vertices of small degree in the first class
      have h4 : 0 < Fintype.card (Sub b a U₂ U₁ᶜ) := by
        have : (0 : ℝ) < Fintype.card (Sub b a U₂ U₁ᶜ) := lt_of_lt_of_le (by positivity) k2
        exact_mod_cast this
      obtain ⟨f⟩ := Fintype.card_pos_iff.mp h4
      have h5 : 0 < #U₂ := card_pos.mpr ⟨_, f.property.1⟩
      have h3 := sub_bound hγ (fun f g h1 h2 => hinj f g h2 h1) hJ.swap U₂ U₁ᶜ rfl h5 hw₁ hd₁
      rw [oddCard_swap] at h3
      exact case_two hδ hδ1 he0 hm₁0 hm₂0 h1 h2 (by exact_mod_cast hw₁) (by
        rw [hm₁]; exact_mod_cast card_le_univ _) (by exact_mod_cast h5) hu₂ k2 (by linarith) h3
    · -- the edges between the vertices of large degree
      push Not at k2
      have k3 : δ / 12 * e ≤ (Fintype.card (Sub a b U₁ U₂) : ℝ) := by linarith
      have h4 : 0 < Fintype.card (Sub a b U₁ U₂) := by
        have : (0 : ℝ) < Fintype.card (Sub a b U₁ U₂) := lt_of_lt_of_le (by positivity) k3
        exact_mod_cast this
      obtain ⟨f⟩ := Fintype.card_pos_iff.mp h4
      have h5 : 0 < #U₁ := card_pos.mpr ⟨_, f.property.1⟩
      have h6 : 0 < #U₂ := card_pos.mpr ⟨_, f.property.2⟩
      have h7 : #U₁ + #U₂ < N := by
        rw [← hN]
        rw [hm₁] at hv₁; rw [hm₂] at hv₂
        have e1 : #U₁ < Fintype.card A := by exact_mod_cast hv₁
        have e2 : #U₂ < Fintype.card B := by exact_mod_cast hv₂
        omega
      have hcond : ∀ {u m : ℝ}, 0 ≤ u → u * (3456 / δ ^ 3) ≤ m → 50625 * m ≤ δ ^ 4 * e →
          50625 * u ≤ δ ^ 4 * Fintype.card (Sub a b U₁ U₂) := by
        intro u m hu h8 h9
        have h10 : u * 3456 ≤ m * δ ^ 3 := by
          rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at h8; exact h8
        have h11 := mul_le_mul_of_nonneg_left k3 (by positivity : 0 ≤ δ ^ 4)
        have h12 := mul_le_mul_of_nonneg_right h9 (by positivity : 0 ≤ δ ^ 3)
        have h13 : δ ^ 3 ≤ δ := by
          calc δ ^ 3 = δ * δ ^ 2 := by ring
            _ ≤ δ * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hδ.le hδ1) hδ.le
            _ = δ := mul_one δ
        have h14 := mul_le_mul_of_nonneg_left h13 (by positivity : 0 ≤ δ ^ 4 * e)
        have h15 : (0 : ℝ) ≤ δ ^ 4 * e * δ := by positivity
        linarith
      have h8 := ih _ h7 {x // x ∈ U₁} {x // x ∈ U₂} (Sub a b U₁ U₂) (subA a b U₁ U₂) (subB a b U₁ U₂)
        (fun f g => J f.val g.val) (sub_inj hinj U₁ U₂) (hJ.sub U₁ U₂) (by rw [Fintype.card_coe, Fintype.card_coe])
        (by rw [Fintype.card_coe]; exact h5) (by rw [Fintype.card_coe]; exact h6) h4
        (by rw [Fintype.card_coe]; exact hcond (Nat.cast_nonneg _) hu₁ h1)
        (by rw [Fintype.card_coe]; exact hcond (Nat.cast_nonneg _) hu₂ h2)
      rw [Fintype.card_coe, Fintype.card_coe] at h8
      have h9 : (oddCard (subA a b U₁ U₂) (subB a b U₁ U₂) (fun f g => J f.val g.val) : ℝ) ≤ oddCard a b J := by
        exact_mod_cast oddCard_sub_le U₁ U₂
      exact case_three hδ hδ1 he0 hm₁0 hm₂0 (by exact_mod_cast h5) (by exact_mod_cast h6) hu₁ hu₂ k3 (h8.trans h9)

end OddCrossing
