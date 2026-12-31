import OddCrossing.Graphs.Complete

/-!
The bound for complete bipartite graphs with a small first class, for crossing matrices of every genus. We use the factors `2` and `2` in the inequality
for the ranks of the blocks, and at every vertex of the second class we separate one edge from the others, such that only the pairs of the other edges
count.
-/

noncomputable section
open Finset OAI.Paper170
open scoped Classical BigOperators

namespace OddCrossing

section Heads

variable {A B E : Type} [Fintype A] [Fintype B] [Fintype E] {a : E → A} {b : E → B} {J : E → E → ZMod 2} {γ : ℕ}

omit [Fintype A] in
/-- We separate one edge `f₁ x` at every vertex `x` of the second class. The numbers `c` are the entries of `J` in the row of this edge. -/
theorem exists_headSplit (hJ : TwoSidedMatrix γ a b J) (hd : ∀ x, 1 ≤ degB b x) :
    ∃ (c : E → ZMod 2) (I : E → Prop), HeadSplit b J c I ∧ (headCard a b I : ℝ) ≤ ∑ x, ((degB b x : ℝ) - 1) * (degB b x - 2) := by
  have h1 : ∀ x, ∃ f, b f = x := fun x => by
    obtain ⟨f, hf⟩ := card_pos.mp (hd x)
    exact ⟨f, (mem_filter.mp hf).2⟩
  choose f₁ hf₁ using h1
  have h1 : ∀ f g, b f = b g → f = f₁ (b f) → g ≠ f₁ (b g) → J f g = J (f₁ (b g)) g := fun f g h2 h3 _ => by rw [← h2, ← h3]
  refine ⟨fun f => if f = f₁ (b f) then 0 else J (f₁ (b f)) f, fun f => f = f₁ (b f), ⟨fun f g h2 h3 h4 => ?_, fun f g h2 h3 h4 => ?_⟩, ?_⟩
  · rw [ite_eq_left h3, ite_eq_right h4, zero_add, h1 f g h2 h3 h4]
  · have h5 := hJ.adj' f g (fun h => h3 (h ▸ h4)) h2
    rw [h1 g f h2.symm h4 h3] at h5
    rw [ite_eq_right h3, ite_eq_left h4]
    linear_combination h5 - zmod2_add_self (J (f₁ (b f)) f)
  · -- the pairs of the other edges
    have h2 : headCard a b (fun f => f = f₁ (b f)) ≤ ∑ x, #((({f | b f = x} : Finset E).erase (f₁ x)).offDiag) := by
      unfold headCard
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      refine (card_le_card fun fg hfg => ?_).trans card_biUnion_le
      obtain ⟨h2, h3, h4⟩ := (mem_filter.mp hfg).2
      have h5 : fg.1 ≠ fg.2 := fun h => h2 (by rw [h])
      have h6 : fg.1 ≠ f₁ (b fg.1) := fun h => h5 (h.trans ((h4.mp h).trans (by rw [h3])).symm)
      have h7 : fg.2 ≠ f₁ (b fg.1) := fun h => h6 (h4.mpr (h.trans (by rw [h3])))
      exact mem_biUnion.mpr ⟨b fg.1, mem_univ _, mem_offDiag.mpr ⟨mem_erase.mpr ⟨h6, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩,
        mem_erase.mpr ⟨h7, mem_filter.mpr ⟨mem_univ _, h3.symm⟩⟩, h5⟩⟩
    refine (Nat.cast_le.mpr h2).trans (le_of_eq ?_)
    rw [Nat.cast_sum]
    refine sum_congr rfl fun x _ => ?_
    obtain ⟨k, hk⟩ : ∃ k, degB b x = k + 1 := ⟨degB b x - 1, by have := hd x; omega⟩
    have h3 : f₁ x ∈ ({f | b f = x} : Finset E) := mem_filter.mpr ⟨mem_univ _, hf₁ x⟩
    rw [offDiag_card, card_erase_of_mem h3, hk]
    unfold degB at hk
    rw [hk, Nat.add_sub_cancel, Nat.cast_sub (Nat.le_mul_self k)]
    push_cast; ring

/-- **The main inequality without one edge at every vertex of the second class.** -/
theorem real_bound_heads (hinj : ∀ f g, a f = a g → b f = b g → f = g) (hJ : TwoSidedMatrix γ a b J) (hd : ∀ x, 1 ≤ degB b x) {m₁ m₂ e r : ℝ}
    (hm₁ : m₁ = Fintype.card A) (hm₂ : m₂ = Fintype.card B) (he : e = Fintype.card E) (hr : 0 < r) (hrm : r ≤ m₂) :
    2 * r * (e - r * m₁) - 4 * r * (m₂ - (1 - γ / 2) * r) ≤ oddCard a b J + 1 / 2 * ∑ x, ((degB b x : ℝ) - 1) * (degB b x - 2) := by
  obtain ⟨c, I, hI, h1⟩ := exists_headSplit hJ hd
  have h2 := real_bound_split hinj hJ.matrix hI hr (hrm.trans_eq hm₂) (Or.inr ⟨rfl, rfl⟩)
  rw [← hm₁, ← hm₂, ← he] at h2
  linarith

end Heads

/-- **Complete bipartite graphs with a small class.** The parameter is `r = (m - 2) * n / (2 * (m - 2 + γ))`. -/
theorem complete_bipartite_small {A B E : Type} [Fintype A] [Fintype B] [Fintype E] {G : Graph (A ⊕ B) E} {γ : ℕ} {J : E → E → ZMod 2}
    (hJ : IsCrossingMatrix G γ J) (hG : ∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft) (hc : ∀ a b, Adjacent G (Sum.inl a) (Sum.inr b)) {m n : ℝ}
    (hm : m = Fintype.card A) (hn : n = Fintype.card B) (h2 : 2 < m) :
    (m - 2) ^ 2 * n ^ 2 / (4 * (m - 2 + γ)) - (m - 1) * (m - 2) * n / 4 ≤ (oddEntries G J : ℝ) / 2 := by
  obtain ⟨a, b, hinj, hJ', h1, h3, h4⟩ := exists_completeMatrix hJ hG hc
  have hγ : (0 : ℝ) ≤ γ := Nat.cast_nonneg _
  rcases (by rw [hn]; exact Nat.cast_nonneg _ : 0 ≤ n).eq_or_lt with h5 | h5
  · have h0 : (0 : ℝ) ≤ (oddEntries G J : ℝ) / 2 := by positivity
    rw [← h5]; simpa using h0
  have h6 : 0 < m - 2 := by linarith
  have h7 : (m - 2) * n / (2 * (m - 2 + γ)) ≤ n := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hγ h5.le, mul_pos h6 h5]
  have h8 := real_bound_heads hinj hJ' (fun x => by rw [h3 x]; rw [hm] at h2; exact_mod_cast (by linarith : (1 : ℝ) ≤ Fintype.card A)) hm hn rfl
    (by positivity) h7
  rw [sum_congr rfl fun x _ => by rw [h3 x, ← hm], sum_const, card_univ, nsmul_eq_mul, h4, ← hm, ← hn, h1] at h8
  have h9 : 2 * ((m - 2) * n / (2 * (m - 2 + γ))) * (m * n - (m - 2) * n / (2 * (m - 2 + γ)) * m) -
      4 * ((m - 2) * n / (2 * (m - 2 + γ))) * (n - (1 - γ / 2) * ((m - 2) * n / (2 * (m - 2 + γ)))) =
        2 * ((m - 2) ^ 2 * n ^ 2 / (4 * (m - 2 + γ))) := by
    field_simp
    ring
  rw [h9] at h8
  linarith

end OddCrossing
