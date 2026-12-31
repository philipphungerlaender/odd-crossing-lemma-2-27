import OddCrossing.Defs

/-! **Crossing matrices.** These are matrices over the field with two elements for the pairs of edges of a bipartite graph. Every edge has a tail in
the first class and a head in the second class. We also replace every vertex in the second class by several twins. For the pairs of edges with the same
head we divide the edges at every head into two sets. Then only the pairs of edges in the same set count. -/

noncomputable section
open Finset Module
open scoped Classical BigOperators

namespace OddCrossing

section Matrices

variable {A B E : Type}

/-- A crossing matrix `J` of genus `γ` for the pairs of edges of a bipartite graph. The edge `f` has the tail `a f` and the head `b f`. The matrix is
the sum of terms that depend only on one endpoint of one of the two edges and of a matrix of rank at most `γ`, and for two different edges with the same
tail exactly one of the two entries `J f g` and `J g f` is one. Nothing is required for edges with the same head. -/
structure BipartiteCrossingMatrix (γ : ℕ) (a : E → A) (b : E → B) (J : E → E → ZMod 2) : Prop where
  form : ∃ (wA : A → E → ZMod 2) (wB : B → E → ZMod 2) (eA : E → A → ZMod 2) (eB : E → B → ZMod 2) (y z : Fin γ → E → ZMod 2),
    ∀ f g, J f g = wA (a f) g + wB (b f) g + eA f (a g) + eB f (b g) + ∑ i, y i f * z i g
  adj : ∀ f g, f ≠ g → a f = a g → J f g + J g f = 1

/-- The conditions remain true for subgraphs. -/
theorem BipartiteCrossingMatrix.comap {γ : ℕ} {A' B' E' : Type} {a : E → A} {b : E → B} {J : E → E → ZMod 2}
    (h : BipartiteCrossingMatrix γ a b J) {a' : E' → A'} {b' : E' → B'} (α : A' → A) (β : B' → B) (η : E' → E) (hη : Function.Injective η) (ha : ∀ e, a (η e) = α (a' e)) (hb : ∀ e, b (η e) = β (b' e)) :
    BipartiteCrossingMatrix γ a' b' fun f g => J (η f) (η g) := by
  obtain ⟨wA, wB, eA, eB, y, z, h1⟩ := h.form
  refine ⟨⟨fun i g => wA (α i) (η g), fun j g => wB (β j) (η g), fun f i => eA (η f) (α i), fun f j => eB (η f) (β j),
    fun i f => y i (η f), fun i g => z i (η g), fun f g => ?_⟩, fun f g hfg hf => ?_⟩
  · rw [h1, ha, ha, hb, hb]
  · exact h.adj _ _ (hη.ne hfg) (by rw [ha, ha, hf])

variable [Fintype A] [Fintype B] [Fintype E]

/-- The number of ordered pairs of edges without a common endpoint and with the entry one. -/
def oddCard (a : E → A) (b : E → B) (J : E → E → ZMod 2) : ℕ :=
  Nat.card {fg : E × E // a fg.1 ≠ a fg.2 ∧ b fg.1 ≠ b fg.2 ∧ J fg.1 fg.2 = 1}

/-- The number of ordered pairs of edges with the same head and different tails. -/
def adjCard (a : E → A) (b : E → B) : ℕ := Nat.card {fg : E × E // a fg.1 ≠ a fg.2 ∧ b fg.1 = b fg.2}

/-- The number of these pairs for which both edges or none of them belong to the set `I`. -/
def headCard (a : E → A) (b : E → B) (I : E → Prop) : ℕ := Nat.card {fg : E × E // a fg.1 ≠ a fg.2 ∧ b fg.1 = b fg.2 ∧ (I fg.1 ↔ I fg.2)}

omit [Fintype A] [Fintype B] [Fintype E] in
theorem headCard_true (a : E → A) (b : E → B) : headCard a b (fun _ => True) = adjCard a b :=
  Nat.card_congr (Equiv.subtypeEquivRight fun _ => ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, Iff.rfl⟩⟩)

end Matrices

section Heads

variable {A B E : Type} {b : E → B} {J : E → E → ZMod 2} {c : E → ZMod 2} {I : E → Prop}

/-- At every head the edges are divided into the edges `f` with `I f` and the other ones. For one edge from each of the two sets the entries of `J` are
`c f + c g` and `c f + c g + 1`. -/
structure HeadSplit (b : E → B) (J : E → E → ZMod 2) (c : E → ZMod 2) (I : E → Prop) : Prop where
  first : ∀ f g, b f = b g → I f → ¬I g → J f g = c f + c g
  second : ∀ f g, b f = b g → ¬I f → I g → J f g = c f + c g + 1

/-- There is no condition if all edges belong to the first set. -/
theorem HeadSplit.trivial (b : E → B) (J : E → E → ZMod 2) : HeadSplit b J (fun _ => 0) fun _ => True :=
  ⟨fun _ _ _ _ h => absurd True.intro h, fun _ _ _ h => absurd True.intro h⟩

/-- This term is added to the entry for two copies of edges with the same head. The condition `s` depends on the copies. -/
def headTerm (c : E → ZMod 2) (I : E → Prop) (s : Prop) (f g : E) : ZMod 2 :=
  c f + c g + (if I g then 1 else 0) + if s ∧ (I f ↔ I g) then 1 else 0

/-- It is the sum of a term that does not depend on `f` and a term that does not depend on `g`. -/
theorem headTerm_eq (s : Prop) (f g : E) : headTerm c I s f g =
    (c g + (if I g then 1 else 0) + if s ∧ I g then 1 else 0) + (c f + if s ∧ ¬I f then 1 else 0) := by
  unfold headTerm
  generalize c f = x
  generalize c g = y
  by_cases h1 : s <;> by_cases h2 : I f <;> by_cases h3 : I g <;> simp only [h1, h2, h3] <;> revert x y <;> decide

/-- For two edges in different sets the new entry is zero. -/
theorem HeadSplit.add_headTerm (h : HeadSplit b J c I) (s : Prop) {f g : E} (hb : b f = b g) (hI : ¬(I f ↔ I g)) : J f g + headTerm c I s f g = 0 := by
  have h1 : (if s ∧ (I f ↔ I g) then (1 : ZMod 2) else 0) = 0 := ite_eq_right fun h' => hI h'.2
  unfold headTerm
  rw [h1, add_zero]
  by_cases h2 : I f <;> by_cases h3 : I g
  · exact absurd ⟨fun _ => h3, fun _ => h2⟩ hI
  · rw [h.first f g hb h2 h3, ite_eq_right h3, add_zero, zmod2_add_self]
  · rw [h.second f g hb h2 h3, ite_eq_left h3, zmod2_add_self]
  · exact absurd ⟨fun h' => absurd h' h2, fun h' => absurd h' h3⟩ hI

/-- For two edges in the same set the condition `s` changes the entry. -/
theorem headTerm_same {f g : E} (hI : I f ↔ I g) (s : Prop) : headTerm c I s f g = c f + c g + (if I g then 1 else 0) + if s then 1 else 0 := by
  unfold headTerm
  simp only [hI, and_true]

end Heads

section Twins

variable {A B E : Type} {a : E → A} {b : E → B} {J : E → E → ZMod 2} {c : E → ZMod 2} {I : E → Prop}

/-- The matrix for `S` twins of every vertex of `B`. -/
def twinJ (b : E → B) (J : E → E → ZMod 2) (c : E → ZMod 2) (I : E → Prop) (S : ℕ) (f g : E × Fin S) : ZMod 2 :=
  J f.1 g.1 + if b f.1 = b g.1 ∧ f.2 ≠ g.2 then headTerm c I (f.2 < g.2) f.1 g.1 else 0

/-- The conditions for the matrix remain true for twins. -/
theorem crossingMatrix_twin {γ : ℕ} (hinj : ∀ f g, a f = a g → b f = b g → f = g) (hJ : BipartiteCrossingMatrix γ a b J) (c : E → ZMod 2)
    (I : E → Prop) (S : ℕ) : BipartiteCrossingMatrix γ (fun f : E × Fin S => a f.1) (fun f => (b f.1, f.2)) (twinJ b J c I S) := by
  obtain ⟨wA, wB, eA, eB, y, z, h⟩ := hJ.form
  refine ⟨⟨fun i g => wA i g.1, fun j g => wB j.1 g.1 + if j.1 = b g.1 ∧ j.2 ≠ g.2 then
      c g.1 + (if I g.1 then 1 else 0) + (if j.2 < g.2 ∧ I g.1 then 1 else 0) else 0, fun f i => eA f.1 i,
    fun f j => eB f.1 j.1 + if b f.1 = j.1 ∧ f.2 ≠ j.2 then c f.1 + (if f.2 < j.2 ∧ ¬I f.1 then 1 else 0) else 0,
    fun i f => y i f.1, fun i g => z i g.1, fun f g => ?_⟩, fun f g h1 h2 => ?_⟩
  · unfold twinJ
    rw [h, headTerm_eq]
    by_cases h3 : b f.1 = b g.1 ∧ f.2 ≠ g.2
    · simp only [ite_eq_left h3]; ring_nf
    · simp only [ite_eq_right h3]; ring
  · unfold twinJ
    by_cases h3 : f.1 = g.1
    · have h4 : f.2 ≠ g.2 := fun h' => h1 (Prod.ext h3 h')
      rw [h3, ite_eq_left ⟨rfl, h4⟩, ite_eq_left ⟨rfl, h4.symm⟩, headTerm_same Iff.rfl, headTerm_same Iff.rfl]
      have h5 := zmod2_add_self (J g.1 g.1 + (c g.1 + c g.1 + if I g.1 then 1 else 0))
      rcases lt_or_gt_of_ne h4 with h6 | h6
      · rw [ite_eq_left h6, ite_eq_right (not_lt.mpr h6.le)]
        linear_combination h5
      · rw [ite_eq_right (not_lt.mpr h6.le), ite_eq_left h6]
        linear_combination h5
    · have hb : ¬b f.1 = b g.1 := fun h' => h3 (hinj _ _ h2 h')
      rw [ite_eq_right fun h' => hb h'.1, ite_eq_right fun h' => hb h'.1.symm, add_zero, add_zero]
      exact hJ.adj _ _ h3 h2

/-- The division of the edges at the heads for twins. -/
theorem HeadSplit.twin (h : HeadSplit b J c I) (S : ℕ) :
    HeadSplit (fun f : E × Fin S => (b f.1, f.2)) (twinJ b J c I S) (fun f => c f.1) fun f => I f.1 := by
  have h1 : ∀ f g : E × Fin S, (b f.1, f.2) = (b g.1, g.2) → twinJ b J c I S f g = J f.1 g.1 := fun f g h2 => by
    unfold twinJ
    rw [ite_eq_right fun h' => h'.2 (Prod.mk.inj h2).2, add_zero]
  exact ⟨fun f g h2 h3 h4 => (h1 f g h2).trans (h.first _ _ (Prod.mk.inj h2).1 h3 h4),
    fun f g h2 h3 h4 => (h1 f g h2).trans (h.second _ _ (Prod.mk.inj h2).1 h3 h4)⟩

theorem twin_injective (hinj : ∀ f g, a f = a g → b f = b g → f = g) (S : ℕ) (f g : E × Fin S) (h1 : a f.1 = a g.1)
    (h2 : (b f.1, f.2) = (b g.1, g.2)) : f = g :=
  Prod.ext (hinj _ _ h1 (Prod.mk.inj h2).1) (Prod.mk.inj h2).2

variable [Fintype A] [Fintype B] [Fintype E]

theorem two_mul_card_lt (S : ℕ) : 2 * #{x : Fin S × Fin S | x.1 < x.2} ≤ S ^ 2 := by
  have h1 : #{x : Fin S × Fin S | x.1 < x.2} = #{x : Fin S × Fin S | x.2 < x.1} := by
    apply card_bij (fun x _ => (x.2, x.1))
    · intro x hx; simpa using hx
    · intro x _ y _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro x hx; exact ⟨(x.2, x.1), by simpa using hx, rfl⟩
  have h2 : Disjoint ({x : Fin S × Fin S | x.1 < x.2} : Finset _) ({x : Fin S × Fin S | x.2 < x.1} : Finset _) := by
    rw [disjoint_filter]; intro x _ h; exact not_lt.mpr h.le
  have h3 := card_le_univ (({x : Fin S × Fin S | x.1 < x.2} : Finset _) ∪ ({x : Fin S × Fin S | x.2 < x.1} : Finset _))
  rw [card_union_of_disjoint h2, ← h1, Fintype.card_prod, Fintype.card_fin] at h3
  rw [sq]; omega

omit [Fintype A] [Fintype B] in
/-- The number of entries for twins. -/
theorem oddCard_twin_le (h : HeadSplit b J c I) (S : ℕ) :
    2 * oddCard (fun f : E × Fin S => a f.1) (fun f => (b f.1, f.2)) (twinJ b J c I S) ≤
      S ^ 2 * (2 * oddCard a b J + headCard a b I) := by
  have h1 : oddCard (fun f : E × Fin S => a f.1) (fun f => (b f.1, f.2)) (twinJ b J c I S) = ∑ e, ∑ e', ∑ x : Fin S × Fin S,
      if a e ≠ a e' ∧ (b e, x.1) ≠ (b e', x.2) ∧ twinJ b J c I S (e, x.1) (e', x.2) = 1 then 1 else 0 := by
    unfold oddCard
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
    apply sum_congr rfl; intro e _
    rw [sum_congr rfl fun s _ => Fintype.sum_prod_type _, sum_comm]
    apply sum_congr rfl; intro e' _
    rw [Fintype.sum_prod_type]
  have h2 : oddCard a b J = ∑ e, ∑ e', if a e ≠ a e' ∧ b e ≠ b e' ∧ J e e' = 1 then 1 else 0 := by
    unfold oddCard
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, Fintype.sum_prod_type]
  have h3 : headCard a b I = ∑ e, ∑ e', if a e ≠ a e' ∧ b e = b e' ∧ (I e ↔ I e') then 1 else 0 := by
    unfold headCard
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, Fintype.sum_prod_type]
  rw [h1, h2, h3]
  simp only [mul_sum, mul_add, ← sum_add_distrib]
  apply sum_le_sum; intro e _
  apply sum_le_sum; intro e' _
  by_cases ha : a e = a e'
  · simp [ha]
  by_cases hb : b e = b e'
  · by_cases hI : I e ↔ I e'
    swap
    · -- the edges belong to different sets
      have h4 : ∀ x : Fin S × Fin S, (if a e ≠ a e' ∧ (b e, x.1) ≠ (b e', x.2) ∧ twinJ b J c I S (e, x.1) (e', x.2) = 1 then 1 else 0) = 0 := by
        intro x
        refine ite_eq_right fun h5 => ?_
        have h6 : x.1 ≠ x.2 := fun h' => h5.2.1 (Prod.ext hb h')
        have h7 := h5.2.2
        unfold twinJ at h7
        rw [ite_eq_left ⟨hb, h6⟩, h.add_headTerm _ hb hI] at h7
        exact zero_ne_one h7
      rw [← mul_sum, sum_congr rfl fun x _ => h4 x, sum_const_zero, mul_zero]
      exact Nat.zero_le _
    obtain ⟨u, hu⟩ : ∃ u, u = J e e' + (c e + c e' + if I e' then 1 else 0) := ⟨_, rfl⟩
    have h4 : ∀ x : Fin S × Fin S, (if a e ≠ a e' ∧ (b e, x.1) ≠ (b e', x.2) ∧ twinJ b J c I S (e, x.1) (e', x.2) = 1
        then 1 else 0) = if (if u = 1 then x.2 < x.1 else x.1 < x.2) then 1 else 0 := by
      intro x
      have h11 : (1 : ZMod 2) + 1 ≠ 1 := by decide
      by_cases h6 : x.1 = x.2
      · rw [ite_eq_right fun h7 => h7.2.1 (Prod.ext hb h6), h6]
        simp
      · have h7 : twinJ b J c I S (e, x.1) (e', x.2) = u + if x.1 < x.2 then 1 else 0 := by
          unfold twinJ
          rw [ite_eq_left ⟨hb, h6⟩, headTerm_same hI, hu]
          ring_nf
        have h8 : (b e, x.1) ≠ (b e', x.2) := fun h' => h6 (Prod.mk.inj h').2
        rw [h7]
        rcases zmod2_eq u with h5 | h5
        · by_cases h9 : x.1 < x.2 <;> simp [ha, h8, h5, h9]
        · rcases lt_or_gt_of_ne h6 with h9 | h9
          · simp [ha, h5, h9, h11, h9.le]
          · simp [ha, h8, h5, h9, not_lt.mpr h9.le]
    rw [← mul_sum, sum_congr rfl fun x _ => h4 x, ← card_filter]
    have h7 := two_mul_card_lt S
    have h8 : #{x : Fin S × Fin S | x.2 < x.1} = #{x : Fin S × Fin S | x.1 < x.2} := by
      apply card_bij (fun x _ => (x.2, x.1))
      · intro x hx; simpa using hx
      · intro x _ y _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro x hx; exact ⟨(x.2, x.1), by simpa using hx, rfl⟩
    by_cases h5 : u = 1
    · simp only [h5, ite_true, h8]; simpa [ha, hb, hI] using h7
    · simp only [h5, ite_false]; simpa [ha, hb, hI] using h7
  · have h4 : ∀ x : Fin S × Fin S, (if a e ≠ a e' ∧ (b e, x.1) ≠ (b e', x.2) ∧ twinJ b J c I S (e, x.1) (e', x.2) = 1
        then 1 else 0) = if J e e' = 1 then 1 else 0 := by
      intro x; simp [twinJ, ha, hb]
    rw [← mul_sum, sum_congr rfl fun x _ => h4 x, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin]
    by_cases h5 : J e e' = 1
    · simp [ha, hb, h5]; ring_nf; exact le_rfl
    · simp [h5]

end Twins

end OddCrossing
