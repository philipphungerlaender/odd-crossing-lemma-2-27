import OAI.Combinatorics.CompleteCrossing.CirclePlacement
import OddCrossing.Pairs.CrossingMatrix
import OddCrossing.Drawing.Parity
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! **Crossing matrices of graphs.** Every drawing of a graph in the plane gives a crossing matrix, and a crossing matrix of a graph gives a crossing
matrix for every bipartite subgraph. The independent odd crossing number is attained, and every edge can be oriented in two ways. -/

noncomputable section
open Finset Module OAI OAI.Paper170 OAI.Paper170Geometry
open scoped Classical BigOperators

namespace OddCrossing

section Count

variable {V E : Type} [Fintype E] {G : Graph V E}

omit [Fintype E] in
theorem crossings_comm (D : AdmissibleDrawing G) (e f : E) : crossings D e f = crossings D f e := by
  unfold crossings; rw [Set.inter_comm]

omit [Fintype E] in
theorem Independent.symm {e f : E} (h : Independent G e f) : Independent G f e :=
  ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩

/-- For a symmetric relation every unordered pair gives two ordered pairs. -/
theorem card_ordered_pairs {R : E → E → Prop} (hs : ∀ e f, R e f → R f e) (hi : ∀ e, ¬R e e) :
    Nat.card {ef : E × E // R ef.1 ef.2} = 2 * {P : Sym2 E | ∃ e f, P = s(e, f) ∧ R e f}.ncard := by
  let H : SimpleGraph E :=
    { Adj := R
      symm := ⟨hs⟩
      loopless := ⟨hi⟩ }
  have h1 : H.edgeSet = {P : Sym2 E | ∃ e f, P = s(e, f) ∧ R e f} := by
    ext P
    induction P using Sym2.ind with
    | _ e f =>
      rw [SimpleGraph.mem_edgeSet]
      constructor
      · intro h; exact ⟨e, f, rfl, h⟩
      · rintro ⟨e', f', h, h1⟩
        rw [Sym2.eq_iff] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h1
        · exact hs _ _ h1
  have h2 := H.dart_card_eq_twice_card_edges
  have h3 : #H.edgeFinset = {P : Sym2 E | ∃ e f, P = s(e, f) ∧ R e f}.ncard := by
    rw [← h1, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [← h3, ← h2, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun ef => ⟨ef.val, ef.property⟩
      invFun := fun d => ⟨d.toProd, d.adj⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem two_mul_independentOddCount (D : AdmissibleDrawing G) :
    Nat.card {ef : E × E // Independent G ef.1 ef.2 ∧ Odd (crossings D ef.1 ef.2)} = 2 * independentOddCount D :=
  card_ordered_pairs (R := fun e f => Independent G e f ∧ Odd (crossings D e f))
    (fun e f h => ⟨h.1.symm, by rw [crossings_comm]; exact h.2⟩) fun e h => h.1.1 rfl

/-- The independent odd crossing number is attained. -/
theorem exists_independentOddCount [Fintype V] (G : Graph V E) :
    ∃ D : AdmissibleDrawing G, independentOddCount D = independentOddCrossingNumber G := by
  obtain ⟨D₀⟩ := admissible_drawing_exists G
  exact Nat.sInf_mem (Set.range_nonempty_iff_nonempty.mpr ⟨D₀⟩)

theorem independentOddCount_le (D : AdmissibleDrawing G) : independentOddCount D ≤ crossingCount D := by
  have h1 := two_mul_independentOddCount D
  have h2 := sum_pairCrossings_card D
  have h3 : Nat.card {ef : E × E // Independent G ef.1 ef.2 ∧ Odd (crossings D ef.1 ef.2)} ≤
      ∑ e, ∑ f, (pairCrossings D e f).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, ← Fintype.sum_prod_type']
    apply sum_le_sum; rintro ⟨e, f⟩ _
    split_ifs with h
    · obtain ⟨h4, h5⟩ := h
      have h6 : (pairCrossings D e f).card = crossings D e f := by
        unfold crossings
        rw [← Set.ncard_coe_finset]
        congr 1; ext x
        have hef : e ≠ f := by rintro rfl; exact h4.1 rfl
        simp only [pairCrossings, coe_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Set.mem_inter_iff]
        exact ⟨fun h => ⟨h.2.2.1, h.2.2.2⟩, fun h => ⟨⟨e, f, hef, h.1, h.2⟩, hef, h.1, h.2⟩⟩
      rw [h6]; exact h5.pos
    · exact Nat.zero_le _
  omega

end Count

section Matrix

variable {V E : Type} {G : Graph V E} {J : E → E → ZMod 2}

/-- **The conditions for the matrix of a drawing on a surface.** Let `ω` be a symmetric form, and let `c e` be a vector for every edge `e`. If we add
the values of `ω` for these vectors to the matrix `parityForm`, then we get a crossing matrix. For drawings in the plane the vectors are zero. -/
theorem isCrossingMatrix_parityForm {γ : ℕ} {ρ : V → E → ZMod 2} {ε : V → V → ZMod 2} (hε : ∀ x y, x ≠ y → ε x y + ε y x = 1)
    {ω : Fin γ → Fin γ → ZMod 2} (hω : ∀ i j, ω i j = ω j i) (c : E → Fin γ → ZMod 2) :
    IsCrossingMatrix G γ fun e f => parityForm G ρ ε e f + ∑ i, ∑ j, ω i j * c e i * c f j := by
  refine ⟨⟨ρ, fun u e => ρ u e + ε u (G.src e) + ε u (G.dst e), fun i e => c e i, fun i f => ∑ j, ω i j * c f j, fun e f => ?_⟩,
    fun e f h1 h2 => ?_⟩
  · have h1 : ∑ i, ∑ j, ω i j * c e i * c f j = ∑ i, c e i * ∑ j, ω i j * c f j :=
      sum_congr rfl fun i _ => by rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    beta_reduce
    rw [h1]
    unfold parityForm
    ring
  · have h3 : ∑ i, ∑ j, ω i j * c f i * c e j = ∑ i, ∑ j, ω i j * c e i * c f j := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hω]; ring
    have h4 := parityForm_adjacent (G := G) (ρ := ρ) hε h1 h2
    rw [h3]
    linear_combination h4 + zmod2_add_self (∑ i, ∑ j, ω i j * c e i * c f j)

/-- **Every drawing in the plane gives a crossing matrix of genus zero.** For independent edges the entries are the parities of the numbers of
crossings. -/
theorem exists_crossingMatrix (D : AdmissibleDrawing G) :
    ∃ J, IsCrossingMatrix G 0 J ∧ ∀ e f, Independent G e f → (J e f = 1 ↔ Odd (crossings D e f)) := by
  obtain ⟨ρ, ε, hε, hJ⟩ := exists_parityForm D
  refine ⟨_, isCrossingMatrix_parityForm (ρ := ρ) hε (ω := fun i => i.elim0) (fun i => i.elim0) fun _ i => i.elim0, fun e f h => ?_⟩
  simp only [univ_eq_empty, sum_empty, add_zero]
  exact hJ e f h

/-- The number of the entries one for the matrix of a drawing. -/
theorem oddEntries_eq [Fintype E] (D : AdmissibleDrawing G) (hJ : ∀ e f, Independent G e f → (J e f = 1 ↔ Odd (crossings D e f))) :
    (oddEntries G J : ℝ) / 2 = independentOddCount D := by
  have h1 : oddEntries G J = 2 * independentOddCount D := by
    rw [← two_mul_independentOddCount, oddEntries, ← Nat.card_coe_set_eq]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun ef => and_congr_right fun h => hJ _ _ h)
  rw [h1]; push_cast; ring

/-- The matrix of a best drawing in the plane. -/
theorem exists_best_matrix [Fintype V] [Fintype E] (G : Graph V E) :
    ∃ J, IsCrossingMatrix G 0 J ∧ (oddEntries G J : ℝ) / 2 = independentOddCrossingNumber G := by
  obtain ⟨D, hD⟩ := exists_independentOddCount G
  obtain ⟨J, h1, h2⟩ := exists_crossingMatrix D
  exact ⟨J, h1, by rw [oddEntries_eq D h2, hD]⟩

theorem oddEntries_eq_card [Fintype E] (G : Graph V E) (J : E → E → ZMod 2) :
    oddEntries G J = #{ef : E × E | Independent G ef.1 ef.2 ∧ J ef.1 ef.2 = 1} := by
  rw [oddEntries, ← Set.ncard_coe_finset, coe_filter_univ]

end Matrix

section Classes

variable {V E A B E' : Type} {G : Graph V E}

/-- The edges `η e` have the endpoints `α (a e)` and `β (b e)`. -/
def Ends (G : Graph V E) (α : A → V) (β : B → V) (η : E' → E) (a : E' → A) (b : E' → B) : Prop :=
  ∀ e, (G.src (η e) = α (a e) ∧ G.dst (η e) = β (b e)) ∨ (G.src (η e) = β (b e) ∧ G.dst (η e) = α (a e))

theorem Ends.sum {α : A → V} {β : B → V} {η : E' → E} {a : E' → A} {b : E' → B} (h : Ends G α β η a b)
    (φ : V → ZMod 2) (e : E') : φ (G.src (η e)) + φ (G.dst (η e)) = φ (α (a e)) + φ (β (b e)) := by
  rcases h e with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  exact add_comm _ _

theorem Ends.independent {α : A → V} {β : B → V} {η : E' → E} {a : E' → A} {b : E' → B} (h : Ends G α β η a b)
    (hα : Function.Injective α) (hβ : Function.Injective β) (hαβ : ∀ i j, α i ≠ β j) (e f : E') :
    Independent G (η e) (η f) ↔ a e ≠ a f ∧ b e ≠ b f := by
  unfold Independent
  rcases h e with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases h f with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rw [h1, h2, h3, h4] <;>
    simp only [ne_eq, hα.eq_iff, hβ.eq_iff, hαβ, (hαβ _ _).symm, not_false_iff, true_and, and_true] <;> exact and_comm

/-- The first condition for a crossing matrix of a bipartite subgraph. -/
theorem form_of_ends {γ : ℕ} {J : E → E → ZMod 2} {α : A → V} {β : B → V} {η : E' → E} {a : E' → A} {b : E' → B} (h : Ends G α β η a b)
    (hJ : HasCrossingForm G γ J) :
    ∃ (wA : A → E' → ZMod 2) (wB : B → E' → ZMod 2) (eA : E' → A → ZMod 2) (eB : E' → B → ZMod 2) (y z : Fin γ → E' → ZMod 2),
      ∀ f g, J (η f) (η g) = wA (a f) g + wB (b f) g + eA f (a g) + eB f (b g) + ∑ i, y i f * z i g := by
  obtain ⟨ρ, ρ', y, z, hform⟩ := hJ
  refine ⟨fun i f => ρ (α i) (η f), fun j f => ρ (β j) (η f), fun e i => ρ' (α i) (η e), fun e j => ρ' (β j) (η e),
    fun i e => y i (η e), fun i f => z i (η f), fun e f => ?_⟩
  have h1 := h.sum (fun x => ρ x (η f)) e
  have h2 := h.sum (fun x => ρ' x (η e)) f
  rw [hform]
  linear_combination h1 + h2

/-- A crossing matrix of a graph gives a crossing matrix for every bipartite subgraph. -/
theorem crossingMatrix_of_ends {γ : ℕ} {J : E → E → ZMod 2} {α : A → V} {β : B → V} {η : E' → E} {a : E' → A} {b : E' → B}
    (h : Ends G α β η a b) (hα : Function.Injective α) (hβ : Function.Injective β) (hαβ : ∀ i j, α i ≠ β j)
    (hη : Function.Injective η) (hJ : IsCrossingMatrix G γ J) : BipartiteCrossingMatrix γ a b fun e f => J (η e) (η f) :=
  ⟨form_of_ends h hJ.form, fun e f h1 h2 => hJ.adjacent _ _ (hη.ne h1) fun h' => ((h.independent hα hβ hαβ e f).mp h').1 h2⟩

end Classes

section Bipartite

variable {A B E : Type} [Fintype A] [Fintype B] [Fintype E]

omit [Fintype A] [Fintype B] [Fintype E] in
/-- The endpoints of the edges of a bipartite graph. -/
theorem exists_ends (G : Graph (A ⊕ B) E) (hG : ∀ e, (G.src e).isLeft ≠ (G.dst e).isLeft) :
    ∃ (a : E → A) (b : E → B), Ends G Sum.inl Sum.inr id a b := by
  have h : ∀ e, ∃ (i : A) (j : B), (G.src e = Sum.inl i ∧ G.dst e = Sum.inr j) ∨
      (G.src e = Sum.inr j ∧ G.dst e = Sum.inl i) := by
    intro e
    have h1 := hG e
    rcases h2 : G.src e with i | j <;> rcases h3 : G.dst e with i' | j' <;> rw [h2, h3] at h1 <;> simp at h1 ⊢
  choose a b h using h
  exact ⟨a, b, h⟩

omit [Fintype A] [Fintype B] [Fintype E] in
theorem Ends.injective {G : Graph (A ⊕ B) E} {a : E → A} {b : E → B} (h : Ends G Sum.inl Sum.inr id a b) :
    ∀ e f, a e = a f → b e = b f → e = f := by
  intro e f h1 h2
  apply G.simple
  rcases h e with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> rcases h f with ⟨h5, h6⟩ | ⟨h5, h6⟩ <;> simp only [id] at h3 h4 h5 h6 <;>
    rw [h3, h4, h5, h6, h1, h2] <;> simp

omit [Fintype A] [Fintype B] in
/-- The number of the entries one for the classes of a bipartite graph. -/
theorem oddCard_ends {G : Graph (A ⊕ B) E} {a : E → A} {b : E → B} (h : Ends G Sum.inl Sum.inr id a b) (J : E → E → ZMod 2) :
    oddCard a b J = oddEntries G J := by
  rw [oddEntries_eq_card, oddCard, Nat.card_eq_fintype_card, Fintype.card_subtype]
  congr 1
  ext ef
  have h1 := h.independent Sum.inl_injective Sum.inr_injective (fun _ _ => Sum.inl_ne_inr) ef.1 ef.2
  simp only [id] at h1
  simp only [mem_filter, mem_univ, true_and, h1, and_assoc]

end Bipartite

section Orientations

variable {V E : Type} {G : Graph V E}

/-- The endpoint of an edge with a direction at which it starts. -/
def dA (G : Graph V E) (f : E × Bool) : V := if f.2 then G.src f.1 else G.dst f.1

/-- The endpoint of an edge with a direction at which it ends. -/
def dB (G : Graph V E) (f : E × Bool) : V := if f.2 then G.dst f.1 else G.src f.1

theorem dA_ne_dB (f : E × Bool) : dA G f ≠ dB G f := by
  unfold dA dB
  cases f.2
  · simpa using (G.loopless f.1).symm
  · simpa using G.loopless f.1

theorem double_injective (f g : E × Bool) (h1 : dA G f = dA G g) (h2 : dB G f = dB G g) : f = g := by
  obtain ⟨e, s⟩ := f
  obtain ⟨e', s'⟩ := g
  have h3 := G.loopless e
  cases s <;> cases s' <;> simp only [dA, dB, ite_true, Bool.false_eq_true, ite_false] at h1 h2
  · rw [G.simple e e' (Or.inl ⟨h2, h1⟩)]
  · obtain rfl := G.simple e e' (Or.inr ⟨h2, h1⟩); exact absurd h2 h3
  · obtain rfl := G.simple e e' (Or.inr ⟨h1, h2⟩); exact absurd h1 h3
  · rw [G.simple e e' (Or.inl ⟨h1, h2⟩)]

variable [Fintype V] [Fintype E]

omit [Fintype V] [Fintype E] in
/-- The edges of the double graph at a vertex. -/
theorem card_fiber (v : V) : Nat.card {f // dA G f = v} = degree G v := by
  unfold OddCrossing.degree
  rw [← Nat.card_coe_set_eq]
  apply Nat.card_congr
  exact
    { toFun := fun f => ⟨f.val.1, by
        have h := f.property
        unfold dA at h
        split_ifs at h
        · exact Or.inl h
        · exact Or.inr h⟩
      invFun := fun e => ⟨(e.val, decide (G.src e.val = v)), by
        unfold dA
        by_cases h : G.src e.val = v
        · simp [h]
        · simp [h]; exact e.property.resolve_left h⟩
      left_inv := by
        rintro ⟨⟨e, s⟩, h⟩
        apply Subtype.ext
        cases s
        · simp only [dA, Bool.false_eq_true, ite_false] at h
          have h1 : G.src e ≠ v := fun h' => G.loopless e (h'.trans h.symm)
          simp [h1]
        · simp only [dA, ite_true] at h
          simp [h]
      right_inv := fun e => rfl }

/-- Twice the number of edges is the sum of the degrees. -/
theorem sum_degree (G : Graph V E) : ∑ v, degree G v = 2 * Fintype.card E := by
  have h1 : Fintype.card (E × Bool) = ∑ v, Fintype.card {f // dA G f = v} := by
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv (dA G)).symm
  rw [Fintype.card_prod, Fintype.card_bool] at h1
  rw [mul_comm, h1]
  apply sum_congr rfl; intro v _
  rw [← card_fiber, Nat.card_eq_fintype_card]

end Orientations

end OddCrossing
