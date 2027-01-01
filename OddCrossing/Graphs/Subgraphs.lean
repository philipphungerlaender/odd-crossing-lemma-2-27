module

public import Mathlib.Data.Sym.Card
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.LinearCombination
public import OddCrossing.Graphs.Vertex

/-!
Subgraphs of a graph, the matrices of their drawings, and the numbers of edges.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
open Finset Module OAI.Paper170
open scoped BigOperators Classical

namespace OddCrossing

/-! ### Subgraphs -/

section Subgraph

variable {V E V' E' : Type} {G : Graph V E} {G' : Graph V' E'} {φ : V' → V} {ψ : E' → E} (hφ : Function.Injective φ) (hψ : Function.Injective ψ)
  (h : ∀ e, G.src (ψ e) = φ (G'.src e) ∧ G.dst (ψ e) = φ (G'.dst e)) {J : E → E → ZMod 2}

include hφ h in
theorem independent_subgraph (e f : E') : Independent G' e f ↔ Independent G (ψ e) (ψ f) := by
  unfold Independent
  rw [(h e).1, (h e).2, (h f).1, (h f).2]
  simp only [ne_eq, hφ.eq_iff]

include hφ hψ h in
theorem oddEntries_subgraph_le [Fintype E] : (oddEntries G' fun e f => J (ψ e) (ψ f)) ≤ oddEntries G J :=
  Set.ncard_le_ncard_of_injOn (fun ef => (ψ ef.1, ψ ef.2)) (fun _ h1 => ⟨(independent_subgraph hφ h _ _).mp h1.1, h1.2⟩)
    (fun _ _ _ _ h1 => Prod.ext (hψ (congrArg Prod.fst h1)) (hψ (congrArg Prod.snd h1))) (Set.toFinite _)

include hφ hψ h in
/-- The matrix of a drawing gives a matrix for every subgraph. -/
theorem IsCrossingMatrix.subgraph (hJ : IsCrossingMatrix G J) : IsCrossingMatrix G' fun e f => J (ψ e) (ψ f) := by
  obtain ⟨ρ, ρ', h1⟩ := hJ.form
  refine ⟨⟨fun v f => ρ (φ v) (ψ f), fun v e => ρ' (φ v) (ψ e), fun e f => ?_⟩, fun e f h2 => hJ.symm _ _ ((independent_subgraph hφ h e f).mp h2),
    fun e f hef h2 => hJ.adjacent _ _ (hψ.ne hef) fun h3 => h2 ((independent_subgraph hφ h e f).mpr h3)⟩
  beta_reduce
  rw [h1, (h e).1, (h e).2, (h f).1, (h f).2]

end Subgraph

/-! ### Induced subgraphs -/

section Induced

variable {V E : Type} [Fintype V] [Fintype E]

/-- The edges with both endpoints in `S`. -/
abbrev Inside (G : Graph V E) (S : Finset V) := {e : E // G.src e ∈ S ∧ G.dst e ∈ S}

/-- The induced subgraph. -/
def induced (G : Graph V E) (S : Finset V) : Graph {v // v ∈ S} (Inside G S) where
  src e := ⟨G.src e.val, e.property.1⟩
  dst e := ⟨G.dst e.val, e.property.2⟩
  loopless e h := G.loopless e.val (congrArg Subtype.val h)
  simple e f h := by
    apply Subtype.ext
    apply G.simple
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩
    · right; exact ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩

variable {G : Graph V E} {S : Finset V}

theorem induced_at (v : {v // v ∈ S}) (e : Inside G S) : At (induced G S) v e ↔ At G v.val e.val := by
  unfold At
  constructor
  · rintro (h | h)
    · left; exact congrArg Subtype.val h
    · right; exact congrArg Subtype.val h
  · rintro (h | h)
    · left; exact Subtype.ext h
    · right; exact Subtype.ext h

/-- Deleting a vertex. -/
theorem card_inside_erase (S : Finset V) (v : {v // v ∈ S}) :
    Fintype.card (Inside G S) ≤ Fintype.card (Inside G (S.erase v.val)) +
      Fintype.card ((induced G S).IncidentEdge v) := by
  rw [← Fintype.card_sum]
  let g : Inside G S → Inside G (S.erase v.val) ⊕ (induced G S).IncidentEdge v := fun e =>
    if h : At (induced G S) v e then Sum.inr ⟨e, h⟩ else Sum.inl ⟨e.val, by
      rw [induced_at] at h
      unfold At at h
      push Not at h
      exact ⟨mem_erase.mpr ⟨h.1, e.property.1⟩, mem_erase.mpr ⟨h.2, e.property.2⟩⟩⟩
  apply Fintype.card_le_of_injective g
  intro e f h
  simp only [g] at h
  split_ifs at h with h1 h2 h2
  · exact congrArg Subtype.val (Sum.inr_injective h)
  · exact Subtype.ext (congrArg (fun i : Inside G (S.erase v.val) => i.val) (Sum.inl_injective h))

/-- The number of vertices of a class in `S`. -/
def classCard (c : V → Bool) (S : Finset V) (σ : Bool) : ℕ := (S.filter fun v => c v = σ).card

theorem card_class_coe (c : V → Bool) (S : Finset V) (σ : Bool) :
    (univ.filter fun v : {v // v ∈ S} => c v.val = σ).card = classCard c S σ := by
  unfold classCard
  rw [← card_map (Function.Embedding.subtype fun v => v ∈ S)]
  congr 1
  ext v
  simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.subtype_apply, Subtype.exists,
    exists_and_left, exists_prop, exists_eq_right_right]
  tauto

theorem classCard_erase (c : V → Bool) (S : Finset V) {v : V} (hv : v ∈ S) (σ : Bool) :
    classCard c (S.erase v) σ + (if c v = σ then 1 else 0) = classCard c S σ := by
  unfold classCard
  rw [filter_erase]
  split_ifs with h
  · have h1 : v ∈ S.filter fun v => c v = σ := mem_filter.mpr ⟨hv, h⟩
    rw [card_erase_of_mem h1]
    have := card_pos.mpr ⟨v, h1⟩
    omega
  · have h1 : v ∉ S.filter fun v => c v = σ := fun h' => h (mem_filter.mp h').2
    rw [erase_eq_of_notMem h1, add_zero]

/-- The number of vertices of the two classes of a sum type. -/
theorem classCard_sum (A B : Type) [Fintype A] [Fintype B] :
    classCard (V := A ⊕ B) Sum.isLeft univ true = Fintype.card A ∧ classCard (V := A ⊕ B) Sum.isLeft univ false = Fintype.card B := by
  constructor
  · have h0 : (univ.filter fun v : A ⊕ B => v.isLeft = true) = univ.map Function.Embedding.inl := by
      ext v; cases v <;> simp
    unfold classCard
    rw [h0, card_map, card_univ]
  · have h0 : (univ.filter fun v : A ⊕ B => v.isLeft = false) = univ.map Function.Embedding.inr := by
      ext v; cases v <;> simp
    unfold classCard
    rw [h0, card_map, card_univ]

end Induced

/-! ### The number of edges -/

section Edges

theorem choose_identity (r : ℕ) : ((r + 1).choose 2 : ℤ) - (r + 1) * (r + 1) + ((r + 2).choose 2 : ℕ) = 0 := by
  have h1 : (r + 2).choose 2 = (r + 1) + (r + 1).choose 2 := by
    rw [Nat.choose_succ_succ' (r + 1) 1, Nat.choose_one_right]
  have h2 : 2 * (r + 1).choose 2 = (r + 1) * r := by
    rw [Nat.choose_two_right, Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self (r + 1)), Nat.add_sub_cancel]
  have h3 : 2 * (((r + 1).choose 2 : ℕ) : ℤ) = (r + 1) * r := by exact_mod_cast h2
  rw [h1]; push_cast
  linarith

/-- A simple graph with `n` vertices has at most `n choose 2` edges. -/
theorem card_edges_le' {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) :
    Fintype.card E ≤ (Fintype.card V).choose 2 := by
  rw [← Sym2.card_subtype_not_diag]
  apply Fintype.card_le_of_injective
    (fun e => (⟨s(G.src e, G.dst e), by rw [Sym2.mk_isDiag_iff]; exact G.loopless e⟩ :
      {a : Sym2 V // ¬a.IsDiag}))
  intro e f h
  apply G.simple
  have h1 := congrArg Subtype.val h
  exact Sym2.eq_iff.mp h1

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}

/-- The two endpoints of an edge, in one of the two orders. -/
def ends (G : Graph V E) (x : E × Bool) : V × V := if x.2 then (G.src x.1, G.dst x.1) else (G.dst x.1, G.src x.1)

theorem ends_injective (G : Graph V E) : Function.Injective (ends G) := by
  rintro ⟨e, s⟩ ⟨f, t⟩ h
  cases s <;> cases t <;> simp only [ends, ite_true, Bool.false_eq_true, ite_false, Prod.mk.injEq] at h
  · rw [G.simple e f (Or.inl ⟨h.2, h.1⟩)]
  · have h1 := G.simple e f (Or.inr ⟨h.2, h.1⟩)
    rw [h1] at h
    exact absurd h.1.symm (G.loopless f)
  · have h1 := G.simple e f (Or.inr ⟨h.1, h.2⟩)
    rw [h1] at h
    exact absurd h.1 (G.loopless f)
  · rw [G.simple e f (Or.inl h)]

theorem card_offDiag_real : ((#(univ : Finset V).offDiag : ℕ) : ℝ) = Fintype.card V * ((Fintype.card V : ℝ) - 1) := by
  rw [offDiag_card, card_univ, Nat.cast_sub (Nat.le_mul_self _)]
  push_cast; ring

/-- Twice the number of edges is at most `n * (n - 1)`. -/
theorem two_mul_edges_le (G : Graph V E) : 2 * (Fintype.card E : ℝ) ≤ Fintype.card V * ((Fintype.card V : ℝ) - 1) := by
  have h1 : (univ.image (ends G)) ⊆ (univ : Finset V).offDiag := by
    intro x hx
    obtain ⟨⟨e, s⟩, -, rfl⟩ := mem_image.mp hx
    refine mem_offDiag.mpr ⟨mem_univ _, mem_univ _, ?_⟩
    cases s
    · exact (G.loopless e).symm
    · exact G.loopless e
  have h2 := card_le_card h1
  rw [card_image_of_injective _ (ends_injective G), card_univ, Fintype.card_prod, Fintype.card_bool] at h2
  rw [← card_offDiag_real]
  have h3 : ((Fintype.card E * 2 : ℕ) : ℝ) ≤ ((#(univ : Finset V).offDiag : ℕ) : ℝ) := Nat.cast_le.mpr h2
  push_cast at h3 ⊢
  linarith

/-- A complete graph has `n * (n - 1) / 2` edges. -/
theorem complete_edges (hG : ∀ u v, u ≠ v → Adjacent G u v) : (Fintype.card E : ℝ) = Fintype.card V * ((Fintype.card V : ℝ) - 1) / 2 := by
  refine le_antisymm (by linarith [two_mul_edges_le G]) ?_
  have h1 : (univ : Finset V).offDiag ⊆ univ.image (ends G) := by
    rintro ⟨u, v⟩ h
    obtain ⟨e, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ := hG u v (mem_offDiag.mp h).2.2
    · exact mem_image.mpr ⟨(e, true), mem_univ _, by simp [ends, h2, h3]⟩
    · exact mem_image.mpr ⟨(e, false), mem_univ _, by simp [ends, h2, h3]⟩
  have h2 := card_le_card h1
  rw [card_image_of_injective _ (ends_injective G), card_univ, Fintype.card_prod, Fintype.card_bool] at h2
  have h3 : ((#(univ : Finset V).offDiag : ℕ) : ℝ) ≤ ((Fintype.card E * 2 : ℕ) : ℝ) := Nat.cast_le.mpr h2
  rw [card_offDiag_real] at h3
  push_cast at h3
  linarith

end Edges

section BipartiteEdges

variable {A B E : Type} [Fintype A] [Fintype B] [Fintype E] {G : Graph (A ⊕ B) E}

omit [Fintype A] [Fintype B] [Fintype E] in
/-- The endpoints of an edge in the two classes. -/
theorem exists_endpoints (hG : ∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft) (f : E) :
    ∃ x : A × B, (G.src f = Sum.inl x.1 ∧ G.dst f = Sum.inr x.2) ∨ (G.src f = Sum.inr x.2 ∧ G.dst f = Sum.inl x.1) := by
  have h1 := hG f
  rcases h2 : G.src f with a | b <;> rcases h3 : G.dst f with a' | b' <;> rw [h2, h3] at h1
  · exact absurd rfl h1
  · exact ⟨(a, b'), Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨(a', b), Or.inr ⟨rfl, rfl⟩⟩
  · exact absurd rfl h1

/-- A bipartite graph has at most `m * n` edges. -/
theorem card_edges_bipartite (hG : ∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft) : (Fintype.card E : ℝ) ≤ Fintype.card A * Fintype.card B := by
  choose φ hφ using exists_endpoints hG
  have h1 : Fintype.card E ≤ Fintype.card (A × B) := by
    refine Fintype.card_le_of_injective φ fun e f hef => G.simple e f ?_
    have he := hφ e
    have hf := hφ f
    rw [← hef] at hf
    rcases he with he | he <;> rcases hf with hf | hf
    · exact Or.inl ⟨he.1.trans hf.1.symm, he.2.trans hf.2.symm⟩
    · exact Or.inr ⟨he.1.trans hf.2.symm, he.2.trans hf.1.symm⟩
    · exact Or.inr ⟨he.1.trans hf.2.symm, he.2.trans hf.1.symm⟩
    · exact Or.inl ⟨he.1.trans hf.1.symm, he.2.trans hf.2.symm⟩
  rw [Fintype.card_prod] at h1
  exact_mod_cast h1

/-- A complete bipartite graph has `m * n` edges. -/
theorem complete_bipartite_edges (hG : ∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft) (hc : ∀ a b, Adjacent G (Sum.inl a) (Sum.inr b)) :
    (Fintype.card E : ℝ) = Fintype.card A * Fintype.card B := by
  refine le_antisymm (card_edges_bipartite hG) ?_
  choose φ hφ using fun x : A × B => hc x.1 x.2
  have h1 : Fintype.card (A × B) ≤ Fintype.card E := by
    refine Fintype.card_le_of_injective φ fun x y h => ?_
    have h2 := hφ x
    rw [h] at h2
    rcases h2 with h2 | h2 <;> rcases hφ y with h3 | h3 <;> rw [h2.1, h2.2] at h3
    · exact Prod.ext (Sum.inl_injective h3.1) (Sum.inr_injective h3.2)
    · exact absurd h3.1 Sum.inl_ne_inr
    · exact absurd h3.1 Sum.inr_ne_inl
    · exact Prod.ext (Sum.inl_injective h3.2) (Sum.inr_injective h3.1)
  rw [Fintype.card_prod] at h1
  exact_mod_cast h1

end BipartiteEdges

end OddCrossing
