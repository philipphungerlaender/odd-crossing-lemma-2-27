module

public import OddCrossing.Graphs.Matrix
public import OddCrossing.Graphs.Subgraphs
public import OddCrossing.Graphs.GridCount
public import OddCrossing.Graphs.GridLocal

/-!
**The bound for bipartite graphs,** for the matrix of a drawing.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
open Finset Module ConjectureD OAI.Paper170
open scoped BigOperators Classical

namespace OddCrossing

instance (V : Type) [Nonempty V] : Infinite (RatFun V) := Infinite.of_injective _ (IsFractionRing.injective (MvPolynomial V (ZMod 2)) (RatFun V))

variable {V E : Type} {G : Graph V E} [Fintype V] [Fintype E] {J : E → E → ZMod 2}

/-- The matrix of a drawing over the field of the rational functions, with one variable for every vertex. -/
abbrev ratCross (hJ : IsCrossingMatrix G J) : Cross (RatFun V) G := crossOf (algebraMap (ZMod 2) (RatFun V)) hJ

/-- **The form of the tournament at a vertex is nondegenerate.** This is Conjecture D. -/
theorem ratCross_radical (hJ : IsCrossingMatrix G J) (b : V) {a : ℕ} (hd : a + 2 ≤ Fintype.card (G.IncidentEdge b)) :
    radical (fun f : G.IncidentEdge b => (var (other G b f.val) : RatFun V)) (fun e f => (ratCross hJ).J e.val f.val = 1) (a + 1)
      (Fintype.card (G.IncidentEdge b) - a - 2) = ⊥ := by
  refine radical_var_eq_bot (j := fun f : G.IncidentEdge b => other G b f.val) (fun e f h => Subtype.ext (other_inj e.property f.property h))
    (fun e f hef => ?_) (by omega)
  have h1 := crossOf_adjacent (algebraMap (ZMod 2) (RatFun V)) hJ b e.val f.val e.property f.property fun h => hef (Subtype.ext h.symm)
  rcases crossOf_zero_or_one (algebraMap (ZMod 2) (RatFun V)) hJ e.val f.val with h2 | h2 <;>
    rcases crossOf_zero_or_one (algebraMap (ZMod 2) (RatFun V)) hJ f.val e.val with h3 | h3 <;> rw [h2, h3] at h1 ⊢ <;> simp at h1 ⊢

/-- Bipartite graphs in which every vertex of the second class has degree at least `a + 2`. -/
theorem odd_count_bipartite (hJ : IsCrossingMatrix G J) {c : V → Bool} (hc : ∀ e, c (G.src e) ≠ c (G.dst e)) (a q : ℕ)
    (hdeg : ∀ v, c v = false → a + 2 ≤ Fintype.card (G.IncidentEdge v)) (hm : a + 1 < (univ.filter fun v => c v = true).card) :
    2 * (((a + 1) * (q + 1) : ℤ) * ((Fintype.card E : ℤ) - (q + 2) * (univ.filter fun v => c v = true).card -
      (a + 2) * (univ.filter fun v => c v = false).card + (a + 2) * (q + 2))) ≤ oddEntries G J := by
  have : Nonempty V := by
    obtain ⟨v, -⟩ := card_pos.mp (show 0 < (univ.filter fun v => c v = true).card by omega)
    exact ⟨v⟩
  obtain ⟨ω, hω⟩ := exists_potential (algebraMap (ZMod 2) (RatFun V)) hJ
  have h1 := Grid.count_of_kernel (ratCross hJ) hω hc a q hm (t := var) var_injective
    (Grid.kernel_of_radical (ratCross hJ) CharTwo.two_eq_zero (crossOf_zero_or_one _ hJ) var_injective (fun _ => mem_cycles.mp) hω hc hdeg
      (fun b hb => ratCross_radical hJ b (hdeg b hb)) q)
  rw [crossOf_pairing] at h1
  push_cast at h1
  exact h1

/-- The same for all bipartite graphs with at least `a + 2` vertices in the first class. A vertex of the second class with degree at most `a + 1` can be
deleted. -/
theorem odd_induced_bipartite (hJ : IsCrossingMatrix G J) {c : V → Bool} (hc : ∀ e, c (G.src e) ≠ c (G.dst e)) (a q : ℕ) :
    ∀ n, ∀ S : Finset V, S.card = n → a + 2 ≤ classCard c S true →
    2 * (((a + 1) * (q + 1) : ℤ) * ((Fintype.card (Inside G S) : ℤ) - (q + 2) * classCard c S true - (a + 2) * classCard c S false + (a + 2) * (q + 2))) ≤
      oddEntries G J := by
  intro n
  induction n with
  | zero =>
    intro S hS h
    have : classCard c S true = 0 := by unfold classCard; rw [card_eq_zero.mp hS]; simp
    omega
  | succ n ih =>
    intro S hS hT
    let c' : {v // v ∈ S} → Bool := fun v => c v.val
    have hc' : ∀ e, c' ((induced G S).src e) ≠ c' ((induced G S).dst e) := fun e => hc e.val
    by_cases hdeg : ∀ v, c' v = false → a + 2 ≤ Fintype.card ((induced G S).IncidentEdge v)
    · have h0 : ∀ e : Inside G S, G.src e.val = ((induced G S).src e).val ∧ G.dst e.val = ((induced G S).dst e).val := fun _ => ⟨rfl, rfl⟩
      have h1 := odd_count_bipartite (hJ.subgraph (G' := induced G S) Subtype.val_injective Subtype.val_injective h0) hc' a q
        (fun v hv => by have := hdeg v hv; convert this) (by rw [card_class_coe]; omega)
      rw [card_class_coe, card_class_coe] at h1
      have h2 := oddEntries_subgraph_le (G := G) (G' := induced G S) (J := J) Subtype.val_injective Subtype.val_injective h0
      have h3 : ((oddEntries (induced G S) fun e f => J e.val f.val : ℕ) : ℤ) ≤ oddEntries G J := by exact_mod_cast h2
      exact h1.trans h3
    · push Not at hdeg
      obtain ⟨v, hv, hd⟩ := hdeg
      have hcard : (S.erase v.val).card = n := by rw [card_erase_of_mem v.property, hS]; rfl
      have h3 := classCard_erase c S v.property true
      have h4 := classCard_erase c S v.property false
      have h5 := card_inside_erase (G := G) S v
      have hcv : c v.val = false := hv
      rw [hcv] at h3 h4
      simp only [Bool.false_eq_true, reduceIte, add_zero] at h3 h4
      have h6 := ih (S.erase v.val) hcard (by omega)
      refine le_trans ?_ h6
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h8 : (Fintype.card (Inside G S) : ℤ) ≤ Fintype.card (Inside G (S.erase v.val)) + (a + 1) := by
        exact_mod_cast (by omega : Fintype.card (Inside G S) ≤ Fintype.card (Inside G (S.erase v.val)) + (a + 1))
      rw [← h3, ← h4]; push_cast; linarith

/-- A bipartite graph has at most `m n` edges. -/
theorem card_inside_le {c : V → Bool} (hc : ∀ e, c (G.src e) ≠ c (G.dst e)) (S : Finset V) :
    Fintype.card (Inside G S) ≤ classCard c S true * classCard c S false := by
  unfold classCard
  rw [← card_product, ← card_univ]
  apply card_le_card_of_injOn (fun e => (Grid.ea G c e.val true, Grid.ea G c e.val false))
  · intro e _
    have h1 : ∀ σ, Grid.ea G c e.val σ ∈ S := by
      intro σ; unfold Grid.ea; split_ifs
      · exact e.property.1
      · exact e.property.2
    simp only [coe_product, Set.mem_prod, mem_coe, mem_filter]
    exact ⟨⟨h1 _, Grid.ea_class hc _ _⟩, ⟨h1 _, Grid.ea_class hc _ _⟩⟩
  · intro e _ f _ h
    have h1 : Grid.ea G c e.val true = Grid.ea G c f.val true := congrArg Prod.fst h
    have h2 : Grid.ea G c e.val false = Grid.ea G c f.val false := congrArg Prod.snd h
    apply Subtype.ext
    apply G.simple
    have he := hc e.val
    have hf := hc f.val
    unfold Grid.ea at h1 h2
    cases he1 : c (G.src e.val) <;> cases hf1 : c (G.src f.val) <;> rw [he1, hf1] at h1 h2 <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false] at h1 h2
    · left; exact ⟨h2, h1⟩
    · right; exact ⟨h2, h1⟩
    · right; exact ⟨h1, h2⟩
    · left; exact ⟨h1, h2⟩

/-- **All bipartite graphs, arbitrary drawings,** as an inequality for integers. -/
theorem odd_bound_classes (hJ : IsCrossingMatrix G J) {c : V → Bool} (hc : ∀ e, c (G.src e) ≠ c (G.dst e))
    (p q : ℕ) (h : p < classCard c univ true ∨ q < classCard c univ false) :
    2 * ((p * q : ℤ) * ((Fintype.card E : ℤ) - (q + 1) * classCard c univ true - (p + 1) * classCard c univ false + (p + 1) * (q + 1))) ≤
      oddEntries G J := by
  have hE' : Fintype.card (Inside G univ) = Fintype.card E :=
    Fintype.card_congr (Equiv.subtypeUnivEquiv (fun e => ⟨mem_univ _, mem_univ _⟩))
  have hcr : (0 : ℤ) ≤ oddEntries G J := by positivity
  rcases p with - | a
  · simp
  rcases q with - | q
  · simp
  by_cases h2 : a + 2 ≤ classCard c univ true
  · have h1 := odd_induced_bipartite hJ hc a q (univ : Finset V).card univ rfl h2
    rw [hE'] at h1
    push_cast at h1 ⊢
    have e1 : (q : ℤ) + 1 + 1 = q + 2 := by ring
    have e2 : (a : ℤ) + 1 + 1 = a + 2 := by ring
    rw [e1, e2]
    exact h1
  · -- the left-hand side is not positive
    have h3 : q + 1 < classCard c univ false := h.resolve_left (by omega)
    have hE : (Fintype.card E : ℤ) ≤ classCard c univ true * classCard c univ false := by rw [← hE']; exact_mod_cast card_inside_le hc univ
    set m := classCard c univ true with hm
    set n := classCard c univ false with hn
    have h4 : (Fintype.card E : ℤ) - ((q + 1 : ℕ) + 1) * m - ((a + 1 : ℕ) + 1) * n + ((a + 1 : ℕ) + 1) * ((q + 1 : ℕ) + 1) ≤ 0 := by
      have h5 : ((q + 1 : ℕ) : ℤ) + 1 ≤ n := by exact_mod_cast h3
      have h6 : (m : ℤ) ≤ ((a + 1 : ℕ) : ℤ) + 1 := by exact_mod_cast (by omega : m ≤ a + 1 + 1)
      nlinarith [mul_nonneg (sub_nonneg.mpr h5) (sub_nonneg.mpr h6)]
    have h5 := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℤ) ≤ ((a + 1 : ℕ) : ℤ) * ((q + 1 : ℕ) : ℤ) by positivity) h4
    linarith

/-- **Bipartite graphs.** Let `J` be the matrix of a drawing, and let `m` and `n` be the numbers of vertices in the two classes. -/
theorem odd_bound_bipartite {A B E : Type} [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E) (hG : ∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft)
    {J : E → E → ZMod 2} (hJ : IsCrossingMatrix G J) {m n e : ℝ} (hm : m = Fintype.card A) (hn : n = Fintype.card B) (he : e = Fintype.card E)
    (p q : ℕ) (h : p < Fintype.card A ∨ q < Fintype.card B) :
    p * q * (e - (q + 1) * m - (p + 1) * n + (p + 1) * (q + 1)) ≤ (oddEntries G J : ℝ) / 2 := by
  obtain ⟨hA, hB⟩ := classCard_sum A B
  have h1 := odd_bound_classes hJ (c := Sum.isLeft) hG p q (by rw [hA, hB]; exact h)
  rw [hA, hB] at h1
  have h2 : (2 : ℝ) * ((p * q : ℝ) * ((Fintype.card E : ℝ) - (q + 1) * Fintype.card A - (p + 1) * Fintype.card B + (p + 1) * (q + 1))) ≤
      oddEntries G J := by exact_mod_cast h1
  rw [hm, hn, he]
  linarith

end OddCrossing
