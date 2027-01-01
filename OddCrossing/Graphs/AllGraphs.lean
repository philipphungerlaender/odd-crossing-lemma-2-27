module

public import OddCrossing.Graphs.Bipartite
public import OddCrossing.Graphs.Count
public import OddCrossing.Graphs.LinesLocal

/-!
**The bound for all graphs,** for the matrix of a drawing.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
open Finset Module ConjectureD OAI.Paper170
open scoped BigOperators Classical

namespace OddCrossing

variable {V E : Type} {G : Graph V E} [Fintype V] [Fintype E] {J : E → E → ZMod 2}

/-- Graphs in which every vertex has degree at least `m + 2`. -/
theorem odd_count (hJ : IsCrossingMatrix G J) {m : ℕ}
    (hdeg : ∀ v, m + 2 ≤ Fintype.card (G.IncidentEdge v)) (hn : m + 2 < Fintype.card V) :
    2 * (((m + 2).choose 2 : ℕ) * ((Fintype.card E : ℤ) - (m + 3) * Fintype.card V + ((m + 4).choose 2 : ℕ))) ≤
      oddEntries G J := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨ω, hω⟩ := exists_potential (algebraMap (ZMod 2) (RatFun V)) hJ
  have h1 := (ratCross hJ).count hω m hn (t := var) var_injective
    (kernel_of_radical (ratCross hJ) CharTwo.two_eq_zero (crossOf_zero_or_one _ hJ) var_injective (fun _ => mem_cycles.mp) hω m hdeg
      fun k hk v => ratCross_radical hJ v (by have := hdeg v; omega))
  rwa [crossOf_pairing] at h1

/-- The same for all graphs with at least `m + 3` vertices. A vertex with degree at most `m + 1` can be deleted. -/
theorem odd_induced (hJ : IsCrossingMatrix G J) {m : ℕ} :
    ∀ n, ∀ S : Finset V, S.card = n → m + 3 ≤ n →
    2 * (((m + 2).choose 2 : ℕ) * ((Fintype.card (Inside G S) : ℤ) - (m + 3) * S.card + ((m + 4).choose 2 : ℕ))) ≤
      oddEntries G J := by
  intro n
  induction n with
  | zero => intro S _ h; omega
  | succ n ih =>
    intro S hS hn
    have hV : Fintype.card {v // v ∈ S} = S.card := Fintype.card_coe S
    rcases Nat.lt_or_ge (m + 3) (n + 1) with h | h
    · by_cases hdeg : ∀ v, m + 2 ≤ Fintype.card ((induced G S).IncidentEdge v)
      · have h0 : ∀ e : Inside G S, G.src e.val = ((induced G S).src e).val ∧ G.dst e.val = ((induced G S).dst e).val := fun _ => ⟨rfl, rfl⟩
        have h1 := odd_count (hJ.subgraph (G' := induced G S) Subtype.val_injective Subtype.val_injective h0) (fun v => by convert hdeg v)
          (by rw [hV]; omega)
        rw [hV] at h1
        have h2 := oddEntries_subgraph_le (G := G) (G' := induced G S) (J := J) Subtype.val_injective Subtype.val_injective h0
        have h3 : ((oddEntries (induced G S) fun e f => J e.val f.val : ℕ) : ℤ) ≤ oddEntries G J := by exact_mod_cast h2
        exact h1.trans h3
      · push Not at hdeg
        obtain ⟨v, hv⟩ := hdeg
        have hc : (S.erase v.val).card = n := by rw [card_erase_of_mem v.property, hS]; rfl
        have h1 := ih (S.erase v.val) hc (by omega)
        have h2 := card_inside_erase (G := G) S v
        refine le_trans ?_ h1
        rw [hc, hS]
        have h3 : (Fintype.card (Inside G S) : ℤ) ≤ Fintype.card (Inside G (S.erase v.val)) + (m + 3) := by
          exact_mod_cast (by omega : Fintype.card (Inside G S) ≤ Fintype.card (Inside G (S.erase v.val)) + (m + 3))
        have h4 : (0 : ℤ) ≤ ((m + 2).choose 2 : ℕ) := Nat.cast_nonneg _
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply mul_le_mul_of_nonneg_left _ h4
        push_cast
        linarith
    · have hn' : S.card = m + 3 := by omega
      have h1 := card_edges_le' (induced G S)
      rw [hV, hn'] at h1
      have h2 := choose_identity (m + 2)
      have h3 : (Fintype.card (Inside G S) : ℤ) ≤ ((m + 3).choose 2 : ℕ) := by exact_mod_cast h1
      have h4 : (0 : ℤ) ≤ ((m + 2).choose 2 : ℕ) := Nat.cast_nonneg _
      have h5 : (Fintype.card (Inside G S) : ℤ) - (m + 3) * S.card + ((m + 4).choose 2 : ℕ) ≤ 0 := by
        rw [hn']; push_cast at h2 h3 ⊢; linarith
      have h6 := mul_nonpos_of_nonneg_of_nonpos h4 h5
      have h7 : (0 : ℤ) ≤ oddEntries G J := by positivity
      linarith

/-- **All graphs, arbitrary drawings,** as an inequality for integers. -/
theorem odd_bound_all (hJ : IsCrossingMatrix G J) {r : ℕ} (h : r < Fintype.card V) :
    2 * ((r.choose 2 : ℕ) * ((Fintype.card E : ℤ) - (r + 1) * Fintype.card V + ((r + 2).choose 2 : ℕ))) ≤
      oddEntries G J := by
  match r, h with
  | 0, _ => simp
  | 1, _ => simp
  | m + 2, h =>
    have h1 := odd_induced (m := m) hJ (Fintype.card V) univ card_univ (by omega)
    have h3 : Fintype.card (Inside G univ) = Fintype.card E :=
      Fintype.card_congr (Equiv.subtypeUnivEquiv (fun e => ⟨mem_univ _, mem_univ _⟩))
    rw [h3, card_univ] at h1
    push_cast at h1 ⊢
    linarith

/-- **All graphs.** Let `J` be the matrix of a drawing. -/
theorem odd_bound {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) {J : E → E → ZMod 2} (hJ : IsCrossingMatrix G J) {n e : ℝ}
    (hn : n = Fintype.card V) (he : e = Fintype.card E) (r : ℕ) (h : r < Fintype.card V) :
    r.choose 2 * (e - (r + 1) * n + (r + 2).choose 2) ≤ (oddEntries G J : ℝ) / 2 := by
  have h2 : (2 : ℝ) * ((r.choose 2 : ℕ) * ((Fintype.card E : ℝ) - (r + 1) * Fintype.card V + ((r + 2).choose 2 : ℕ))) ≤ oddEntries G J := by
    exact_mod_cast odd_bound_all hJ h
  rw [hn, he]
  linarith

end OddCrossing
