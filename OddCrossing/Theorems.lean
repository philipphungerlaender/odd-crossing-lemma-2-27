module

public import OddCrossing.Drawing.Matrix
public import OddCrossing.Graphs.AllGraphs

/-!
**The two main inequalities** for the independent odd crossing number. We take the matrix of a best drawing and apply the bounds for matrices.
-/

@[expose] public section

noncomputable section
open OAI.Paper170

namespace OddCrossing

/-- **The bound for all graphs** with `n` vertices and `e` edges. -/
theorem all_graphs {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) {n e : ℝ} (hn : n = Fintype.card V) (he : e = Fintype.card E)
    (r : ℕ) (hr : r < Fintype.card V) : r.choose 2 * (e - (r + 1) * n + (r + 2).choose 2) ≤ independentOddCrossingNumber G := by
  obtain ⟨J, hJ, hw⟩ := exists_best_matrix G
  rw [← hw]
  exact odd_bound G hJ hn he r hr

/-- **The bound for bipartite graphs** with `m` and `n` vertices in the two classes and `e` edges. Every edge has one endpoint in `A` and one endpoint in `B` (`hG`). -/
theorem bipartite_graphs {A B E : Type} [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E) (hG : ∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft)
    {m n e : ℝ} (hm : m = Fintype.card A) (hn : n = Fintype.card B) (he : e = Fintype.card E) (p q : ℕ)
    (h : p < Fintype.card A ∨ q < Fintype.card B) :
    p * q * (e - (q + 1) * m - (p + 1) * n + (p + 1) * (q + 1)) ≤ independentOddCrossingNumber G := by
  obtain ⟨J, hJ, hw⟩ := exists_best_matrix G
  rw [← hw]
  exact odd_bound_bipartite G hG hJ hm hn he p q h

/-- The independent odd crossing number is at most the crossing number. -/
theorem independentOddCrossingNumber_le {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) :
    independentOddCrossingNumber G ≤ ordinaryCrossingNumber G := by
  obtain ⟨D₀⟩ := exists_drawing G
  obtain ⟨D, hD⟩ : ∃ D : AdmissibleDrawing G, crossingCount D = ordinaryCrossingNumber G :=
    Nat.sInf_mem (Set.range_nonempty_iff_nonempty.mpr ⟨D₀⟩)
  rw [← hD]
  exact (Nat.sInf_le (Set.mem_range_self D)).trans (independentOddCount_le D)

end OddCrossing
