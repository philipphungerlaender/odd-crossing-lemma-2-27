module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import OddCrossing.Drawing.Exists
public import OddCrossing.Drawing.Parity

/-! **The matrix of a drawing.** Every drawing of a graph in the plane gives a matrix with the properties in `IsCrossingMatrix`. The independent odd crossing number is attained,
and it is at most the crossing number. -/

@[expose] public section

noncomputable section
open Finset OAI.Paper170
open scoped Classical

namespace OddCrossing

variable {V E : Type} {G : Graph V E}

theorem crossings_comm (D : AdmissibleDrawing G) (e f : E) : crossings D e f = crossings D f e := by
  unfold crossings; rw [Set.inter_comm]

theorem Independent.symm {e f : E} (h : Independent G e f) : Independent G f e :=
  ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩

/-- For a symmetric relation every unordered pair gives two ordered pairs. -/
theorem card_ordered_pairs [Fintype E] {R : E → E → Prop} (hs : ∀ e f, R e f → R f e) (hi : ∀ e, ¬R e e) :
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

theorem two_mul_independentOddCount [Fintype E] (D : AdmissibleDrawing G) :
    Nat.card {ef : E × E // Independent G ef.1 ef.2 ∧ Odd (crossings D ef.1 ef.2)} = 2 * independentOddCount D :=
  card_ordered_pairs (R := fun e f => Independent G e f ∧ Odd (crossings D e f))
    (fun e f h => ⟨h.1.symm, by rw [crossings_comm]; exact h.2⟩) fun e h => h.1.1 rfl

/-- The independent odd crossing number is attained. -/
theorem exists_independentOddCount [Fintype V] [Fintype E] (G : Graph V E) :
    ∃ D : AdmissibleDrawing G, independentOddCount D = independentOddCrossingNumber G := by
  obtain ⟨D₀⟩ := exists_drawing G
  exact Nat.sInf_mem (Set.range_nonempty_iff_nonempty.mpr ⟨D₀⟩)

/-- Different pairs of edges cross in different points. So a drawing has at least as many crossings as independent pairs of edges that cross an odd
number of times. -/
theorem independentOddCount_le [Fintype E] (D : AdmissibleDrawing G) : independentOddCount D ≤ crossingCount D := by
  have h1 : ∀ P ∈ oddPairs D, ∃ z ∈ crossingPoints D.toContinuousDrawing, ∀ g ∈ P, z ∈ edgeInterior D.toContinuousDrawing g := by
    rintro _ ⟨e, f, rfl, h, hodd⟩
    have h2 : (edgeInterior D.toContinuousDrawing e ∩ edgeInterior D.toContinuousDrawing f).Nonempty := by
      by_contra h3
      rw [Set.not_nonempty_iff_eq_empty] at h3
      unfold crossings at hodd
      rw [h3, Set.ncard_empty] at hodd
      exact absurd hodd (by decide)
    obtain ⟨z, hz⟩ := h2
    refine ⟨z, ⟨e, f, fun h' => h.1 (by rw [h']), hz.1, hz.2⟩, fun g hg => ?_⟩
    rcases Sym2.mem_iff.mp hg with rfl | rfl
    · exact hz.1
    · exact hz.2
  choose! c hc hc' using h1
  suffices hinj : Set.InjOn c (oddPairs D) by
    have h2 := Set.ncard_le_ncard_of_injOn c hc hinj D.crossings_finite
    rwa [Set.ncard_eq_toFinset_card _ D.crossings_finite] at h2
  intro P hP Q hQ hPQ
  by_contra hne
  obtain ⟨e, f, rfl, h, -⟩ := id hP
  obtain ⟨e', f', rfl, h', -⟩ := id hQ
  have hef : e ≠ f := fun h2 => h.1 (by rw [h2])
  -- one of the edges of the second pair does not belong to the first pair
  have h3 : ∃ g ∈ s(e', f'), g ≠ e ∧ g ≠ f := by
    by_contra h4
    push Not at h4
    have h5 := h4 e' (Sym2.mem_mk_left _ _)
    have h6 := h4 f' (Sym2.mem_mk_right _ _)
    have hef' : e' ≠ f' := fun h2 => h'.1 (by rw [h2])
    apply hne
    rw [Sym2.eq_iff]
    by_cases h7 : e' = e
    · by_cases h8 : f' = e
      · exact absurd (h7.trans h8.symm) hef'
      · exact Or.inl ⟨h7.symm, (h6 h8).symm⟩
    · by_cases h8 : f' = e
      · exact Or.inr ⟨h8.symm, (h5 h7).symm⟩
      · exact absurd ((h5 h7).trans (h6 h8).symm) hef'
  obtain ⟨g, hg, hge, hgf⟩ := h3
  have h4 : c s(e, f) ∈ edgeInterior D.toContinuousDrawing e ∩ edgeInterior D.toContinuousDrawing f ∩ edgeInterior D.toContinuousDrawing g :=
    ⟨⟨hc' _ hP e (Sym2.mem_mk_left _ _), hc' _ hP f (Sym2.mem_mk_right _ _)⟩, hPQ ▸ hc' _ hQ g hg⟩
  rw [D.no_triples e f g hef hge.symm hgf.symm] at h4
  exact h4

/-! ### The matrix -/

/-- **Every drawing in the plane gives a matrix.** For independent edges the entries are the parities of the numbers of crossings. -/
theorem exists_crossingMatrix (D : AdmissibleDrawing G) :
    ∃ J, IsCrossingMatrix G J ∧ ∀ e f, Independent G e f → (J e f = 1 ↔ Odd (crossings D e f)) := by
  obtain ⟨ρ, ε, hε, hJ⟩ := exists_parityForm D
  refine ⟨parityForm G ρ ε, ⟨⟨ρ, fun u e => ρ u e + ε u (G.src e) + ε u (G.dst e), fun e f => ?_⟩, fun e f h => ?_, fun e f => parityForm_adjacent hε⟩, hJ⟩
  · unfold parityForm; ring
  · have h1 := hJ e f h
    rw [crossings_comm, ← hJ f e h.symm] at h1
    rcases zmod2_eq (parityForm G ρ ε e f) with h2 | h2 <;> rcases zmod2_eq (parityForm G ρ ε f e) with h3 | h3 <;> rw [h2, h3] at h1 ⊢ <;> simp at h1

/-- The number of the entries one for the matrix of a drawing. -/
theorem oddEntries_eq [Fintype E] (D : AdmissibleDrawing G) {J : E → E → ZMod 2} (hJ : ∀ e f, Independent G e f → (J e f = 1 ↔ Odd (crossings D e f))) :
    oddEntries G J = 2 * independentOddCount D := by
  rw [← two_mul_independentOddCount, oddEntries, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun ef => and_congr_right fun h => hJ _ _ h)

/-- The matrix of a best drawing in the plane. -/
theorem exists_best_matrix [Fintype V] [Fintype E] (G : Graph V E) :
    ∃ J, IsCrossingMatrix G J ∧ (oddEntries G J : ℝ) / 2 = independentOddCrossingNumber G := by
  obtain ⟨D, hD⟩ := exists_independentOddCount G
  obtain ⟨J, h1, h2⟩ := exists_crossingMatrix D
  refine ⟨J, h1, ?_⟩
  rw [oddEntries_eq D h2, hD]; push_cast; ring

end OddCrossing
