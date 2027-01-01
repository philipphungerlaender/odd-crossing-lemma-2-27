module

public import OddCrossing.Graphs.Vertex

/-!
The matrix of a drawing in the form that the counting argument uses: the entries for edges with a common endpoint are arbitrary, and the other entries tell which pairs are
counted.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
open Finset Module OAI.Paper170
open scoped BigOperators Classical

namespace OddCrossing

variable {𝕜 : Type} [Field 𝕜] {V E : Type}

/-- **The numbers that the counting argument uses.** The number `I e f` belongs to the crossings of `e` and `f`, and it is zero for edges with a common
endpoint. The matrix `J` agrees with `I` for edges without a common endpoint, and its other entries are arbitrary. -/
structure Cross (𝕜 : Type) [Field 𝕜] (G : Graph V E) where
  I : E → E → 𝕜
  J : E → E → 𝕜
  indep : ∀ e f, I e f ≠ 0 → ∀ v, At G v e → ¬At G v f
  swap : ∀ e f, I e f ≠ 0 → I f e ≠ 0
  apart : ∀ e f, (∀ v, At G v e → ¬At G v f) → J e f = I e f

variable {G : Graph V E}

/-- The ordered pairs of edges with a nonzero intersection number. -/
abbrev Cross.Pairing (C : Cross 𝕜 G) := {ef : E × E // C.I ef.1 ef.2 ≠ 0}

variable [Fintype V] [Fintype E]

omit [Fintype V] in
/-- The potentials at the two endpoints of an edge are equal for a cycle that is zero at both endpoints and on all edges that cross the edge. -/
theorem Cross.step (C : Cross 𝕜 G) {ω : V → ((E → 𝕜) →ₗ[𝕜] 𝕜)} {Z : Submodule 𝕜 (E → 𝕜)}
    (hω : ∀ e, ∀ z ∈ Z, ∑ f, C.J e f * z f = ω (G.dst e) z - ω (G.src e) z) (e : E) {z : E → 𝕜} (hz : z ∈ Z)
    (h0 : ∀ f, C.I e f ≠ 0 → z f = 0) (h1 : ∀ v, At G v e → ∀ f, At G v f → z f = 0) : ω (G.src e) z = ω (G.dst e) z := by
  have h3 := hω e z hz
  rw [sum_eq_zero] at h3
  · exact (sub_eq_zero.mp h3.symm).symm
  intro f _
  by_cases h : ∃ v, At G v e ∧ At G v f
  · obtain ⟨v, he, hf⟩ := h
    rw [h1 v he f hf, mul_zero]
  · push Not at h
    rw [C.apart e f h]
    by_cases hI : C.I e f = 0
    · rw [hI, zero_mul]
    · rw [h0 f hI, mul_zero]

omit [Fintype V] in
/-- The potentials at the two endpoints of an edge in characteristic two, for a cycle that is zero at one endpoint and on all edges that cross the edge. -/
theorem Cross.cut (C : Cross 𝕜 G) (h2 : (2 : 𝕜) = 0) {ω : V → ((E → 𝕜) →ₗ[𝕜] 𝕜)} {Z : Submodule 𝕜 (E → 𝕜)}
    (hω : ∀ e, ∀ z ∈ Z, ∑ f, C.J e f * z f = ω (G.dst e) z - ω (G.src e) z) {v : V} {e : E} (he : At G v e) {z : E → 𝕜} (hz : z ∈ Z)
    (h0 : ∀ f, C.I e f ≠ 0 → z f = 0) (hw : ∀ f, At G (other G v e) f → z f = 0) :
    ω v z + ∑ f, (if At G v f ∧ f ≠ e then C.J e f * z f else 0) = ω (other G v e) z := by
  have h3 := hω e z hz
  have h4 : ∑ f, C.J e f * z f = ∑ f, (if At G v f ∧ f ≠ e then C.J e f * z f else 0) := by
    refine sum_congr rfl fun f _ => ?_
    split_ifs with h
    · rfl
    by_cases h5 : At G (other G v e) f
    · rw [hw f h5, mul_zero]
    have h6 : ¬At G v f := by
      intro h6
      by_cases h7 : f = e
      · rw [h7] at h5; exact h5 (other_at v e)
      · exact h ⟨h6, h7⟩
    have h7 : ∀ u, At G u e → ¬At G u f := by
      intro u hu
      unfold other at h5
      split_ifs at h5 with h8
      · rcases hu with h9 | h9
        · rw [← h9, h8]; exact h6
        · rw [← h9]; exact h5
      · rcases hu with h9 | h9
        · rw [← h9]; exact h5
        · rw [← h9, he.resolve_left h8]; exact h6
    rw [C.apart e f h7]
    by_cases hI : C.I e f = 0
    · rw [hI, zero_mul]
    · rw [h0 f hI, mul_zero]
  rw [← h4, h3]
  rcases he with h | h
  · have h8 : other G v e = G.dst e := by unfold other; rw [ite_eq_left h]
    rw [h8, h]; ring
  · have h8 : other G v e = G.src e := by unfold other; rw [ite_eq_right (fun h' => G.loopless e (h'.trans h.symm))]
    rw [h8, h]
    linear_combination (ω v z - ω (G.src e) z) * h2

/-! Characteristic two. -/

omit [Fintype V] [Fintype E] in
theorem endpointSign_eq_one (h2 : (2 : 𝕜) = 0) {v : V} {e : E} (h : At G v e) : endpointSign 𝕜 G v e = 1 := by
  unfold endpointSign
  by_cases hs : G.src e = v
  · rw [ite_eq_left hs]
  · rw [ite_eq_right hs, ite_eq_left (h.resolve_left hs)]
    linear_combination -h2

omit [Fintype V] in
/-- The values of a cycle at the edges of a vertex have the sum zero. -/
theorem sum_at (h2 : (2 : 𝕜) = 0) {z : E → 𝕜} {v : V} (hz : boundary G z v = 0) : ∑ e with At G v e, z e = 0 := by
  have h1 := boundary_eq (G := G) z v
  rw [hz] at h1
  rw [sum_filter]
  refine Eq.trans (sum_congr rfl fun f _ => ?_) (neg_eq_zero.mp h1.symm)
  split_ifs with hf
  · rw [endpointSign_eq_one h2 hf, one_mul]
  · rw [endpointSign_eq_zero G v f hf, zero_mul]

/-! ### The pairing of two cycles -/

/-- **The pairing of two cycles is zero** if the rows of the matrix have potentials `ω`. -/
theorem Cross.pairs (C : Cross 𝕜 G) {ω : V → ((E → 𝕜) →ₗ[𝕜] 𝕜)} (hω : ∀ e, ∀ z ∈ cycles 𝕜 G, ∑ f, C.J e f * z f = ω (G.dst e) z - ω (G.src e) z)
    {z z' : E → 𝕜} (hz : z ∈ cycles 𝕜 G) (hz' : z' ∈ cycles 𝕜 G) : ∑ e, ∑ f, C.J e f * z e * z' f = 0 := by
  have h1 : ∀ e, ∑ f, C.J e f * z e * z' f = -∑ v, ω v z' * (endpointSign 𝕜 G v e * z e) := by
    intro e
    have h2 := sum_endpointSign (𝕜 := 𝕜) (G := G) e fun v => ω v z'
    rw [show ∑ v, ω v z' * (endpointSign 𝕜 G v e * z e) = (∑ v, endpointSign 𝕜 G v e * ω v z') * z e by
      rw [sum_mul]; exact sum_congr rfl fun v _ => by ring, h2, show ∑ f, C.J e f * z e * z' f = (∑ f, C.J e f * z' f) * z e by
      rw [sum_mul]; exact sum_congr rfl fun f _ => by ring, hω e z' hz']
    ring
  simp_rw [h1]
  rw [sum_neg_distrib, sum_comm, neg_eq_zero]
  refine sum_eq_zero fun v _ => ?_
  have h2 := boundary_eq (G := G) z v
  rw [mem_cycles.mp hz v] at h2
  rw [← mul_sum, neg_eq_zero.mp h2.symm, mul_zero]

end OddCrossing
