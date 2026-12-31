import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Mathlib.Data.Sym.Sym2
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Order.Lattice.Nat
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.OpenPartialHomeomorph.Defs
import Mathlib.Topology.Path

/-!
# A crossing lemma with constant 2/27 for the independent odd crossing number: definitions and statements

The definitions of graphs, drawings in the plane and the crossing number are the ones of OpenAI's proof for complete graphs
(`lean/OAI/Combinatorics/CompleteCrossing/Drawing.lean` in github.com/openai/math, commit 0364b3e, Apache License 2.0).
The definitions for the independent odd crossing number and the first statement are the ones of the formal proof for the constant `8 / 135`
(`Challenge.lean` in github.com/philipphungerlaender-coder/odd-crossing-lemma).
-/

namespace OAI

noncomputable section
open Set
open scoped BigOperators Classical

namespace Paper170

abbrev Plane := ℝ × ℝ

/-- One chosen orientation of each edge of a finite simple graph. -/
structure Graph (V E : Type) where
  src : E → V
  dst : E → V
  loopless : ∀ e, src e ≠ dst e
  simple : ∀ e f, ((src e = src f ∧ dst e = dst f) ∨
    (src e = dst f ∧ dst e = src f)) → e = f

variable {V E : Type} (G : Graph V E)

/-- Actual injective continuous edge arcs, with unrestricted routing. -/
structure ContinuousDrawing where
  vertex : V → Plane
  vertex_injective : Function.Injective vertex
  edge : ∀ e : E, Path (vertex (G.src e)) (vertex (G.dst e))
  edge_injective : ∀ e, Function.Injective (edge e)
  interior_avoids_vertices : ∀ e t, t ∈ Ioo (0 : unitInterval) 1 →
    ∀ v, edge e t ≠ vertex v

variable {G}

def edgeInterior (D : ContinuousDrawing G) (e : E) : Set Plane :=
  D.edge e '' Ioo (0 : unitInterval) 1

/-- A proper double crossing is locally homeomorphic to two coordinate axes. -/
structure ProperCrossing (A B : Set Plane) (x : Plane) : Prop where
  chart_exists : ∃ chart : OpenPartialHomeomorph Plane Plane,
    x ∈ chart.source ∧ chart x = (0, 0) ∧
    chart '' (chart.source ∩ A) = chart.target ∩ {y | y.2 = 0} ∧
    chart '' (chart.source ∩ B) = chart.target ∩ {y | y.1 = 0}

/-- Spatial intersection points. Different meetings of the same pair remain distinct. -/
def crossingPoints (D : ContinuousDrawing G) : Set Plane :=
  {x | ∃ e f : E, e ≠ f ∧ x ∈ edgeInterior D e ∧ x ∈ edgeInterior D f}

structure AdmissibleDrawing (G : Graph V E) extends ContinuousDrawing G where
  crossings_finite : (crossingPoints toContinuousDrawing).Finite
  crossings_proper : ∀ e f, e ≠ f → ∀ x,
    x ∈ edgeInterior toContinuousDrawing e → x ∈ edgeInterior toContinuousDrawing f →
      ProperCrossing (edgeInterior toContinuousDrawing e) (edgeInterior toContinuousDrawing f) x
  no_triples : ∀ e f g, e ≠ f → e ≠ g → f ≠ g →
    edgeInterior toContinuousDrawing e ∩ edgeInterior toContinuousDrawing f ∩
      edgeInterior toContinuousDrawing g = ∅

def crossingCount (D : AdmissibleDrawing G) : ℕ := D.crossings_finite.toFinset.card

/-- The minimum spatial crossing count over admissible drawings. -/
def ordinaryCrossingNumber (G : Graph V E) : ℕ := sInf (range (@crossingCount V E G))

end Paper170

end

end OAI

open OAI.Paper170
open scoped BigOperators Classical

namespace OddCrossing

noncomputable section

/-! ### The independent odd crossing number -/

section Drawings

variable {V E : Type} {G : Graph V E}

/-- The number of common points of the interiors of two edges in a drawing. In an admissible drawing the two edges
cross in each of these points. -/
def crossings (D : AdmissibleDrawing G) (e f : E) : ℕ :=
  (edgeInterior D.toContinuousDrawing e ∩ edgeInterior D.toContinuousDrawing f).ncard

/-- The edges `e` and `f` have no common endpoint. -/
def Independent (G : Graph V E) (e f : E) : Prop :=
  G.src e ≠ G.src f ∧ G.src e ≠ G.dst f ∧ G.dst e ≠ G.src f ∧ G.dst e ≠ G.dst f

/-- The unordered pairs of edges that have no common endpoint and cross an odd number of times. There is no condition
on the crossings of edges with a common endpoint. -/
def oddPairs (D : AdmissibleDrawing G) : Set (Sym2 E) :=
  {P | ∃ e f, P = s(e, f) ∧ Independent G e f ∧ Odd (crossings D e f)}

/-- The number of these pairs. -/
def independentOddCount (D : AdmissibleDrawing G) : ℕ := (oddPairs D).ncard

/-- The independent odd crossing number of a graph. -/
def independentOddCrossingNumber (G : Graph V E) : ℕ := sInf (Set.range (independentOddCount (G := G)))

/-- The number of edges at a vertex. -/
def degree (G : Graph V E) (v : V) : ℕ := {e | G.src e = v ∨ G.dst e = v}.ncard

end Drawings

/-! ### Crossing matrices -/

section CrossingMatrices

variable {V E : Type}

/-- **The first condition for a crossing matrix `J` of genus `γ`.** The rows and the columns of `J` belong to the edges of the graph `G`. Every entry
`J e f` is a sum of terms that depend on one endpoint of one of the two edges and on the other edge, plus the entry of a matrix of rank at most `γ`. -/
def HasCrossingForm (G : Graph V E) (γ : ℕ) (J : E → E → ZMod 2) : Prop :=
  ∃ (ρ ρ' : V → E → ZMod 2) (y z : Fin γ → E → ZMod 2), ∀ e f,
    J e f = ρ (G.src e) f + ρ (G.dst e) f + ρ' (G.src f) e + ρ' (G.dst f) e + ∑ i, y i e * z i f

/-- **A crossing matrix `J` of genus `γ` of a graph `G`.** The second condition says that exactly one of the entries `J e f` and `J f e` is `1` if `e`
and `f` are different edges with a common endpoint.

Let `S` be a closed surface of Euler genus `γ`, for example the projective plane for `γ = 1`, the torus or the Klein bottle for `γ = 2`. For every
drawing of `G` on `S` there is a crossing matrix `J` of genus `γ` such that `J e f = 1` holds for independent edges `e` and `f` if and only if they
cross an odd number of times. This is Lemma 23 in the paper. For drawings in the plane and `γ = 0` it is part of the formal proof
(`exists_crossingMatrix`). For the other surfaces it is not part of the formal proof. -/
structure IsCrossingMatrix (G : Graph V E) (γ : ℕ) (J : E → E → ZMod 2) : Prop where
  form : HasCrossingForm G γ J
  adjacent : ∀ e f, e ≠ f → ¬Independent G e f → J e f + J f e = 1

/-- The number of ordered pairs of independent edges with the entry `1`. For the matrix of a drawing this is twice the number of unordered pairs of
independent edges that cross an odd number of times. -/
def oddEntries (G : Graph V E) (J : E → E → ZMod 2) : ℕ := {ef : E × E | Independent G ef.1 ef.2 ∧ J ef.1 ef.2 = 1}.ncard

/-- The vertices `u` and `v` are the endpoints of an edge. -/
def Adjacent (G : Graph V E) (u v : V) : Prop := ∃ e, (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u)

end CrossingMatrices

/-! ### The subspaces of a tournament -/

section Tournament

variable {K V : Type} [Field K] {n : ℕ}

/-- `T p q` says that the arc between `p` and `q` is directed from `p` to `q`. Exactly one of `T p q` and `T q p` holds for `p ≠ q`. -/
def IsTournament {V : Type} (T : V → V → Prop) : Prop := ∀ p q, p ≠ q → (T p q ↔ ¬T q p)

/-- The space `C` of the vectors of the values of all polynomials of degree less than `k` at the elements `x (p, i)`. -/
def polynomialVectors (x : V × Fin n → K) (k : ℕ) : Submodule K (V × Fin n → K) :=
  (Polynomial.degreeLT K k).map (LinearMap.pi fun j => Polynomial.leval (x j))

/-- The linear map `c ↦ 1_S c`. It replaces the coordinates `c (p, i)` with `p ∉ S` by `0`. -/
def restrictTo (S : Set V) : (V × Fin n → K) →ₗ[K] (V × Fin n → K) :=
  LinearMap.pi fun j => if j.1 ∈ S then LinearMap.proj j else 0

/-- The subspace `E_S = {(c, [1_S c]) : c ∈ C}` of `C ⊕ A / C`, where `A` is the space of all vectors. -/
def rowSpace (C : Submodule K (V × Fin n → K)) (S : Set V) : Submodule K (C × ((V × Fin n → K) ⧸ C)) :=
  LinearMap.range (LinearMap.prod LinearMap.id (C.mkQ ∘ₗ restrictTo S ∘ₗ C.subtype))

end Tournament

/-! ### Statements -/

/-- The independent odd crossing number is at most the crossing number. So all lower bounds below also hold for the crossing number. -/
theorem independentOddCrossingNumber_le {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) :
    independentOddCrossingNumber G ≤ ordinaryCrossingNumber G := by
  sorry

/-- **The crossing lemma with the constant `2 / 27`, for all graphs.** -/
theorem crossing_lemma {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) {n e : ℝ} (hn : n = Fintype.card V)
    (he : e = Fintype.card E) : 2 / 27 * (e ^ 3 / n ^ 2) * (1 - 16 * √(n / e)) ≤ independentOddCrossingNumber G := by
  sorry

/-- **The crossing lemma for bipartite graphs.** The classes have `m₁` and `m₂` vertices. The last factor contains the fourth root of
`max m₁ m₂ / e`. -/
theorem crossing_lemma_bipartite {A B E : Type} [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E)
    (hG : ∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft) {m₁ m₂ e : ℝ} (hm₁ : m₁ = Fintype.card A) (hm₂ : m₂ = Fintype.card B)
    (he : e = Fintype.card E) :
    1 / 27 * (e ^ 3 / (m₁ * m₂)) * (1 - 15 * √√(max m₁ m₂ / e)) ≤ independentOddCrossingNumber G := by
  sorry

/-- Every constant below `2 / 27` is possible for all graphs with sufficiently many edges, `e ≥ C * n`. -/
theorem crossing_lemma_constant {k : ℝ} (hk : k < 2 / 27) :
    ∃ C : ℝ, ∀ (V E : Type) [Fintype V] [Fintype E] (G : Graph V E) (n e : ℝ), n = Fintype.card V → e = Fintype.card E →
      C * n ≤ e → k * (e ^ 3 / n ^ 2) ≤ independentOddCrossingNumber G := by
  sorry

/-- Every constant below `1 / 27` is possible for all bipartite graphs with `e ≥ C * m₁` and `e ≥ C * m₂`. -/
theorem crossing_lemma_constant_bipartite {k : ℝ} (hk : k < 1 / 27) :
    ∃ C : ℝ, ∀ (A B E : Type) [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E) (m₁ m₂ e : ℝ),
      (∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft) → m₁ = Fintype.card A → m₂ = Fintype.card B → e = Fintype.card E →
        C * m₁ ≤ e → C * m₂ ≤ e → k * (e ^ 3 / (m₁ * m₂)) ≤ independentOddCrossingNumber G := by
  sorry

/-- **A bound for all graphs in terms of the degrees, with a free parameter `s`.** -/
theorem parameter_bound {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) {n e s : ℝ} (hn : n = Fintype.card V)
    (he : e = Fintype.card E) (hs : 1 ≤ s) (hsn : s ≤ (n - 1) / 2) :
    2 * s ^ 2 * (e - 2 * s * n + 2 * s ^ 2) - s * (e - s * n) - 1 / 8 * ∑ v, (degree G v : ℝ) * (degree G v - 1) ≤
      independentOddCrossingNumber G := by
  sorry

/-- **A bound for bipartite graphs in terms of the degrees in the second class, with two free parameters `r` and `t`.** -/
theorem parameter_bound_bipartite {A B E : Type} [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E)
    (hG : ∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft) {m₁ m₂ e r t : ℝ} (hm₁ : m₁ = Fintype.card A) (hm₂ : m₂ = Fintype.card B)
    (he : e = Fintype.card E) (hr : 0 < r) (hrm : r ≤ m₂) (ht : 1 / 2 ≤ t) :
    r * t * (e - r * m₁ - t * m₂ + r * t) - r / 2 * (e - r * m₁) -
      1 / 4 * ∑ x : B, (degree G (Sum.inr x) : ℝ) * (degree G (Sum.inr x) - 1) ≤ independentOddCrossingNumber G := by
  sorry

/-- A bound for all graphs in terms of the degrees, without a parameter. -/
theorem degree_bound {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) {n e : ℝ} (hn : n = Fintype.card V)
    (he : e = Fintype.card E) :
    2 * e ^ 3 / (27 * n ^ 2) - 2 * e ^ 2 / (9 * n) - 1 / 8 * ∑ v, (degree G v : ℝ) * (degree G v - 1) ≤
      independentOddCrossingNumber G := by
  sorry

/-- A bound for bipartite graphs in terms of the degrees in the second class, without a parameter. -/
theorem degree_bound_bipartite {A B E : Type} [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E)
    (hG : ∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft) {m₁ m₂ e : ℝ} (hm₁ : m₁ = Fintype.card A) (hm₂ : m₂ = Fintype.card B)
    (he : e = Fintype.card E) :
    e ^ 3 / (27 * (m₁ * m₂)) - e ^ 2 / (9 * m₁) -
      1 / 4 * ∑ x : B, (degree G (Sum.inr x) : ℝ) * (degree G (Sum.inr x) - 1) ≤ independentOddCrossingNumber G := by
  sorry

/-- **Regular graphs.** -/
theorem regular_bound {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (d : ℕ) (hd : ∀ v, degree G v = d) {n e : ℝ}
    (hn : n = Fintype.card V) (he : e = Fintype.card E) :
    2 / 27 * (e ^ 3 / n ^ 2) * (1 - 39 / 4 * (n / e)) ≤ independentOddCrossingNumber G := by
  sorry

/-- **Regular bipartite graphs.** -/
theorem regular_bound_bipartite {A B E : Type} [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E)
    (hG : ∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft) (d : ℕ) (hd : ∀ v, degree G v = d) {n e : ℝ}
    (hn : n = Fintype.card (A ⊕ B)) (he : e = Fintype.card E) :
    4 / 27 * (e ^ 3 / n ^ 2) * (1 - 39 / 8 * (n / e)) ≤ independentOddCrossingNumber G := by
  sorry

/-- **The subspaces of a tournament are semistable up to a small error.** Let `K` be an infinite field of characteristic two, let `T`
be a tournament on `V`, and let `1 ≤ b < |V|`. Then for every `ε > 0` and all sufficiently large `n` there are different elements
`x (p, i)` of `K` such that the sum of the dimensions of `F ∩ E_S` for the `2 |V|` sets `S = N(q)` and `S = N[q]` is at most
`2 b dim F + ε n` for all subspaces `F`. -/
theorem tournament_semistable {K V : Type} [Field K] [Infinite K] [CharP K 2] [Fintype V] {T : V → V → Prop} (hT : IsTournament T)
    {b : ℕ} (hb : 1 ≤ b) (hbV : b < Fintype.card V) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∃ x : V × Fin n → K, Function.Injective x ∧
      ∀ F : Submodule K (polynomialVectors x (n * b) × ((V × Fin n → K) ⧸ polynomialVectors x (n * b))),
        ∑ q, ((Module.finrank K ↥(F ⊓ rowSpace (polynomialVectors x (n * b)) {p | p ≠ q ∧ T p q}) : ℝ) +
          Module.finrank K ↥(F ⊓ rowSpace (polynomialVectors x (n * b)) {p | p = q ∨ T p q})) ≤
            2 * b * Module.finrank K F + ε * n := by
  sorry

/-- **The main inequality for a matrix of a bipartite graph.** The matrix `J` satisfies the first condition for a crossing matrix of genus `γ`, and the
second condition for edges with a common endpoint in the first class. For `γ = 0` these are the conditions (J1) and (J2) in the paper. The numbers `r`
and `t` with `0 < r ≤ m₂` and `t ≥ 1 / 2` are arbitrary. -/
theorem matrix_pairs_bound {A B E : Type} [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E)
    (hG : ∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft) {γ : ℕ} {J : E → E → ZMod 2} (hJ : HasCrossingForm G γ J)
    (hA : ∀ e f, e ≠ f → ∀ v : A, (G.src e = Sum.inl v ∨ G.dst e = Sum.inl v) → (G.src f = Sum.inl v ∨ G.dst f = Sum.inl v) → J e f + J f e = 1)
    {m₁ m₂ e r t : ℝ} (hm₁ : m₁ = Fintype.card A) (hm₂ : m₂ = Fintype.card B) (he : e = Fintype.card E) (hr : 0 < r) (hrm : r ≤ m₂)
    (ht : 1 / 2 ≤ t) :
    (2 * t - 1) * r * (e - r * m₁) - 2 * t ^ 2 * r * (m₂ - (1 - γ / 2) * r) ≤
      oddEntries G J + 1 / 2 * ∑ x : B, (degree G (Sum.inr x) : ℝ) * (degree G (Sum.inr x) - 1) := by
  sorry

/-- **The main inequality for a drawing of a bipartite graph.** The numbers `r` and `t` with `0 < r ≤ m₂` and `t ≥ 1 / 2` are arbitrary. -/
theorem pairs_bound {A B E : Type} [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E)
    (hG : ∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft) (D : AdmissibleDrawing G) {m₁ m₂ e r t : ℝ} (hm₁ : m₁ = Fintype.card A)
    (hm₂ : m₂ = Fintype.card B) (he : e = Fintype.card E) (hr : 0 < r) (hrm : r ≤ m₂)
    (ht : 1 / 2 ≤ t) :
    (2 * t - 1) * r * (e - r * m₁) - 2 * t ^ 2 * r * (m₂ - r) ≤
      2 * independentOddCount D + 1 / 2 * ∑ x : B, (degree G (Sum.inr x) : ℝ) * (degree G (Sum.inr x) - 1) := by
  sorry

/-! ### Statements for other surfaces

Let `S` be a closed surface of Euler genus `γ`. By Lemma 23 in the paper, every drawing of `G` on `S` gives a crossing matrix `J` of genus `γ` for which
`oddEntries G J / 2` is the number of unordered pairs of independent edges that cross an odd number of times. So the following statements give lower
bounds for this number for all drawings of `G` on `S`. -/

/-- **The bound for all graphs with a free parameter `s`, for every genus.** -/
theorem surface_parameter_bound {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) {γ : ℕ} {J : E → E → ZMod 2}
    (hJ : IsCrossingMatrix G γ J) {n e s : ℝ} (hn : n = Fintype.card V) (he : e = Fintype.card E) (hs : 1 ≤ s) (hsn : s ≤ (n - 1) / 2) :
    2 * s ^ 2 * (e - 2 * s * n + (2 - γ) * s ^ 2) - s * (e - s * n) - 1 / 8 * ∑ v, (degree G v : ℝ) * (degree G v - 1) ≤
      (oddEntries G J : ℝ) / 2 := by
  sorry

/-- **The bound for bipartite graphs with two free parameters `r` and `t`, for every genus.** -/
theorem surface_parameter_bound_bipartite {A B E : Type} [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E)
    (hG : ∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft) {γ : ℕ} {J : E → E → ZMod 2} (hJ : IsCrossingMatrix G γ J) {m₁ m₂ e r t : ℝ}
    (hm₁ : m₁ = Fintype.card A) (hm₂ : m₂ = Fintype.card B) (he : e = Fintype.card E) (hr : 0 < r) (hrm : r ≤ m₂) (ht : 1 / 2 ≤ t) :
    r * t * (e - r * m₁ - t * m₂ + (1 - γ / 2) * (r * t)) - r / 2 * (e - r * m₁) -
      1 / 4 * ∑ x : B, (degree G (Sum.inr x) : ℝ) * (degree G (Sum.inr x) - 1) ≤ (oddEntries G J : ℝ) / 2 := by
  sorry

/-- **The crossing lemma with the constant `2 / 27` for all graphs on the projective plane, the torus and the Klein bottle.** These are the closed
surfaces of Euler genus one and two. -/
theorem surface_crossing_lemma {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) {γ : ℕ} (hγ : γ ≤ 2) {J : E → E → ZMod 2}
    (hJ : IsCrossingMatrix G γ J) {n e : ℝ} (hn : n = Fintype.card V) (he : e = Fintype.card E) :
    2 / 27 * (e ^ 3 / n ^ 2) * (1 - 16 * √(n / e)) ≤ (oddEntries G J : ℝ) / 2 := by
  sorry

/-- **The crossing lemma for bipartite graphs on these surfaces.** -/
theorem surface_crossing_lemma_bipartite {A B E : Type} [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E)
    (hG : ∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft) {γ : ℕ} (hγ : γ ≤ 2) {J : E → E → ZMod 2} (hJ : IsCrossingMatrix G γ J) {m₁ m₂ e : ℝ}
    (hm₁ : m₁ = Fintype.card A) (hm₂ : m₂ = Fintype.card B) (he : e = Fintype.card E) :
    1 / 27 * (e ^ 3 / (m₁ * m₂)) * (1 - 15 * √√(max m₁ m₂ / e)) ≤ (oddEntries G J : ℝ) / 2 := by
  sorry

/-- Every constant below `2 / 27` is possible for all graphs on these surfaces with sufficiently many edges, `e ≥ C * n`. -/
theorem surface_crossing_lemma_constant {γ : ℕ} (hγ : γ ≤ 2) {k : ℝ} (hk : k < 2 / 27) :
    ∃ C : ℝ, ∀ (V E : Type) [Fintype V] [Fintype E] (G : Graph V E) (J : E → E → ZMod 2) (n e : ℝ), IsCrossingMatrix G γ J →
      n = Fintype.card V → e = Fintype.card E → C * n ≤ e → k * (e ^ 3 / n ^ 2) ≤ (oddEntries G J : ℝ) / 2 := by
  sorry

/-- Every constant below `1 / 27` is possible for all bipartite graphs on these surfaces with `e ≥ C * m₁` and `e ≥ C * m₂`. -/
theorem surface_crossing_lemma_constant_bipartite {γ : ℕ} (hγ : γ ≤ 2) {k : ℝ} (hk : k < 1 / 27) :
    ∃ C : ℝ, ∀ (A B E : Type) [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E) (J : E → E → ZMod 2) (m₁ m₂ e : ℝ),
      IsCrossingMatrix G γ J → (∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft) → m₁ = Fintype.card A → m₂ = Fintype.card B →
        e = Fintype.card E → C * m₁ ≤ e → C * m₂ ≤ e → k * (e ^ 3 / (m₁ * m₂)) ≤ (oddEntries G J : ℝ) / 2 := by
  sorry

/-- A bound for all graphs on these surfaces in terms of the degrees, without a parameter. -/
theorem surface_degree_bound {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) {γ : ℕ} (hγ : γ ≤ 2) {J : E → E → ZMod 2}
    (hJ : IsCrossingMatrix G γ J) {n e : ℝ} (hn : n = Fintype.card V) (he : e = Fintype.card E) :
    2 * e ^ 3 / (27 * n ^ 2) - 2 * e ^ 2 / (9 * n) - 1 / 8 * ∑ v, (degree G v : ℝ) * (degree G v - 1) ≤ (oddEntries G J : ℝ) / 2 := by
  sorry

/-- A bound for bipartite graphs on these surfaces in terms of the degrees in the second class, without a parameter. -/
theorem surface_degree_bound_bipartite {A B E : Type} [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E)
    (hG : ∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft) {γ : ℕ} (hγ : γ ≤ 2) {J : E → E → ZMod 2} (hJ : IsCrossingMatrix G γ J) {m₁ m₂ e : ℝ}
    (hm₁ : m₁ = Fintype.card A) (hm₂ : m₂ = Fintype.card B) (he : e = Fintype.card E) :
    e ^ 3 / (27 * (m₁ * m₂)) - e ^ 2 / (9 * m₁) - 1 / 4 * ∑ x : B, (degree G (Sum.inr x) : ℝ) * (degree G (Sum.inr x) - 1) ≤
      (oddEntries G J : ℝ) / 2 := by
  sorry

/-- **Regular graphs on these surfaces.** -/
theorem surface_regular_bound {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) {γ : ℕ} (hγ : γ ≤ 2) {J : E → E → ZMod 2}
    (hJ : IsCrossingMatrix G γ J) (d : ℕ) (hd : ∀ v, degree G v = d) {n e : ℝ} (hn : n = Fintype.card V) (he : e = Fintype.card E) :
    2 / 27 * (e ^ 3 / n ^ 2) * (1 - 39 / 4 * (n / e)) ≤ (oddEntries G J : ℝ) / 2 := by
  sorry

/-- **Regular bipartite graphs on these surfaces.** -/
theorem surface_regular_bound_bipartite {A B E : Type} [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E)
    (hG : ∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft) {γ : ℕ} (hγ : γ ≤ 2) {J : E → E → ZMod 2} (hJ : IsCrossingMatrix G γ J) (d : ℕ)
    (hd : ∀ v, degree G v = d) {n e : ℝ} (hn : n = Fintype.card (A ⊕ B)) (he : e = Fintype.card E) :
    4 / 27 * (e ^ 3 / n ^ 2) * (1 - 39 / 8 * (n / e)) ≤ (oddEntries G J : ℝ) / 2 := by
  sorry

/-- **A crossing lemma with an explicit constant for every closed surface** except the sphere. -/
theorem surface_bound_every_genus {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) {γ : ℕ} (hγ : 1 ≤ γ) {J : E → E → ZMod 2}
    (hJ : IsCrossingMatrix G γ J) {n e : ℝ} (hn : n = Fintype.card V) (he : e = Fintype.card E) (hen : 100 * (γ + 1) ^ 2 * n ≤ e) :
    3 / (64 * (γ + 1) ^ 2) * (e ^ 3 / n ^ 2) ≤ (oddEntries G J : ℝ) / 2 := by
  sorry

/-- **Every constant below `2 / 27` is possible on every closed surface,** for all graphs with at least `C * n` and at most `δ * n ^ 2` edges. The
numbers `C` and `δ` depend only on `γ` and `k`. -/
theorem surface_constant_every_genus (γ : ℕ) {k : ℝ} (hk : k < 2 / 27) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ (V E : Type) [Fintype V] [Fintype E] (G : Graph V E) (J : E → E → ZMod 2) (n e : ℝ), IsCrossingMatrix G γ J →
      n = Fintype.card V → e = Fintype.card E → C * n ≤ e → e ≤ δ * n ^ 2 → k * (e ^ 3 / n ^ 2) ≤ (oddEntries G J : ℝ) / 2 := by
  sorry

/-- **Complete graphs, for every genus.** For the plane we have `ξ = 1 / 2`, for the projective plane `ξ = (3 - √5) / 2`, and for the torus and the
Klein bottle `ξ = 1 / 3`. -/
theorem surface_complete_graph {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (hG : ∀ u v, u ≠ v → Adjacent G u v) {γ : ℕ}
    {J : E → E → ZMod 2} (hJ : IsCrossingMatrix G γ J) {n ξ : ℝ} (hn : n = Fintype.card V) (hξ : ξ = 2 / (3 + √(4 * γ + 1))) :
    ξ ^ 2 * (1 - ξ) / 8 * n ^ 4 - (1 + 2 * ξ) / 8 * n ^ 3 ≤ (oddEntries G J : ℝ) / 2 := by
  sorry

/-- **Complete bipartite graphs, for every genus.** -/
theorem surface_complete_bipartite {A B E : Type} [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E)
    (hG : ∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft) (hc : ∀ a b, Adjacent G (Sum.inl a) (Sum.inr b)) {γ : ℕ} {J : E → E → ZMod 2}
    (hJ : IsCrossingMatrix G γ J) {m₁ m₂ ξ : ℝ} (hm₁ : m₁ = Fintype.card A) (hm₂ : m₂ = Fintype.card B) (hξ : ξ = 2 / (3 + √(4 * γ + 1))) :
    ξ ^ 2 * (1 - ξ) / 2 * (m₁ ^ 2 * m₂ ^ 2) - ξ * (1 - ξ) / 2 * (m₁ * m₂ ^ 2) - m₁ * (m₁ - 1) * m₂ / 4 ≤ (oddEntries G J : ℝ) / 2 := by
  sorry

/-- **Complete bipartite graphs with a small class, for every genus.** -/
theorem surface_complete_bipartite_small {A B E : Type} [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E)
    (hG : ∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft) (hc : ∀ a b, Adjacent G (Sum.inl a) (Sum.inr b)) {γ : ℕ} {J : E → E → ZMod 2}
    (hJ : IsCrossingMatrix G γ J) {m n : ℝ} (hm : m = Fintype.card A) (hn : n = Fintype.card B) (h3 : 3 ≤ m) :
    (m - 2) ^ 2 * n ^ 2 / (4 * (m - 2 + γ)) - (m - 1) * (m - 2) * n / 4 ≤ (oddEntries G J : ℝ) / 2 := by
  sorry

end

end OddCrossing
