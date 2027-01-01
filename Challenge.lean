module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Sym.Sym2
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.Topology.Path

/-!
# A crossing lemma with constant 2/27 for the independent odd crossing number: definitions and statements

**Which definitions are new?** Only `weight` and `form`, the bilinear form in Conjecture D. All other definitions come from earlier formal proofs, without any change except for
the names of some bound variables:

* `RatFun`, `var`, `IsTournament` and `value`: from the formal proof for the constant `8 / 135` (github.com/philipphungerlaender-coder/odd-crossing-lemma). For the numbers
  `x p = var p` the definitions `weight` and `form` agree with `nodeWeight` and `localForm` there (`form_eq_localForm` in `ConjectureD/Theorem.lean`).
* `Plane`, `Graph`, …, `ordinaryCrossingNumber` (in the namespace `OAI.Paper170`): from OpenAI's proof for complete graphs
  (`lean/OAI/Combinatorics/CompleteCrossing/Drawing.lean` in github.com/openai/math, commit 0364b3e, Apache License 2.0). They are also in version 1 of this project.
* `crossings`, `Independent`, `oddPairs`, `independentOddCount` and `independentOddCrossingNumber`: from the formal proof for the constant `8 / 135` and from version 1.
* `Adjacent`: from version 1.

**Statements.** The first part contains Conjecture D of Schulze for all degrees, the second part contains the theorems about graphs and their drawings in the plane.
-/

@[expose] public section

/-! ## Tournaments -/

noncomputable section
open scoped Classical

namespace ConjectureD

/-- The field of the rational functions in the variables `x p` for `p : V`, over the field with two elements. -/
abbrev RatFun (V : Type) : Type := FractionRing (MvPolynomial V (ZMod 2))

/-- The variable `x p` as an element of this field. -/
def var {V : Type} (p : V) : RatFun V := algebraMap (MvPolynomial V (ZMod 2)) (RatFun V) (MvPolynomial.X p)

/-- **Tournaments.** Here `L p q` means that there is an arc from `p` to `q`. For `p ≠ q` exactly one of `L p q` and `L q p` is true. -/
def IsTournament {V : Type} (L : V → V → Prop) : Prop := ∀ p q, p ≠ q → (L p q ↔ ¬L q p)

/-- The value at `(x, y)` of the polynomial with the coefficients `f i j`. Its degree is less than `m` in the first and less than `n` in the second variable. -/
def value {K : Type} [Field K] {m n : ℕ} (f : Fin m → Fin n → K) (x y : K) : K := ∑ i, ∑ j, f i j * x ^ (i : ℕ) * y ^ (j : ℕ)

variable {V : Type} [Fintype V]

/-- The weight of a vertex `p`: the product of the numbers `1 / (x p + x q)` for all `q ≠ p`. -/
def weight (p : V) : RatFun V := (∏ q ∈ Finset.univ.erase p, (var p + var q))⁻¹

/-- **The bilinear form of a tournament.** The sum runs over all arcs `p → q`. (It does not matter whether `L p p` is true, because `x p + x p = 0`.) -/
def form (L : V → V → Prop) {m n : ℕ} (f g : Fin m → Fin n → RatFun V) : RatFun V :=
  ∑ p, ∑ q, if L p q then weight p * weight q * (var p + var q) * value f (var p) (var q) * value g (var q) (var p) else 0

/-- **Conjecture D of Schulze,** for every tournament and all degrees. -/
theorem conjecture_D {V : Type} [Fintype V] {L : V → V → Prop} (hL : IsTournament L) {A B : ℕ} (hN : A + B + 1 = Fintype.card V) :
    (∀ f : Fin A → Fin B → RatFun V, (∀ g, form L f g = 0) → f = 0) ∧ ∀ g : Fin A → Fin B → RatFun V, (∀ f, form L f g = 0) → g = 0 := by
  sorry

end ConjectureD

end

/-! ## Drawings of graphs -/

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

/-- The vertices `u` and `v` are the endpoints of an edge. -/
def Adjacent (G : Graph V E) (u v : V) : Prop := ∃ e, (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u)

end Drawings

/-! ### The theorems -/

/-- **The bound for all graphs** with `n` vertices and `e` edges. -/
theorem all_graphs {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) {n e : ℝ} (hn : n = Fintype.card V) (he : e = Fintype.card E)
    (r : ℕ) (hr : r < Fintype.card V) : r.choose 2 * (e - (r + 1) * n + (r + 2).choose 2) ≤ independentOddCrossingNumber G := by
  sorry

/-- **The bound for bipartite graphs** with `m` and `n` vertices in the two classes and `e` edges. Every edge has one endpoint in `A` and one endpoint in `B` (`hG`). -/
theorem bipartite_graphs {A B E : Type} [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E) (hG : ∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft)
    {m n e : ℝ} (hm : m = Fintype.card A) (hn : n = Fintype.card B) (he : e = Fintype.card E) (p q : ℕ)
    (h : p < Fintype.card A ∨ q < Fintype.card B) :
    p * q * (e - (q + 1) * m - (p + 1) * n + (p + 1) * (q + 1)) ≤ independentOddCrossingNumber G := by
  sorry

/-- The independent odd crossing number is at most the crossing number. -/
theorem independentOddCrossingNumber_le {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) :
    independentOddCrossingNumber G ≤ ordinaryCrossingNumber G := by
  sorry

/-- **Complete graphs** with `n` vertices. The division and the subtraction in this formula are the ones of natural numbers, so `n / 2` is the integer part. -/
theorem complete_graph {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (hG : ∀ u v, u ≠ v → Adjacent G u v) {n : ℕ} (hn : n = Fintype.card V) :
    n / 2 * ((n - 1) / 2) * ((n - 2) / 2) * ((n - 3) / 2) ≤ 4 * independentOddCrossingNumber G := by
  sorry

/-- **Complete bipartite graphs** with `m` and `n` vertices in the two classes. The division and the subtraction are the ones of natural numbers. -/
theorem complete_bipartite {A B E : Type} [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E) (hG : ∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft)
    (hc : ∀ a b, Adjacent G (Sum.inl a) (Sum.inr b)) {m n : ℕ} (hm : m = Fintype.card A) (hn : n = Fintype.card B) :
    m / 2 * ((m - 1) / 2) * (n / 2 * ((n - 1) / 2)) ≤ independentOddCrossingNumber G := by
  sorry

/-- **The crossing lemma** for graphs with `n` vertices and `e ≥ 3 * n` edges. -/
theorem crossing_lemma {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) {n e : ℝ} (hn : n = Fintype.card V)
    (he : e = Fintype.card E) (h : 3 * n ≤ e) :
    e * (e - 3 * n) * (2 * e - 3 * n) / (27 * n ^ 2) ≤ independentOddCrossingNumber G := by
  sorry

/-- **The crossing lemma for bipartite graphs** with `n` vertices and `e` edges. -/
theorem crossing_lemma_bipartite {A B E : Type} [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E) (hG : ∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft)
    {n e : ℝ} (hn : n = Fintype.card (A ⊕ B)) (he : e = Fintype.card E) :
    (e - 2 * n) * (2 * e - n) ^ 2 / (27 * n ^ 2) ≤ independentOddCrossingNumber G := by
  sorry

/-- **The crossing lemma for bipartite graphs with `m` and `n` vertices in the two classes.** -/
theorem crossing_lemma_classes {A B E : Type} [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E) (hG : ∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft)
    {m n e : ℝ} (hm : m = Fintype.card A) (hn : n = Fintype.card B) (he : e = Fintype.card E) (h : m + n ≤ e) :
    (e - m - n) ^ 3 / (27 * (m * n)) - (m ^ 2 + m * n + n ^ 2) / (12 * (m * n)) * (e - m - n) - (m + n) / 8 ≤ independentOddCrossingNumber G := by
  sorry

/-- The crossing lemma for graphs with at least `c * n` edges. For large `c` the first factor is close to `2 / 27`. -/
theorem crossing_lemma_ratio {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) {n e : ℝ} (hn : n = Fintype.card V)
    (he : e = Fintype.card E) {c : ℝ} (hc : 3 ≤ c) (h : c * n ≤ e) :
    (c - 3) * (2 * c - 3) / (27 * c ^ 2) * (e ^ 3 / n ^ 2) ≤ independentOddCrossingNumber G := by
  sorry

/-- The crossing lemma for bipartite graphs with at least `c * n` edges. For large `c` the first factor is close to `4 / 27`. -/
theorem crossing_lemma_bipartite_ratio {A B E : Type} [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E) (hG : ∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft)
    {n e : ℝ} (hn : n = Fintype.card (A ⊕ B)) (he : e = Fintype.card E) {c : ℝ} (hc : 2 ≤ c) (h : c * n ≤ e) :
    (c - 2) * (2 * c - 1) ^ 2 / (27 * c ^ 3) * (e ^ 3 / n ^ 2) ≤ independentOddCrossingNumber G := by
  sorry

/-- **Every constant below `2 / 27`** is possible for all graphs with sufficiently many edges, `e ≥ C * n`. -/
theorem crossing_lemma_constant {k : ℝ} (hk : k < 2 / 27) :
    ∃ C : ℝ, ∀ (V E : Type) [Fintype V] [Fintype E] (G : Graph V E) (n e : ℝ), n = Fintype.card V → e = Fintype.card E → C * n ≤ e →
      k * (e ^ 3 / n ^ 2) ≤ independentOddCrossingNumber G := by
  sorry

/-- **Every constant below `4 / 27`** is possible for all bipartite graphs with sufficiently many edges, `e ≥ C * n`. -/
theorem crossing_lemma_constant_bipartite {k : ℝ} (hk : k < 4 / 27) :
    ∃ C : ℝ, ∀ (A B E : Type) [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E) (n e : ℝ), (∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft) →
      n = Fintype.card (A ⊕ B) → e = Fintype.card E → C * n ≤ e → k * (e ^ 3 / n ^ 2) ≤ independentOddCrossingNumber G := by
  sorry

/-- **Every constant below `1 / 27`** is possible for all bipartite graphs with `m` and `n` vertices in the two classes, `e ≥ C * m` and `e ≥ C * n`. -/
theorem crossing_lemma_constant_classes {k : ℝ} (hk : k < 1 / 27) :
    ∃ C : ℝ, ∀ (A B E : Type) [Fintype A] [Fintype B] [Fintype E] (G : Graph (A ⊕ B) E) (m n e : ℝ), (∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft) →
      m = Fintype.card A → n = Fintype.card B → e = Fintype.card E → C * m ≤ e → C * n ≤ e → k * (e ^ 3 / (m * n)) ≤ independentOddCrossingNumber G := by
  sorry

/-- **Few odd crossings on every edge.** If a graph with `n` vertices has a drawing in which every edge crosses at most `k` edges without a common endpoint an odd number of
times, then it has at most `(9 + 3 √(12 k + 1)) / 4 * n` edges. The other crossings are not restricted. -/
theorem few_odd_crossings {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} (D : AdmissibleDrawing G) (k : ℕ)
    (hk : ∀ e, {f | Independent G e f ∧ Odd (crossings D e f)}.ncard ≤ k) {n e : ℝ} (hn : n = Fintype.card V) (he : e = Fintype.card E) :
    e ≤ (9 + 3 * √(12 * k + 1)) / 4 * n := by
  sorry

/-- **Few odd crossings on every edge of a bipartite graph.** -/
theorem few_odd_crossings_bipartite {A B E : Type} [Fintype A] [Fintype B] [Fintype E] {G : Graph (A ⊕ B) E} (hG : ∀ f, (G.src f).isLeft ≠ (G.dst f).isLeft)
    (D : AdmissibleDrawing G) (k : ℕ) (hk : ∀ e, {f | Independent G e f ∧ Odd (crossings D e f)}.ncard ≤ k) {n e : ℝ}
    (hn : n = Fintype.card (A ⊕ B)) (he : e = Fintype.card E) : e ≤ (3 + √(27 / 2 * k + 1)) / 2 * n := by
  sorry

/-- **Graphs with large chromatic number,** Albertson's conjecture for `c ≥ 18`. If every assignment of `c - 1` colors to the vertices gives the same color to both endpoints of
some edge, then the independent odd crossing number is at least the number from the conjecture of Harary and Hill for the complete graph with `c` vertices. The divisions and the
subtractions are the ones of natural numbers. -/
theorem albertson {V E : Type} [Fintype V] [Fintype E] (G : Graph V E) (c : ℕ) (hc : 18 ≤ c)
    (hG : ∀ f : V → Fin (c - 1), ∃ e, f (G.src e) = f (G.dst e)) :
    c / 2 * ((c - 1) / 2) * ((c - 2) / 2) * ((c - 3) / 2) ≤ 4 * independentOddCrossingNumber G := by
  sorry

end

end OddCrossing
