import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Sym.Sym2
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.RingTheory.Polynomial.Basic
import OAI.Combinatorics.CompleteCrossing.Drawing

/-! Definitions: the independent odd crossing number of a graph, crossing matrices, and the subspaces of a tournament. -/

noncomputable section
open OAI.Paper170
open scoped BigOperators Classical

namespace OddCrossing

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

/-! ### The field with two elements -/

theorem zmod2_eq (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by revert x; decide

end OddCrossing
