module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Sym.Sym2
public import OddCrossing.Drawing.Basic

/-! Definitions: the independent odd crossing number of a graph, and the matrix of a drawing. -/

@[expose] public section

noncomputable section
open OAI.Paper170
open scoped Classical

namespace OddCrossing

variable {V E : Type}

section Drawings

variable {G : Graph V E}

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

end Drawings

/-- The vertices `u` and `v` are the endpoints of an edge. -/
def Adjacent (G : Graph V E) (u v : V) : Prop := ∃ e, (G.src e = u ∧ G.dst e = v) ∨ (G.src e = v ∧ G.dst e = u)

/-! ### The matrix of a drawing -/

/-- **The matrix of a drawing in the plane.** The rows and the columns of `J` belong to the edges of the graph `G`. Every entry `J e f` is a sum of terms that depend on one
endpoint of one of the two edges and on the other edge. If two different edges have a common endpoint, then exactly one of the entries `J e f` and `J f e` is `1`.

For every drawing of `G` there is such a matrix `J`, and `J e f = 1` holds for independent edges `e` and `f` if and only if they cross an odd number of times
(`exists_crossingMatrix`). -/
structure IsCrossingMatrix (G : Graph V E) (J : E → E → ZMod 2) : Prop where
  form : ∃ ρ ρ' : V → E → ZMod 2, ∀ e f, J e f = ρ (G.src e) f + ρ (G.dst e) f + ρ' (G.src f) e + ρ' (G.dst f) e
  symm : ∀ e f, Independent G e f → J e f = J f e
  adjacent : ∀ e f, e ≠ f → ¬Independent G e f → J e f + J f e = 1

/-- The number of ordered pairs of independent edges with the entry `1`. For the matrix of a drawing this is twice the number of unordered pairs of
independent edges that cross an odd number of times. -/
def oddEntries (G : Graph V E) (J : E → E → ZMod 2) : ℕ := {ef : E × E | Independent G ef.1 ef.2 ∧ J ef.1 ef.2 = 1}.ncard

/-! ### The field with two elements -/

theorem zmod2_eq (x : ZMod 2) : x = 0 ∨ x = 1 := by revert x; decide

theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by revert x; decide

end OddCrossing
