module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# The bilinear form of a tournament: definitions

These are the definitions of the first part of `Challenge.lean`.
-/

@[expose] public section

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

end ConjectureD
