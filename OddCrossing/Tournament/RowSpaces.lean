import OddCrossing.LinearAlgebra

/-! The space for a code of polynomials and the subspaces for sets of vertices. -/

set_option linter.unusedSectionVars false

noncomputable section
open Finset Module Matrix
open scoped Classical BigOperators

namespace OddCrossing

section Rows

variable {K V P : Type} [Field K] [Fintype V]

/-- The vectors on `Fin b ⊕ V` whose second part is orthogonal to the powers of the numbers `x v`. This is the dual of the space
`C ⊕ K ^ V / C` for the code `C` of the polynomials of degree less than `b`. -/
def codeDual (x : V → K) (b : ℕ) : Submodule K (Fin b ⊕ V → K) :=
  LinearMap.ker (LinearMap.pi fun d : Fin b => ∑ v, x v ^ (d : ℕ) • LinearMap.proj (R := K) (φ := fun _ : Fin b ⊕ V => K) (Sum.inr v))

theorem mem_codeDual {x : V → K} {b : ℕ} {g : Fin b ⊕ V → K} :
    g ∈ codeDual x b ↔ ∀ d : Fin b, ∑ v, x v ^ (d : ℕ) * g (Sum.inr v) = 0 := by
  rw [codeDual, LinearMap.mem_ker, funext_iff]
  refine forall_congr' fun d => ?_
  rw [LinearMap.pi_apply, LinearMap.sum_apply]
  rfl

/-- The restriction to the subspace that belongs to a point of type `p`. -/
def localMap (x : V → K) (b : ℕ) (E : P → V → Prop) (p : P) : (Fin b ⊕ V → K) →ₗ[K] (Fin b → K) :=
  LinearMap.pi fun d : Fin b => LinearMap.proj (Sum.inl d) + ∑ v, (if E p v then x v ^ (d : ℕ) else 0) • LinearMap.proj (Sum.inr v)

theorem localMap_apply (x : V → K) (b : ℕ) (E : P → V → Prop) (p : P) (g : Fin b ⊕ V → K) (d : Fin b) :
    localMap x b E p g d = g (Sum.inl d) + ∑ v, (if E p v then x v ^ (d : ℕ) else 0) * g (Sum.inr v) := by
  rw [localMap, LinearMap.pi_apply, LinearMap.add_apply, LinearMap.sum_apply]
  rfl

/-- The dual space has the dimension `card V`. -/
theorem finrank_codeDual {x : V → K} (hx : Function.Injective x) {b : ℕ} (hb : b ≤ Fintype.card V) :
    finrank K (codeDual x b) = Fintype.card V := by
  let φ : (Fin b ⊕ V → K) →ₗ[K] (Fin b → K) :=
    LinearMap.pi fun d : Fin b => ∑ v, x v ^ (d : ℕ) • LinearMap.proj (R := K) (φ := fun _ : Fin b ⊕ V => K) (Sum.inr v)
  have hφ : ∀ g d, φ g d = ∑ v, x v ^ (d : ℕ) * g (Sum.inr v) := by
    intro g d
    change (∑ v, x v ^ (d : ℕ) • LinearMap.proj (R := K) (φ := fun _ : Fin b ⊕ V => K) (Sum.inr v)) g = _
    rw [LinearMap.sum_apply]; rfl
  have h1 : Function.Surjective φ := by
    intro z
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Fin b) (β := V) (by rwa [Fintype.card_fin])
    have h2 : IsUnit (vandermonde fun i => x (e i))ᵀ.det := by
      rw [det_transpose, isUnit_iff_ne_zero]
      exact det_vandermonde_ne_zero_iff.mpr (hx.comp e.injective)
    let c : Fin b → K := (vandermonde fun i => x (e i))ᵀ⁻¹ *ᵥ z
    have h3 : (vandermonde fun i => x (e i))ᵀ *ᵥ c = z := by
      rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ h2, one_mulVec]
    refine ⟨Sum.elim 0 fun v => ∑ i, if e i = v then c i else 0, funext fun d => ?_⟩
    rw [hφ, ← congrFun h3 d]
    simp only [Sum.elim_inr, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single (e i) (fun v _ hv => by rw [ite_eq_right (Ne.symm hv), mul_zero]) (fun h => absurd (mem_univ _) h), ite_eq_left rfl]
    rfl
  have h4 := φ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr h1, finrank_top, finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card, Fintype.card_sum,
    Fintype.card_fin] at h4
  change finrank K (LinearMap.ker φ) = _
  omega

/-- The arcs from two twins of every vertex to the old vertices. For every vertex the first twin has an arc to the old vertex, and the
second one does not have it. -/
def twinArc {V : Type} (L : V → V → Prop) (p : V × Bool) (v : V) : Prop := if p.1 = v then p.2 = true else L p.1 v

end Rows

end OddCrossing
