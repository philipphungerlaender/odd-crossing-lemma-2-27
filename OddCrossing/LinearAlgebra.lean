import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Lagrange

/-! Three facts from linear algebra. -/

noncomputable section
open Finset Module
open scoped Classical BigOperators

namespace OddCrossing

section Kernel

variable {K X Y : Type} [Field K] [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

/-- The kernel and the image of a linear map on a subspace. -/
theorem finrank_inf_ker_add (S : Submodule K X) [FiniteDimensional K S] (f : X →ₗ[K] Y) :
    finrank K (S ⊓ LinearMap.ker f : Submodule K X) + finrank K (S.map f) = finrank K S := by
  have h1 := (f.domRestrict S).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h1
  have h2 := Submodule.finrank_map_subtype_eq S (Submodule.comap S.subtype (LinearMap.ker f))
  rw [Submodule.map_comap_subtype] at h2
  omega

end Kernel

section Product

variable {K J : Type} [Field K] [Fintype J]

/-- The dimension of a product of subspaces. -/
theorem finrank_iInf_comap_proj {φ : J → Type} [∀ j, AddCommGroup (φ j)] [∀ j, Module K (φ j)] [∀ j, FiniteDimensional K (φ j)]
    (G : ∀ j, Submodule K (φ j)) :
    finrank K (⨅ j, (G j).comap (LinearMap.proj j) : Submodule K (∀ j, φ j)) = ∑ j, finrank K (G j) := by
  let e : (⨅ j, (G j).comap (LinearMap.proj j) : Submodule K (∀ j, φ j)) ≃ₗ[K] (∀ j, G j) :=
    { toFun := fun u j => ⟨u.val j, (Submodule.mem_iInf _).mp u.property j⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun u => ⟨fun j => (u j).val, (Submodule.mem_iInf _).mpr fun j => (u j).property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype]

end Product

section Interpolation

variable {K : Type} [Field K]

/-- Weights for different points: the weighted sums of small powers are zero. -/
theorem exists_weights {ι : Type} [Fintype ι] {x : ι → K} (hx : Function.Injective x) :
    ∃ l : ι → K, (∀ i, l i ≠ 0) ∧ ∀ k, k + 1 < Fintype.card ι → ∑ i, l i * x i ^ k = 0 := by
  refine ⟨fun i => (∏ j ∈ univ.erase i, (x i - x j))⁻¹, fun i => inv_ne_zero (prod_ne_zero_iff.mpr fun j hj =>
    sub_ne_zero.mpr fun h => (mem_erase.mp hj).1 (hx h).symm), fun k hk => ?_⟩
  have h1 := Lagrange.coeff_eq_sum (s := (univ : Finset ι)) (v := x) hx.injOn (P := Polynomial.X ^ k) (by
    rw [Polynomial.degree_X_pow, card_univ]; exact_mod_cast (by omega : k < Fintype.card ι))
  rw [card_univ, Polynomial.coeff_X_pow, ite_eq_right (by omega)] at h1
  rw [h1]
  refine sum_congr rfl fun i _ => ?_
  rw [Polynomial.eval_pow, Polynomial.eval_X, div_eq_mul_inv, mul_comm]

end Interpolation

end OddCrossing
