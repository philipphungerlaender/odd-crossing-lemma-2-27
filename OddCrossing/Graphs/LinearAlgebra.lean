module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic.LinearCombination

/-!
Three inequalities for dimensions.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
open Finset Module
open scoped BigOperators Classical

namespace OddCrossing

variable {𝕜 : Type} [Field 𝕜]

/-- An isotropic subspace for a nondegenerate bilinear form has at most half of the dimension. -/
theorem finrank_isotropic {X : Type*} [AddCommGroup X] [Module 𝕜 X] [Module.Finite 𝕜 X] (β : X →ₗ[𝕜] X →ₗ[𝕜] 𝕜)
    (hβ : ∀ y, (∀ x, β x y = 0) → y = 0) (R : Submodule 𝕜 X) (hR : ∀ x ∈ R, ∀ y ∈ R, β x y = 0) :
    2 * finrank 𝕜 R ≤ finrank 𝕜 X := by
  have h1 : Function.Injective β.flip := by
    rw [injective_iff_map_eq_zero]
    exact fun y hy => hβ y fun x => LinearMap.congr_fun hy x
  have h2 : R.map β.flip ≤ R.dualAnnihilator := by
    rintro _ ⟨y, hy, rfl⟩
    exact (Submodule.mem_dualAnnihilator _).mpr fun x hx => hR x hx y hy
  have h3 : finrank 𝕜 R ≤ finrank 𝕜 R.dualAnnihilator := by
    rw [(Submodule.equivMapOfInjective _ h1 R).finrank_eq]
    exact Submodule.finrank_mono h2
  have h4 : finrank 𝕜 R + finrank 𝕜 R.dualAnnihilator = finrank 𝕜 X := Subspace.finrank_add_finrank_dualAnnihilator_eq R
  omega

/-- An isotropic space of functions on a finite set `T` has dimension at most `|T| / 2`. Here `sw` is an involution of `T`, and the numbers `c x` are not zero. -/
theorem finrank_values_le {P T : Type*} [AddCommGroup P] [Module 𝕜 P] [Fintype T] (sw : T → T) (hsw : ∀ x, sw (sw x) = x) {c : T → 𝕜} (hc : ∀ x, c x ≠ 0)
    (ε : P →ₗ[𝕜] (T → 𝕜)) (hiso : ∀ p p', ∑ x, c x * (ε p x * ε p' (sw x)) = 0) : 2 * finrank 𝕜 (LinearMap.range ε) ≤ Fintype.card T := by
  let β : (T → 𝕜) →ₗ[𝕜] (T → 𝕜) →ₗ[𝕜] 𝕜 := LinearMap.mk₂ 𝕜 (fun a a' => ∑ x, c x * (a x * a' (sw x)))
    (fun a₁ a₂ a' => by simp only [Pi.add_apply, add_mul, mul_add, sum_add_distrib])
    (fun s a a' => by
      simp only [Pi.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun x _ => by ring)
    (fun a a₁ a₂ => by simp only [Pi.add_apply, mul_add, sum_add_distrib])
    (fun s a a' => by
      simp only [Pi.smul_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun x _ => by ring)
  have hβ : ∀ a a', β a a' = ∑ x, c x * (a x * a' (sw x)) := fun _ _ => rfl
  have h1 := finrank_isotropic β (fun y hy => funext fun x => ?_) (LinearMap.range ε) (by
    rintro _ ⟨p, rfl⟩ _ ⟨p', rfl⟩
    exact hiso p p')
  · rwa [finrank_pi] at h1
  · have h3 := hy (Pi.single (sw x) 1)
    rw [hβ, sum_eq_single (sw x) (fun x' _ hx' => by rw [Pi.single_eq_of_ne hx', zero_mul, mul_zero])
      (fun hx' => absurd (mem_univ _) hx'), Pi.single_eq_same, one_mul, hsw] at h3
    exact (mul_eq_zero.mp h3).resolve_left (hc _)

/-- A space with maps to `M` that detect everything modulo a subspace. -/
theorem finrank_le_of_quotient {K M : Type*} [AddCommGroup K] [Module 𝕜 K] [Module.Finite 𝕜 K] [AddCommGroup M]
    [Module 𝕜 M] [Module.Finite 𝕜 M] {N : ℕ} (θ : Fin N → (K →ₗ[𝕜] M)) (T : Submodule 𝕜 M)
    (h : ∀ k, (∀ j, θ j k ∈ T) → k = 0) : finrank 𝕜 K + N * finrank 𝕜 T ≤ N * finrank 𝕜 M := by
  let L : K →ₗ[𝕜] (Fin N → M ⧸ T) := LinearMap.pi fun j => T.mkQ.comp (θ j)
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro k hk
    apply h
    intro j
    exact (Submodule.Quotient.mk_eq_zero T).mp (congrFun hk j)
  have h1 := LinearMap.finrank_le_finrank_of_injective hinj
  rw [finrank_pi_fintype, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h1
  have h2 := T.finrank_quotient_add_finrank
  rw [← h2, mul_add]
  omega

end OddCrossing
