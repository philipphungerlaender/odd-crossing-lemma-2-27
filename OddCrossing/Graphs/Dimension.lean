module

public import Mathlib.Data.Sym.Card
public import OddCrossing.Graphs.GridCorner

/-! The dimensions of the spaces of polynomials. -/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
open Finset Module
open scoped BigOperators Classical

namespace OddCrossing.Lines

variable {𝕜 : Type} [Field 𝕜] [Infinite 𝕜]

/-- The dimension of `Sy 𝕜 k` is `(k + 2) choose 2`. -/
theorem finrank_Sy (k : ℕ) : finrank 𝕜 (Sy 𝕜 k) = (k + 2).choose 2 := by
  classical
  refine le_antisymm ?_ (choose_le_finrank k)
  let t : Fin (k + 1) → 𝕜 := fun i => Infinite.natEmbedding 𝕜 (i : ℕ)
  have ht : Function.Injective t := fun i j h => Fin.ext ((Infinite.natEmbedding 𝕜).injective h)
  have hc : (univ.image t).card = k + 1 := by rw [card_image_of_injective _ ht, card_univ, Fintype.card_fin]
  let L : Sy 𝕜 k →ₗ[𝕜] (Sym2 (Fin (k + 1)) → 𝕜) :=
    { toFun := fun f => Sym2.lift ⟨fun i j => f.val (t i) (t j), fun i j => symm_of_mem f.property _ _⟩
      map_add' := fun f g => funext fun s => by induction s using Sym2.ind with | _ i j => rfl
      map_smul' := fun a f => funext fun s => by induction s using Sym2.ind with | _ i j => rfl }
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have h1 : ∀ i j, f.val (t i) (t j) = 0 := fun i j => congrFun hf s(i, j)
    have h2 : ∀ i, f.val (t i) = 0 := fun i => Pol_zero (right_mem f.property _) (univ.image t) (by omega) fun s hs => by
      obtain ⟨j, -, rfl⟩ := mem_image.mp hs
      exact h1 i j
    apply Subtype.ext
    funext y v
    exact congrFun (Pol_zero (left_mem f.property v) (univ.image t) (by omega) fun s hs => by
      obtain ⟨i, -, rfl⟩ := mem_image.mp hs
      rw [h2 i]; rfl) y
  have h1 := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [finrank_pi, Sym2.card, Fintype.card_fin] at h1

end OddCrossing.Lines

namespace OddCrossing.Grid

variable {𝕜 : Type} [Field 𝕜] [Infinite 𝕜]

open OddCrossing.Lines (Pol Pol_zero)

/-- The dimension of `Gr 𝕜 σ a b` is `(a + 1) (b + 1)`. -/
theorem finrank_Gr (σ : Bool) (a b : ℕ) : finrank 𝕜 (Gr 𝕜 σ a b) = (a + 1) * (b + 1) := by
  classical
  refine le_antisymm ?_ (le_finrank σ a b)
  let t : ∀ {n : ℕ}, Fin n → 𝕜 := fun i => Infinite.natEmbedding 𝕜 (i : ℕ)
  have ht : ∀ n, Function.Injective (t (n := n)) := fun n i j h => Fin.ext ((Infinite.natEmbedding 𝕜).injective h)
  have hc : ∀ n, (univ.image (t (n := n))).card = n := fun n => by
    rw [card_image_of_injective _ (ht n), card_univ, Fintype.card_fin]
  let L : Gr 𝕜 σ a b →ₗ[𝕜] (Fin (a + 1) × Fin (b + 1) → 𝕜) :=
    { toFun := fun f p => f.val (mk σ (t p.1) (t p.2))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro f hf
    have h2 : ∀ i : Fin (a + 1), (fun u => f.val (mk σ (t i) u)) = 0 := fun i =>
      Pol_zero (other_mem f.property _) (univ.image (t (n := b + 1))) (by rw [hc]; omega) fun s hs => by
        obtain ⟨j, -, rfl⟩ := mem_image.mp hs
        exact congrFun hf (i, j)
    apply Subtype.ext
    funext P
    rw [← mk_eta σ P]
    exact congrFun (Pol_zero (self_mem f.property (P (!σ))) (univ.image (t (n := a + 1))) (by rw [hc]; omega) fun s hs => by
      obtain ⟨i, -, rfl⟩ := mem_image.mp hs
      exact congrFun (h2 i) _) (P σ)
  have h1 := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h1

end OddCrossing.Grid
