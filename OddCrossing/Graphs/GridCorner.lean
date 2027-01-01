module

public import OddCrossing.Graphs.Grid
public import OddCrossing.Graphs.Exchange

/-! The exchange lemma and the dimension for the spaces of `Grid.lean`. -/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
open Finset Module
open scoped BigOperators Classical

namespace OddCrossing.Grid

variable {𝕜 : Type} [Field 𝕜] [Infinite 𝕜]

open OddCrossing.Lines (Pol Pol_le Pol_mul Pol_zero Pol_zero_of_finite surjective_of_injective)

variable (𝕜) in
/-- The first factors in the decomposition of `ell σ x * ell (!σ) u`. -/
def facA (σ : Bool) : Fin 4 → (Fun 𝕜) := ![fun P => P σ * P (!σ), fun P => -P σ, fun P => -P (!σ), 1]

variable (𝕜) in
/-- The second factors. -/
def facB (σ : Bool) : Fin 4 → (Fun 𝕜) := ![1, fun P => P (!σ), fun P => P σ, fun P => P σ * P (!σ)]

theorem coord_self (σ : Bool) : (fun P => P σ : (Fun 𝕜)) ∈ Gr 𝕜 σ 1 1 := by
  have h : (fun P => P σ : (Fun 𝕜)) = -(ell σ 0) := by funext P; simp [ell]
  rw [h]; exact Submodule.neg_mem _ (Gr_le σ le_rfl (Nat.zero_le 1) (ell_mem_self σ 0))

theorem coord_other (σ : Bool) : (fun P => P (!σ) : (Fun 𝕜)) ∈ Gr 𝕜 σ 1 1 := by
  have h : (fun P => P (!σ) : (Fun 𝕜)) = -(ell (!σ) 0) := by funext P; simp [ell]
  rw [h]; exact Submodule.neg_mem _ (Gr_le σ (Nat.zero_le 1) le_rfl (ell_mem_other σ 0))

theorem coord_mul (σ : Bool) : (fun P => P σ * P (!σ) : (Fun 𝕜)) ∈ Gr 𝕜 σ 1 1 := by
  have h : (fun P => P σ * P (!σ) : (Fun 𝕜)) = ell σ 0 * ell (!σ) 0 := by
    funext P; simp only [Pi.mul_apply, ell]; ring
  rw [h]; exact ell_mul_self σ 0 (ell_mem_other σ 0)

theorem facA_mem (σ : Bool) (j : Fin 4) : facA 𝕜 σ j ∈ Gr 𝕜 σ 1 1 := by
  fin_cases j
  · exact coord_mul σ
  · exact Submodule.neg_mem _ (coord_self σ)
  · exact Submodule.neg_mem _ (coord_other σ)
  · exact one_mem σ 1 1

theorem facB_mem (σ : Bool) (j : Fin 4) : facB 𝕜 σ j ∈ Gr 𝕜 σ 1 1 := by
  fin_cases j
  · exact one_mem σ 1 1
  · exact coord_other σ
  · exact coord_self σ
  · exact coord_mul σ

theorem ell_mul_ell_apply (σ : Bool) (P Q : Bool → 𝕜) :
    ell σ (P σ) Q * ell (!σ) (P (!σ)) Q = ∑ j, facA 𝕜 σ j P * facB 𝕜 σ j Q := by
  simp only [Fin.sum_univ_four, facA, facB]
  simp only [Matrix.cons_val, Pi.one_apply, ell]
  ring

theorem ell_mul_ell (σ : Bool) (P : Bool → 𝕜) :
    ell σ (P σ) * ell (!σ) (P (!σ)) = ∑ j, facA 𝕜 σ j P • facB 𝕜 σ j := by
  funext Q
  have := ell_mul_ell_apply σ P Q
  simp only [Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact this

/-- A linear map is determined by the values at `P` of the images of the multiples of
`ell σ (P σ) * ell (!σ) (P (!σ))`. -/
theorem exchange_inj (σ : Bool) {a b : ℕ} (W : (Fun 𝕜) →ₗ[𝕜] (Fun 𝕜)) (hW : ∀ g ∈ Gr 𝕜 σ (a + 1) (b + 1), W g ∈ Gr 𝕜 σ a b)
    (h0 : ∀ P, ∀ h ∈ Gr 𝕜 σ a b, W (ell σ (P σ) * (ell (!σ) (P (!σ)) * h)) P = 0) :
    ∀ g ∈ Gr 𝕜 σ (a + 1) (b + 1), W g = 0 := by
  have h1 : ∀ x u, ∀ k ∈ Gr 𝕜 σ a (b + 1), W (ell σ x * k) (mk σ x u) = 0 := by
    intro x u k hk
    have := zero_count σ (a := a) (b := b)
      (LinearMap.pi fun u => (LinearMap.proj (R := 𝕜) (φ := fun _ : Bool → 𝕜 => 𝕜) (mk σ x u)).comp
        (W.comp (LinearMap.mulLeft 𝕜 (ell σ x))))
      (fun g hg => other_mem (hW _ (ell_mul_self σ x hg)) x)
      (fun u h hh => by
        have := h0 (mk σ x u) h hh
        rw [mk_self, mk_other] at this
        exact this) k hk
    exact congrFun this u
  intro g hg
  funext P
  rw [← mk_eta σ P]
  have hg' : g ∈ Gr 𝕜 (!σ) (b + 1) (a + 1) := by rwa [Gr_not]
  have := zero_count (!σ) (a := b + 1) (b := a)
    (LinearMap.pi fun x => (LinearMap.proj (R := 𝕜) (φ := fun _ : Bool → 𝕜 => 𝕜) (mk σ x (P (!σ)))).comp W)
    (fun g hg => self_mem (hW g (by rwa [Gr_not] at hg)) (P (!σ)))
    (fun x k hk => by
      rw [Bool.not_not]
      exact h1 x (P (!σ)) k (by rwa [Gr_not] at hk)) g hg'
  exact congrFun this (P σ)

/-- Every linear map from `Gr 𝕜 σ a b` to `Gr 𝕜 σ (a + 1) (b + 1)` comes from a linear map in the other direction. -/
theorem exchange_surj (σ : Bool) {a b : ℕ} (H : (Fun 𝕜) →ₗ[𝕜] (Fun 𝕜)) (hH : ∀ h ∈ Gr 𝕜 σ a b, H h ∈ Gr 𝕜 σ (a + 1) (b + 1)) :
    ∃ W : (Fun 𝕜) →ₗ[𝕜] (Fun 𝕜), (∀ g ∈ Gr 𝕜 σ (a + 1) (b + 1), W g ∈ Gr 𝕜 σ a b) ∧
      ∀ P, ∀ h ∈ Gr 𝕜 σ a b, W (ell σ (P σ) * (ell (!σ) (P (!σ)) * h)) P = H h P := by
  have hm : ∀ f ∈ Gr 𝕜 σ 1 1, ∀ h ∈ Gr 𝕜 σ a b, f * h ∈ Gr 𝕜 σ (a + 1) (b + 1) := by
    intro f hf h hh
    have := mul_mem σ hf hh
    rwa [add_comm 1 a, add_comm 1 b] at this
  let μ : Fin 4 → (Gr 𝕜 σ a b →ₗ[𝕜] Gr 𝕜 σ (a + 1) (b + 1)) := fun j =>
    { toFun := fun h => ⟨facB 𝕜 σ j * h.val, hm _ (facB_mem σ j) _ h.property⟩
      map_add' := by intro h h'; apply Subtype.ext; simp [mul_add]
      map_smul' := by intro c h; apply Subtype.ext; simp }
  let ν : Fin 4 → (Gr 𝕜 σ a b →ₗ[𝕜] Gr 𝕜 σ (a + 1) (b + 1)) := fun j =>
    { toFun := fun h => ⟨facA 𝕜 σ j * h.val, hm _ (facA_mem σ j) _ h.property⟩
      map_add' := by intro h h'; apply Subtype.ext; simp [mul_add]
      map_smul' := by intro c h; apply Subtype.ext; simp }
  let Γ : (Gr 𝕜 σ (a + 1) (b + 1) →ₗ[𝕜] Gr 𝕜 σ a b) →ₗ[𝕜] (Gr 𝕜 σ a b →ₗ[𝕜] Gr 𝕜 σ (a + 1) (b + 1)) :=
    { toFun := fun W => ∑ j, (ν j).comp (W.comp (μ j))
      map_add' := by
        intro W W'
        simp only [LinearMap.add_comp, LinearMap.comp_add, sum_add_distrib]
      map_smul' := by
        intro c W
        simp only [LinearMap.smul_comp, LinearMap.comp_smul, smul_sum, RingHom.id_apply] }
  have hΓ : ∀ (W : (Fun 𝕜) →ₗ[𝕜] (Fun 𝕜)) (W' : Gr 𝕜 σ (a + 1) (b + 1) →ₗ[𝕜] Gr 𝕜 σ a b), (∀ g, W g.val = (W' g).val) →
      ∀ P, ∀ h : Gr 𝕜 σ a b, W (ell σ (P σ) * (ell (!σ) (P (!σ)) * h.val)) P = (Γ W' h).val P := by
    intro W W' hWW P h
    have h1 : ell σ (P σ) * (ell (!σ) (P (!σ)) * h.val) = ∑ j, facA 𝕜 σ j P • (facB 𝕜 σ j * h.val) := by
      rw [← mul_assoc, ell_mul_ell, sum_mul]
      apply sum_congr rfl; intro j _
      rw [smul_mul_assoc]
    rw [h1, map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have h2 : (Γ W' h).val = ∑ j, facA 𝕜 σ j * (W' (μ j h)).val := by
      simp only [Γ, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply, Submodule.coe_sum]
      rfl
    rw [h2]
    simp only [Finset.sum_apply, Pi.mul_apply]
    apply sum_congr rfl; intro j _
    rw [← hWW]; rfl
  have hinj : Function.Injective Γ := by
    rw [injective_iff_map_eq_zero]
    intro W' hW'
    obtain ⟨W, hW⟩ := LinearMap.exists_extend ((Gr 𝕜 σ a b).subtype.comp W')
    have hW1 : ∀ g : Gr 𝕜 σ (a + 1) (b + 1), W g.val = (W' g).val := fun g => LinearMap.congr_fun hW g
    have h1 := exchange_inj σ W (fun g hg => by rw [hW1 ⟨g, hg⟩]; exact (W' ⟨g, hg⟩).property) (by
      intro P h hh
      rw [hΓ W W' hW1 P ⟨h, hh⟩, hW']; rfl)
    ext1 g
    apply Subtype.ext
    rw [← hW1, h1 _ g.property]; rfl
  obtain ⟨W', hW'⟩ := surjective_of_injective Γ hinj (H.restrict hH)
  obtain ⟨W, hW⟩ := LinearMap.exists_extend ((Gr 𝕜 σ a b).subtype.comp W')
  have hW1 : ∀ g : Gr 𝕜 σ (a + 1) (b + 1), W g.val = (W' g).val := fun g => LinearMap.congr_fun hW g
  refine ⟨W, fun g hg => by rw [hW1 ⟨g, hg⟩]; exact (W' ⟨g, hg⟩).property, ?_⟩
  intro P h hh
  rw [hΓ W W' hW1 P ⟨h, hh⟩, hW']
  rfl

/-- The dimension of `Gr 𝕜 σ a b` is at least `(a + 1) (b + 1)`. -/
theorem le_finrank (σ : Bool) (a b : ℕ) : (a + 1) * (b + 1) ≤ finrank 𝕜 (Gr 𝕜 σ a b) := by
  classical
  let t : ∀ {n : ℕ}, Fin n → 𝕜 := fun i => Infinite.natEmbedding 𝕜 (i : ℕ)
  have ht : ∀ n, Function.Injective (t (n := n)) := fun n i j h => Fin.ext ((Infinite.natEmbedding 𝕜).injective h)
  let f : Fin (a + 1) × Fin (b + 1) → Gr 𝕜 σ a b := fun p =>
    ⟨(∏ i ∈ univ.erase p.1, ell σ (t i)) * ∏ j ∈ univ.erase p.2, ell (!σ) (t j), by
      have h1 : ∏ i ∈ univ.erase p.1, ell σ (t i) ∈ Gr 𝕜 σ a 0 := by
        have := prod_ell_mem (!σ) (univ.erase p.1) t
        rw [Bool.not_not, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.add_sub_cancel,
          Gr_not] at this
        exact this
      have h2 : ∏ j ∈ univ.erase p.2, ell (!σ) (t j) ∈ Gr 𝕜 σ 0 b := by
        have := prod_ell_mem σ (univ.erase p.2) t
        rwa [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin, Nat.add_sub_cancel] at this
      have := mul_mem σ h1 h2
      rwa [add_zero, zero_add] at this⟩
  have hf : ∀ p q : Fin (a + 1) × Fin (b + 1), (f p).val (mk σ (t q.1) (t q.2)) =
      (∏ i ∈ univ.erase p.1, (t i - t q.1)) * ∏ j ∈ univ.erase p.2, (t j - t q.2) := by
    intro p q
    simp only [f, Pi.mul_apply, Finset.prod_apply, ell, mk_self, mk_other]
  have h0 : ∀ p q : Fin (a + 1) × Fin (b + 1), p ≠ q → (f p).val (mk σ (t q.1) (t q.2)) = 0 := by
    intro p q hpq
    rw [hf]
    by_cases h1 : p.1 = q.1
    · have h2 : q.2 ≠ p.2 := fun h => hpq (Prod.ext h1 h.symm)
      rw [prod_eq_zero (mem_erase.mpr ⟨h2, mem_univ _⟩) (sub_self _), mul_zero]
    · rw [prod_eq_zero (mem_erase.mpr ⟨Ne.symm h1, mem_univ _⟩) (sub_self _), zero_mul]
  have h1 : ∀ p : Fin (a + 1) × Fin (b + 1), (f p).val (mk σ (t p.1) (t p.2)) ≠ 0 := by
    intro p
    rw [hf]
    apply mul_ne_zero <;> apply prod_ne_zero_iff.mpr <;> intro i hi <;>
      exact sub_ne_zero.mpr ((ht _).ne (mem_erase.mp hi).1)
  have hli : LinearIndependent 𝕜 f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc q
    have h2 := congrArg (fun g : Gr 𝕜 σ a b => g.val (mk σ (t q.1) (t q.2))) hc
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Submodule.coe_zero, Pi.zero_apply] at h2
    rw [sum_eq_single q] at h2
    · exact (mul_eq_zero.mp h2).resolve_right (h1 q)
    · intro p _ hpq; rw [h0 p q hpq, mul_zero]
    · intro h; exact absurd (mem_univ _) h
  have h2 := hli.fintype_card_le_finrank
  rwa [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h2

end OddCrossing.Grid
