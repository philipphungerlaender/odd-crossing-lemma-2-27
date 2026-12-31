import OddCrossing.Tournament.ConstantData

/-! **Extremal constant data.** If there are data with a positive excess, there are data with the largest excess and, among these, with the smallest
dimension. They can be taken reduced: proper subspaces of the kernel of the functional have a negative degree, and the whole space has a larger
degree than every other subspace with the vector `e`. -/

set_option linter.unusedSectionVars false

noncomputable section
open Finset Module
open scoped Classical BigOperators

namespace OddCrossing

section Lattice

variable {K V E : Type} [Field K] [Fintype V] [AddCommGroup E] [Module K E] [FiniteDimensional K E]

/-- The degrees in a quotient. -/
theorem deg_quotient (b : ℕ) (Γ : V → Submodule K E) (K₀ : Submodule K E) (M : Submodule K (E ⧸ K₀)) :
    deg b (fun p => (Γ p).map K₀.mkQ) M + deg b Γ K₀ = deg b Γ (M.comap K₀.mkQ) := by
  have hle : K₀ ≤ M.comap K₀.mkQ := fun y hy => by
    have h0 : K₀.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hy
    rw [Submodule.mem_comap, h0]; exact Submodule.zero_mem _
  have h1 : (finrank K M : ℤ) + finrank K K₀ = finrank K (M.comap K₀.mkQ) := by
    have h2 := finrank_inf_ker_add (M.comap K₀.mkQ) K₀.mkQ
    rw [Submodule.ker_mkQ, inf_eq_right.mpr hle, Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective _)] at h2
    rw [← h2]; push_cast; ring
  have h2 : ∀ p, (finrank K (M ⊓ (Γ p).map K₀.mkQ : Submodule K (E ⧸ K₀)) : ℤ) + finrank K (K₀ ⊓ Γ p : Submodule K E) =
      finrank K (M.comap K₀.mkQ ⊓ Γ p : Submodule K E) := by
    intro p
    have h3 := finrank_inf_ker_add (M.comap K₀.mkQ ⊓ Γ p) K₀.mkQ
    have h4 : M.comap K₀.mkQ ⊓ Γ p ⊓ LinearMap.ker K₀.mkQ = K₀ ⊓ Γ p := by
      rw [Submodule.ker_mkQ, inf_right_comm, inf_eq_right.mpr hle]
    have h5 : (M.comap K₀.mkQ ⊓ Γ p).map K₀.mkQ = M ⊓ (Γ p).map K₀.mkQ := by
      rw [inf_comm, ← Submodule.map_inf_eq_map_inf_comap, inf_comm]
    rw [h4, h5] at h3
    rw [← h3]; push_cast; ring
  rw [deg, deg, deg, ← sum_congr rfl fun p _ => h2 p, sum_add_distrib, ← h1]
  ring

/-- The largest degrees in a quotient by a subspace that is itself of the largest degree. -/
theorem maxDeg_quotient (b : ℕ) (Γ : V → Submodule K E) (K₀ : Submodule K E) {P : Submodule K E → Prop} {L₀ : Submodule K E} (h₀ : P L₀)
    (hP : ∀ L, P L → P (L ⊔ K₀)) (hK : ∀ L, P L → deg b Γ (L ⊓ K₀) ≤ deg b Γ K₀) :
    maxDeg b (fun p => (Γ p).map K₀.mkQ) (fun M => P (M.comap K₀.mkQ)) + deg b Γ K₀ = maxDeg b Γ P := by
  have hcomap : ∀ L : Submodule K E, ((L ⊔ K₀).map K₀.mkQ).comap K₀.mkQ = L ⊔ K₀ := fun L => by
    rw [Submodule.comap_map_mkQ, sup_comm, sup_assoc, sup_idem]
  have h₁ : (fun M : Submodule K (E ⧸ K₀) => P (M.comap K₀.mkQ)) ((L₀ ⊔ K₀).map K₀.mkQ) := by
    change P _; rw [hcomap]; exact hP _ h₀
  refine le_antisymm ?_ ?_
  · obtain ⟨M, hM, h1⟩ := exists_maxDeg b (fun p => (Γ p).map K₀.mkQ) (P := fun M => P (M.comap K₀.mkQ)) h₁
    rw [← h1, deg_quotient]
    exact le_maxDeg b Γ hM
  · refine maxDeg_le b Γ h₀ fun L hL => ?_
    have h1 := deg_add_le b Γ L K₀
    have h2 := hK L hL
    have h3 := deg_quotient b Γ K₀ ((L ⊔ K₀).map K₀.mkQ)
    rw [hcomap] at h3
    have h4 : deg b (fun p => (Γ p).map K₀.mkQ) ((L ⊔ K₀).map K₀.mkQ) ≤ maxDeg b (fun p => (Γ p).map K₀.mkQ) (fun M => P (M.comap K₀.mkQ)) :=
      le_maxDeg b _ (P := fun M => P (M.comap K₀.mkQ)) (by rw [hcomap]; exact hP _ hL)
    linarith

/-- The degrees in a subspace. -/
theorem deg_restrict (b : ℕ) (Γ : V → Submodule K E) (X₀ : Submodule K E) (M : Submodule K X₀) :
    deg b (fun p => (Γ p).comap X₀.subtype) M = deg b Γ (M.map X₀.subtype) := by
  have h1 : ∀ p, (finrank K (M ⊓ (Γ p).comap X₀.subtype : Submodule K X₀) : ℤ) = finrank K (M.map X₀.subtype ⊓ Γ p : Submodule K E) := by
    intro p
    rw [Submodule.map_inf_eq_map_inf_comap, Submodule.finrank_map_subtype_eq]
  rw [deg, deg, sum_congr rfl fun p _ => h1 p, Submodule.finrank_map_subtype_eq]

/-- The largest degrees in a subspace that is itself of the largest degree. -/
theorem maxDeg_restrict (b : ℕ) (Γ : V → Submodule K E) (X₀ : Submodule K E) {P : Submodule K E → Prop} {L₀ : Submodule K E} (h₀ : P L₀)
    (hP : ∀ L, P L → P (L ⊓ X₀)) (hX : ∀ L, P L → deg b Γ (L ⊔ X₀) ≤ deg b Γ X₀) :
    maxDeg b (fun p => (Γ p).comap X₀.subtype) (fun M => P (M.map X₀.subtype)) = maxDeg b Γ P := by
  have hmap : ∀ L : Submodule K E, ((L ⊓ X₀).comap X₀.subtype).map X₀.subtype = L ⊓ X₀ := fun L => by
    rw [Submodule.map_comap_subtype, inf_comm, inf_assoc, inf_idem]
  have h₁ : (fun M : Submodule K X₀ => P (M.map X₀.subtype)) ((L₀ ⊓ X₀).comap X₀.subtype) := by
    change P _; rw [hmap]; exact hP _ h₀
  refine le_antisymm ?_ ?_
  · obtain ⟨M, hM, h1⟩ := exists_maxDeg b (fun p => (Γ p).comap X₀.subtype) (P := fun M => P (M.map X₀.subtype)) h₁
    rw [← h1, deg_restrict]
    exact le_maxDeg b Γ hM
  · refine maxDeg_le b Γ h₀ fun L hL => ?_
    have h1 := deg_add_le b Γ L X₀
    have h2 := hX L hL
    have h3 := deg_restrict b Γ X₀ ((L ⊓ X₀).comap X₀.subtype)
    rw [hmap] at h3
    have h4 : deg b (fun p => (Γ p).comap X₀.subtype) ((L ⊓ X₀).comap X₀.subtype) ≤
        maxDeg b (fun p => (Γ p).comap X₀.subtype) (fun M => P (M.map X₀.subtype)) :=
      le_maxDeg b _ (P := fun M => P (M.map X₀.subtype)) (by rw [hmap]; exact hP _ hL)
    linarith

end Lattice

section Reduction

variable {K V E : Type} [Field K] [Fintype V] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
  {e : E} {β : E →ₗ[K] K} {Γ : V → Submodule K E} {b r : ℕ}

theorem twistIf_quotient (S : V → Prop) {K₀ : Submodule K E} (hK : K₀ ≤ LinearMap.ker β) :
    twistIf (K₀.mkQ e) (K₀.liftQ β hK) S (fun p => (Γ p).map K₀.mkQ) = fun p => (twistIf e β S Γ p).map K₀.mkQ := by
  funext p
  unfold twistIf
  split_ifs
  · rw [← Submodule.map_comp, ← Submodule.map_comp]
    congr 1
  · rfl

theorem values_quotient (h2 : (2 : K) = 0) (hβ : β e = 0) (T : V → V → Prop) {K₀ : Submodule K E} (hK : K₀ ≤ LinearMap.ker β) (hz : deg b Γ K₀ = zMax b β Γ) :
    psiVal b r T (K₀.mkQ e) (K₀.liftQ β hK) (fun p => (Γ p).map K₀.mkQ) = psiVal b r T e β Γ ∧
      fVal b (K₀.mkQ e) (K₀.liftQ β hK) (fun p => (Γ p).map K₀.mkQ) = fVal b e β Γ := by
  have hle : ∀ L : Submodule K E, deg b Γ (L ⊓ K₀) ≤ deg b Γ K₀ := fun L => by
    rw [hz]; exact le_maxDeg b Γ (P := fun L => L ≤ LinearMap.ker β) (inf_le_right.trans hK)
  have h3 : zMax b (K₀.liftQ β hK) (fun p => (Γ p).map K₀.mkQ) + deg b Γ K₀ = zMax b β Γ := by
    have h4 := maxDeg_quotient b Γ K₀ (P := fun L => L ≤ LinearMap.ker β) (L₀ := ⊥) bot_le (fun L hL => sup_le hL hK) fun L _ => hle L
    rw [zMax, zMax, ← h4]
    congr 2
    refine funext fun M => propext ⟨fun h y hy => h hy, fun h y hy => ?_⟩
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective K₀ y
    exact h hy
  have h4 : tMax b (K₀.mkQ e) (fun p => (Γ p).map K₀.mkQ) + deg b Γ K₀ = tMax b e Γ :=
    maxDeg_quotient b Γ K₀ (P := fun L => e ∈ L) (L₀ := ⊤) Submodule.mem_top (fun L hL => Submodule.mem_sup_left hL) fun L _ => hle L
  have h5 : ∀ S : V → Prop, gMax b (K₀.mkQ e) (K₀.liftQ β hK) (fun p => (Γ p).map K₀.mkQ) S + deg b Γ K₀ = gMax b e β Γ S := by
    intro S
    have h6 := maxDeg_quotient b (twistIf e β S Γ) K₀ (P := fun _ => True) (L₀ := ⊥) trivial (fun _ _ => trivial) fun L _ => by
      rw [deg_twistIf_of_le_ker h2 hβ b (inf_le_right.trans hK), deg_twistIf_of_le_ker h2 hβ b hK]; exact hle L
    rw [deg_twistIf_of_le_ker h2 hβ b hK, ← twistIf_quotient S hK] at h6
    exact h6
  have h6 : fVal b (K₀.mkQ e) (K₀.liftQ β hK) (fun p => (Γ p).map K₀.mkQ) = fVal b e β Γ := by unfold fVal; linarith
  refine ⟨?_, h6⟩
  unfold psiVal
  rw [h6]
  congr 1
  exact sum_congr rfl fun p _ => by linarith [h5 (twinArc T p)]

theorem twistIf_restrict (h2 : (2 : K) = 0) (hβ : β e = 0) (S : V → Prop) {X₀ : Submodule K E} (hX : e ∈ X₀) :
    twistIf (⟨e, hX⟩ : X₀) (β.comp X₀.subtype) S (fun p => (Γ p).comap X₀.subtype) = fun p => (twistIf e β S Γ p).comap X₀.subtype := by
  funext p
  ext y
  rw [mem_twistIf h2 (by exact hβ), Submodule.mem_comap, Submodule.mem_comap, mem_twistIf h2 hβ, twistIfMap_apply, twistIfMap_apply]
  rfl

theorem values_restrict (h2 : (2 : K) = 0) (hβ : β e = 0) (T : V → V → Prop) {X₀ : Submodule K E} (hX : e ∈ X₀) (ht : deg b Γ X₀ = tMax b e Γ) :
    psiVal b r T (⟨e, hX⟩ : X₀) (β.comp X₀.subtype) (fun p => (Γ p).comap X₀.subtype) = psiVal b r T e β Γ ∧
      fVal b (⟨e, hX⟩ : X₀) (β.comp X₀.subtype) (fun p => (Γ p).comap X₀.subtype) = fVal b e β Γ := by
  have hle : ∀ L : Submodule K E, deg b Γ (L ⊔ X₀) ≤ deg b Γ X₀ := fun L => by
    rw [ht]; exact le_maxDeg b Γ (P := fun L => e ∈ L) (Submodule.mem_sup_right hX)
  have h3 : zMax b (β.comp X₀.subtype) (fun p => (Γ p).comap X₀.subtype) = zMax b β Γ := by
    have h4 := maxDeg_restrict b Γ X₀ (P := fun L => L ≤ LinearMap.ker β) (L₀ := ⊥) bot_le (fun L hL => inf_le_left.trans hL) fun L _ => hle L
    rw [zMax, zMax, ← h4]
    congr 1
    refine funext fun M => propext ?_
    rw [Submodule.map_le_iff_le_comap]
    rfl
  have h4 : tMax b (⟨e, hX⟩ : X₀) (fun p => (Γ p).comap X₀.subtype) = tMax b e Γ := by
    have h5 := maxDeg_restrict b Γ X₀ (P := fun L => e ∈ L) (L₀ := ⊤) Submodule.mem_top (fun L hL => ⟨hL, hX⟩) fun L _ => hle L
    rw [tMax, tMax, ← h5]
    congr 1
    refine funext fun M => propext ⟨fun h => ⟨_, h, rfl⟩, ?_⟩
    rintro ⟨y, hy, h6⟩
    have h7 : y = ⟨e, hX⟩ := Subtype.ext h6
    rwa [h7] at hy
  have h5 : ∀ S : V → Prop, gMax b (⟨e, hX⟩ : X₀) (β.comp X₀.subtype) (fun p => (Γ p).comap X₀.subtype) S = gMax b e β Γ S := by
    intro S
    have h6 := maxDeg_restrict b (twistIf e β S Γ) X₀ (P := fun _ => True) (L₀ := ⊥) trivial (fun _ _ => trivial) fun L _ => by
      rw [deg_twistIf_of_mem h2 hβ b (Submodule.mem_sup_right hX), deg_twistIf_of_mem h2 hβ b hX]; exact hle L
    rw [← twistIf_restrict h2 hβ S hX] at h6
    exact h6
  have h6 : fVal b (⟨e, hX⟩ : X₀) (β.comp X₀.subtype) (fun p => (Γ p).comap X₀.subtype) = fVal b e β Γ := by unfold fVal; rw [h3, h4]
  refine ⟨?_, h6⟩
  unfold psiVal
  rw [h6, h3]
  congr 1
  exact sum_congr rfl fun p _ => by rw [h5 (twinArc T p)]

/-- If the vector `e` lies in a subspace of the largest degree in the kernel of the functional, there is no excess. -/
theorem psiVal_nonpos_of_mem (h2 : (2 : K) = 0) (hβ : β e = 0) (hV : Fintype.card V = b + r) (T : V → V → Prop) {K₀ : Submodule K E}
    (hK : K₀ ≤ LinearMap.ker β) (hz : deg b Γ K₀ = zMax b β Γ) (he : e ∈ K₀) : psiVal b r T e β Γ ≤ 0 := by
  have h3 : ∀ S : V → Prop, gMax b e β Γ S ≤ tMax b e Γ := by
    intro S
    refine maxDeg_le b _ (P := fun _ => True) (L₀ := ⊥) trivial fun L _ => ?_
    have h4 := deg_add_le b (twistIf e β S Γ) L K₀
    rw [deg_twistIf_of_le_ker h2 hβ b hK, deg_twistIf_of_le_ker h2 hβ b (inf_le_right.trans hK),
      deg_twistIf_of_mem h2 hβ b (Submodule.mem_sup_right he)] at h4
    have h5 : deg b Γ (L ⊓ K₀) ≤ zMax b β Γ := le_maxDeg b Γ (P := fun L => L ≤ LinearMap.ker β) (inf_le_right.trans hK)
    have h6 : deg b Γ (L ⊔ K₀) ≤ tMax b e Γ := le_maxDeg b Γ (P := fun L => e ∈ L) (Submodule.mem_sup_right he)
    linarith
  have h4 : ∑ p : V × Bool, (gMax b e β Γ (twinArc T p) - zMax b β Γ) ≤ ∑ _p : V × Bool, (tMax b e Γ - zMax b β Γ) :=
    sum_le_sum fun p _ => by linarith [h3 (twinArc T p)]
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_bool, hV, nsmul_eq_mul] at h4
  have h5 := tMax_le (Γ := Γ) h2 hβ hV
  have h6 : (0 : ℤ) ≤ b * (zMax b β Γ + r - tMax b e Γ) := mul_nonneg (Int.natCast_nonneg b) (by linarith)
  unfold psiVal fVal
  push_cast at h4
  nlinarith

/-- Without a functional there is no excess. -/
theorem psiVal_nonpos_of_zero (b r : ℕ) (T : V → V → Prop) (e : E) (Γ : V → Submodule K E) : psiVal b r T e 0 Γ ≤ 0 := by
  have h3 : ∀ S : V → Prop, gMax b e (0 : E →ₗ[K] K) Γ S ≤ zMax b (0 : E →ₗ[K] K) Γ := by
    intro S
    refine maxDeg_le b _ (P := fun _ => True) (L₀ := ⊥) trivial fun L _ => ?_
    have h4 : twistIf e (0 : E →ₗ[K] K) S Γ = Γ := by
      funext p
      unfold twistIf
      split_ifs
      · have h5 : twist e (0 : E →ₗ[K] K) = LinearMap.id := LinearMap.ext fun y => by
          rw [twist_apply, LinearMap.zero_apply, zero_smul, add_zero]; rfl
        rw [h5, Submodule.map_id]
      · rfl
    rw [h4]
    exact le_maxDeg b Γ (P := fun L => L ≤ LinearMap.ker (0 : E →ₗ[K] K)) (by rw [LinearMap.ker_zero]; exact le_top)
  have h4 : ∑ p : V × Bool, (gMax b e (0 : E →ₗ[K] K) Γ (twinArc T p) - zMax b (0 : E →ₗ[K] K) Γ) ≤ 0 :=
    sum_nonpos fun p _ => by linarith [h3 (twinArc T p)]
  have h5 : 0 ≤ 2 * (r : ℤ) * fVal b e (0 : E →ₗ[K] K) Γ := mul_nonneg (by positivity) (fVal_nonneg b e _ Γ)
  unfold psiVal
  linarith

end Reduction

section Extremal

variable {K V : Type} [Field K] [Fintype V]

/-- Data with the largest excess and, among these, with the smallest dimension, and reduced. -/
structure Extremal (K : Type) [Field K] {V : Type} [Fintype V] (b r : ℕ) (T : V → V → Prop) {E : Type} [AddCommGroup E] [Module K E] [FiniteDimensional K E] (e : E) (β : E →ₗ[K] K)
    (Γ : V → Submodule K E) : Prop where
  ne_zero : e ≠ 0
  apply_eq_zero : β e = 0
  pos : 0 < psiVal b r T e β Γ
  le_psi : ∀ (E' : Type) [AddCommGroup E'] [Module K E'] [FiniteDimensional K E'] (e' : E') (β' : E' →ₗ[K] K) (Γ' : V → Submodule K E'),
    e' ≠ 0 → β' e' = 0 → psiVal b r T e' β' Γ' ≤ psiVal b r T e β Γ
  f_le : ∀ (E' : Type) [AddCommGroup E'] [Module K E'] [FiniteDimensional K E'] (e' : E') (β' : E' →ₗ[K] K) (Γ' : V → Submodule K E'),
    e' ≠ 0 → β' e' = 0 → psiVal b r T e' β' Γ' = psiVal b r T e β Γ → fVal b e β Γ ≤ fVal b e' β' Γ'
  ker_neg : ∀ L ≤ LinearMap.ker β, L ≠ ⊥ → deg b Γ L < 0
  lt_top : ∀ X, e ∈ X → X ≠ ⊤ → deg b Γ X < deg b Γ ⊤
  functional_ne_zero : β ≠ 0

/-- **If there are data with a positive excess, there are extremal ones.** -/
theorem exists_extremal (h2 : (2 : K) = 0) {b r : ℕ} (hV : Fintype.card V = b + r) (T : V → V → Prop)
    (h : ∃ (E : Type) (_ : AddCommGroup E) (_ : Module K E) (_ : FiniteDimensional K E) (e : E) (β : E →ₗ[K] K) (Γ : V → Submodule K E),
      e ≠ 0 ∧ β e = 0 ∧ 0 < psiVal b r T e β Γ) :
    ∃ (E : Type) (_ : AddCommGroup E) (_ : Module K E) (_ : FiniteDimensional K E) (e : E) (β : E →ₗ[K] K) (Γ : V → Submodule K E),
      Extremal K b r T e β Γ := by
  let D : ℤ → ℤ → ℕ → Prop := fun m f d =>
    ∃ (E : Type) (_ : AddCommGroup E) (_ : Module K E) (_ : FiniteDimensional K E) (e : E) (β : E →ₗ[K] K) (Γ : V → Submodule K E),
      e ≠ 0 ∧ β e = 0 ∧ psiVal b r T e β Γ = m ∧ fVal b e β Γ = f ∧ finrank K E = d
  -- the largest excess
  obtain ⟨M, ⟨f₁, d₁, hM⟩, hMmax⟩ := Int.exists_greatest_of_bdd (P := fun m => ∃ f d, D m f d)
    ⟨2 * Fintype.card V * r, by
      rintro m ⟨f, d, E, _, _, _, e, β, Γ, _, hβ, rfl, _⟩
      exact psiVal_le h2 hβ hV T⟩
    (by obtain ⟨E, i1, i2, i3, e, β, Γ, he, hβ, _⟩ := h; exact ⟨_, _, _, E, i1, i2, i3, e, β, Γ, he, hβ, rfl, rfl, rfl⟩)
  have hM0 : 0 < M := by
    obtain ⟨E, i1, i2, i3, e, β, Γ, he, hβ, hpos⟩ := h
    exact hpos.trans_le (hMmax _ ⟨_, _, E, i1, i2, i3, e, β, Γ, he, hβ, rfl, rfl, rfl⟩)
  -- the smallest dimension
  obtain ⟨f, ⟨d₂, hf⟩, hfmin⟩ := Int.exists_least_of_bdd (P := fun f => ∃ d, D M f d)
    ⟨0, by
      rintro f ⟨d, E, _, _, _, e, β, Γ, _, hβ, _, rfl, _⟩
      exact fVal_nonneg b e β Γ⟩ ⟨f₁, d₁, hM⟩
  have hex : ∃ d, D M f d := ⟨d₂, hf⟩
  obtain ⟨E, i1, i2, i3, e, β, Γ, he, hβ, hψ, hfe, hd⟩ := Nat.find_spec hex
  have hmin : ∀ (E' : Type) [AddCommGroup E'] [Module K E'] [FiniteDimensional K E'] (e' : E') (β' : E' →ₗ[K] K) (Γ' : V → Submodule K E'),
      e' ≠ 0 → β' e' = 0 → psiVal b r T e' β' Γ' = psiVal b r T e β Γ → fVal b e' β' Γ' = fVal b e β Γ → finrank K E ≤ finrank K E' := by
    intro E' _ _ _ e' β' Γ' h3 h4 h5 h6
    rw [hd]
    exact Nat.find_min' hex ⟨E', inferInstance, inferInstance, inferInstance, e', β', Γ', h3, h4, h5.trans hψ, h6.trans hfe, rfl⟩
  refine ⟨E, i1, i2, i3, e, β, Γ, he, hβ, by rw [hψ]; exact hM0, ?_, ?_, ?_, ?_, ?_⟩
  · intro E' _ _ _ e' β' Γ' h3 h4
    rw [hψ]
    exact hMmax _ ⟨_, _, E', inferInstance, inferInstance, inferInstance, e', β', Γ', h3, h4, rfl, rfl, rfl⟩
  · intro E' _ _ _ e' β' Γ' h3 h4 h5
    rw [hfe]
    exact hfmin _ ⟨_, E', inferInstance, inferInstance, inferInstance, e', β', Γ', h3, h4, h5.trans hψ, rfl, rfl⟩
  · -- subspaces of the kernel
    intro L hL hL0
    by_contra hdeg
    rw [not_lt] at hdeg
    obtain ⟨K₀, hK, hz⟩ := exists_maxDeg b Γ (P := fun L => L ≤ LinearMap.ker β) (L₀ := ⊥) bot_le
    have h3 : ∃ K₀ ≤ LinearMap.ker β, K₀ ≠ ⊥ ∧ deg b Γ K₀ = zMax b β Γ := by
      by_cases h4 : K₀ = ⊥
      · refine ⟨L, hL, hL0, le_antisymm (le_maxDeg b Γ (P := fun L => L ≤ LinearMap.ker β) hL) ?_⟩
        rw [h4, deg_bot] at hz
        change maxDeg b Γ (fun L => L ≤ LinearMap.ker β) ≤ _
        rw [← hz]; exact hdeg
      · exact ⟨K₀, hK, h4, hz⟩
    obtain ⟨K₀, hK, h0, hz⟩ := h3
    by_cases h4 : e ∈ K₀
    · have h5 := psiVal_nonpos_of_mem (r := r) h2 hβ hV T hK hz h4
      rw [hψ] at h5; omega
    · have h5 := values_quotient (r := r) h2 hβ T hK hz
      have h6 := hmin (E ⧸ K₀) (K₀.mkQ e) (K₀.liftQ β hK) (fun p => (Γ p).map K₀.mkQ) (fun h => h4 ((Submodule.Quotient.mk_eq_zero _).mp h)) hβ h5.1 h5.2
      have h7 := Submodule.finrank_quotient_add_finrank K₀
      have h8 : 0 < finrank K K₀ := Nat.pos_of_ne_zero fun h => h0 (Submodule.finrank_eq_zero.mp h)
      omega
  · -- subspaces with the vector
    intro X hX hXtop
    by_contra hdeg
    rw [not_lt] at hdeg
    obtain ⟨X₀, hX₀, ht⟩ := exists_maxDeg b Γ (P := fun L => e ∈ L) (L₀ := ⊤) Submodule.mem_top
    have h3 : ∃ X₀, e ∈ X₀ ∧ X₀ ≠ ⊤ ∧ deg b Γ X₀ = tMax b e Γ := by
      by_cases h4 : X₀ = ⊤
      · refine ⟨X, hX, hXtop, le_antisymm (le_maxDeg b Γ (P := fun L => e ∈ L) hX) ?_⟩
        rw [h4] at ht
        change maxDeg b Γ (fun L => e ∈ L) ≤ _
        rw [← ht]; exact hdeg
      · exact ⟨X₀, hX₀, h4, ht⟩
    obtain ⟨X₀, hX₀, h0, ht⟩ := h3
    have h5 := values_restrict (r := r) h2 hβ T hX₀ ht
    have h6 := hmin X₀ ⟨e, hX₀⟩ (β.comp X₀.subtype) (fun p => (Γ p).comap X₀.subtype) (fun h => he (congrArg Subtype.val h)) hβ h5.1 h5.2
    exact absurd (Submodule.finrank_lt h0) (not_lt.mpr h6)
  · rintro rfl
    have h5 := psiVal_nonpos_of_zero b r T e Γ
    rw [hψ] at h5; omega

end Extremal

end OddCrossing
