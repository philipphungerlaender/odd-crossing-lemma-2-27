module

public import OddCrossing.Graphs.Lines

/-! The exchange lemma for linear maps between the spaces `Sy 𝕜 k`, and their dimension. -/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
open Finset Module
open scoped BigOperators Classical

namespace OddCrossing.Lines

variable {𝕜 : Type} [Field 𝕜] [Infinite 𝕜]

theorem L_fg : (L 𝕜).FG := by
  obtain ⟨a, b, c, hab, hac, hbc⟩ := exists_three 𝕜
  have h : L 𝕜 = Submodule.span 𝕜 {ell a, ell b, ell c} := by
    refine le_antisymm (L_le_span hab hac hbc) (Submodule.span_le.mpr ?_)
    rintro f (rfl | rfl | rfl) <;> exact ell_mem _
  rw [h]
  exact Submodule.fg_span (Set.toFinite _)

instance finite_Sy (k : ℕ) : Module.Finite 𝕜 (Sy 𝕜 k) := Module.Finite.iff_fg.mpr (L_fg.pow k)

variable (𝕜) in
/-- The function `y + v`. -/
def sig : (Fun 𝕜) := fun y v => y + v

variable (𝕜) in
/-- The function `y v`. -/
def pr : (Fun 𝕜) := fun y v => y * v

theorem sig_mem : (sig 𝕜) ∈ Sy 𝕜 1 := by
  have h : (sig 𝕜) = (ell 0 - ell 1) + 1 := by
    funext y v; simp only [Pi.add_apply, Pi.sub_apply, Pi.one_apply, ell, sig]; ring
  rw [h]
  exact Submodule.add_mem _ (Submodule.sub_mem _ (ell_mem_one _) (ell_mem_one _)) (one_mem 1)

theorem pr_mem : (pr 𝕜) ∈ Sy 𝕜 1 := by
  have h : (pr 𝕜) = ell 0 := by funext y v; simp only [ell, pr]; ring
  rw [h]; exact ell_mem_one 0

variable (𝕜) in
/-- The first factors in the decomposition of `ell x * ell u`. -/
def facA : Fin 6 → (Fun 𝕜) := ![(pr 𝕜) * (pr 𝕜), -((sig 𝕜) * (pr 𝕜)), (sig 𝕜) * (sig 𝕜) - (2 : 𝕜) • (pr 𝕜), (pr 𝕜), -(sig 𝕜), 1]

variable (𝕜) in
/-- The second factors in the decomposition of `ell x * ell u`. -/
def facB : Fin 6 → (Fun 𝕜) := ![1, (sig 𝕜), (pr 𝕜), (sig 𝕜) * (sig 𝕜), (sig 𝕜) * (pr 𝕜), (pr 𝕜) * (pr 𝕜)]

theorem facA_mem (j : Fin 6) : facA 𝕜 j ∈ Sy 𝕜 2 := by
  have h1 : Sy 𝕜 1 ≤ Sy 𝕜 2 := Sy_le (by norm_num)
  have h2 : ∀ f ∈ Sy 𝕜 1, ∀ g ∈ Sy 𝕜 1, f * g ∈ Sy 𝕜 2 := fun f hf g hg => mul_mem hf hg
  fin_cases j
  · exact h2 _ pr_mem _ pr_mem
  · exact Submodule.neg_mem _ (h2 _ sig_mem _ pr_mem)
  · exact Submodule.sub_mem _ (h2 _ sig_mem _ sig_mem) (Submodule.smul_mem _ _ (h1 pr_mem))
  · exact h1 pr_mem
  · exact Submodule.neg_mem _ (h1 sig_mem)
  · exact one_mem 2

theorem facB_mem (j : Fin 6) : facB 𝕜 j ∈ Sy 𝕜 2 := by
  have h1 : Sy 𝕜 1 ≤ Sy 𝕜 2 := Sy_le (by norm_num)
  have h2 : ∀ f ∈ Sy 𝕜 1, ∀ g ∈ Sy 𝕜 1, f * g ∈ Sy 𝕜 2 := fun f hf g hg => mul_mem hf hg
  fin_cases j
  · exact one_mem 2
  · exact h1 sig_mem
  · exact h1 pr_mem
  · exact h2 _ sig_mem _ sig_mem
  · exact h2 _ sig_mem _ pr_mem
  · exact h2 _ pr_mem _ pr_mem

theorem ell_mul_ell_apply (x u y v : 𝕜) :
    ell x y v * ell u y v = ∑ j, facA 𝕜 j x u * facB 𝕜 j y v := by
  simp only [Fin.sum_univ_six, facA, facB]
  simp only [Matrix.cons_val, Pi.mul_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
  simp only [sig, pr, ell]
  ring

theorem ell_mul_ell (x u : 𝕜) : ell x * ell u = ∑ j, facA 𝕜 j x u • facB 𝕜 j := by
  funext y v
  have := ell_mul_ell_apply x u y v
  simp only [Pi.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact this

theorem ell_swap (x u y v : 𝕜) : ell x y v * ell u y v = ell y x u * ell v x u := by
  simp only [ell]; ring

/-- A linear map from `Sy 𝕜 (m + 2)` to `Sy 𝕜 m` is determined by the values at `(x, u)` of the images of the
multiples of `ell x * ell u`. -/
theorem exchange_inj {m : ℕ} (W : (Fun 𝕜) →ₗ[𝕜] (Fun 𝕜)) (hW : ∀ g ∈ Sy 𝕜 (m + 2), W g ∈ Sy 𝕜 m)
    (h0 : ∀ x u, ∀ h ∈ Sy 𝕜 m, W (ell x * (ell u * h)) x u = 0) : ∀ g ∈ Sy 𝕜 (m + 2), W g = 0 := by
  have h1 : ∀ x u, ∀ k ∈ Sy 𝕜 (m + 1), W (ell x * k) x u = 0 := by
    intro x u k hk
    have := zero_count (m := m) ((LinearMap.proj x).comp (W.comp (LinearMap.mulLeft 𝕜 (ell x))))
      (fun g hg => right_mem (hW _ (ell_mul_mem x hg)) x) (fun u h hh => h0 x u h hh) k hk
    exact congrFun this u
  intro g hg
  funext x u
  have := zero_count (m := m + 1)
    (LinearMap.pi fun x => (LinearMap.proj (R := 𝕜) (φ := fun _ : 𝕜 => 𝕜) u).comp
      ((LinearMap.proj (R := 𝕜) (φ := fun _ : 𝕜 => 𝕜 → 𝕜) x).comp W))
    (fun g hg => Pol_le (Nat.le_succ m) (left_mem (hW g hg) u)) (fun x k hk => h1 x u k hk) g hg
  exact congrFun this x

theorem surjective_of_injective {A B : Type*} [AddCommGroup A] [Module 𝕜 A] [Module.Finite 𝕜 A] [AddCommGroup B]
    [Module 𝕜 B] [Module.Finite 𝕜 B] (Γ : (A →ₗ[𝕜] B) →ₗ[𝕜] (B →ₗ[𝕜] A)) (h : Function.Injective Γ) :
    Function.Surjective Γ := by
  have hfin : finrank 𝕜 (A →ₗ[𝕜] B) = finrank 𝕜 (B →ₗ[𝕜] A) := by
    rw [finrank_linearMap, finrank_linearMap, mul_comm]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp h

/-- Every linear map from `Sy 𝕜 m` to `Sy 𝕜 (m + 2)` comes from a linear map from `Sy 𝕜 (m + 2)` to `Sy 𝕜 m`. -/
theorem exchange_surj {m : ℕ} (H : (Fun 𝕜) →ₗ[𝕜] (Fun 𝕜)) (hH : ∀ h ∈ Sy 𝕜 m, H h ∈ Sy 𝕜 (m + 2)) :
    ∃ W : (Fun 𝕜) →ₗ[𝕜] (Fun 𝕜), (∀ g ∈ Sy 𝕜 (m + 2), W g ∈ Sy 𝕜 m) ∧
      ∀ x u, ∀ h ∈ Sy 𝕜 m, W (ell x * (ell u * h)) x u = H h x u := by
  have hmem : ∀ (j : Fin 6) (h : Sy 𝕜 m), facB 𝕜 j * h.val ∈ Sy 𝕜 (m + 2) := by
    intro j h; rw [add_comm]; exact mul_mem (facB_mem j) h.property
  let μ : Fin 6 → (Sy 𝕜 m →ₗ[𝕜] Sy 𝕜 (m + 2)) := fun j =>
    { toFun := fun h => ⟨facB 𝕜 j * h.val, hmem j h⟩
      map_add' := by intro h h'; apply Subtype.ext; simp [mul_add]
      map_smul' := by intro c h; apply Subtype.ext; simp }
  let ν : Fin 6 → (Sy 𝕜 m →ₗ[𝕜] Sy 𝕜 (m + 2)) := fun j =>
    { toFun := fun h => ⟨facA 𝕜 j * h.val, by rw [add_comm]; exact mul_mem (facA_mem j) h.property⟩
      map_add' := by intro h h'; apply Subtype.ext; simp [mul_add]
      map_smul' := by intro c h; apply Subtype.ext; simp }
  let Γ : (Sy 𝕜 (m + 2) →ₗ[𝕜] Sy 𝕜 m) →ₗ[𝕜] (Sy 𝕜 m →ₗ[𝕜] Sy 𝕜 (m + 2)) :=
    { toFun := fun W => ∑ j, (ν j).comp (W.comp (μ j))
      map_add' := by
        intro W W'
        simp only [LinearMap.add_comp, LinearMap.comp_add, sum_add_distrib]
      map_smul' := by
        intro c W
        simp only [LinearMap.smul_comp, LinearMap.comp_smul, smul_sum, RingHom.id_apply] }
  have hΓ : ∀ (W : (Fun 𝕜) →ₗ[𝕜] (Fun 𝕜)) (W' : Sy 𝕜 (m + 2) →ₗ[𝕜] Sy 𝕜 m), (∀ g, W g.val = (W' g).val) →
      ∀ x u, ∀ h : Sy 𝕜 m, W (ell x * (ell u * h.val)) x u = (Γ W' h).val x u := by
    intro W W' hWW x u h
    have h1 : ell x * (ell u * h.val) = ∑ j, facA 𝕜 j x u • (facB 𝕜 j * h.val) := by
      rw [← mul_assoc, ell_mul_ell, sum_mul]
      apply sum_congr rfl; intro j _
      rw [smul_mul_assoc]
    rw [h1, map_sum]
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have h2 : (Γ W' h).val = ∑ j, facA 𝕜 j * (W' (μ j h)).val := by
      simp only [Γ, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply, Submodule.coe_sum]
      rfl
    rw [h2]
    simp only [Finset.sum_apply, Pi.mul_apply]
    apply sum_congr rfl; intro j _
    rw [← hWW]; rfl
  have hinj : Function.Injective Γ := by
    rw [injective_iff_map_eq_zero]
    intro W' hW'
    obtain ⟨W, hW⟩ := LinearMap.exists_extend ((Sy 𝕜 m).subtype.comp W')
    have hW1 : ∀ g : Sy 𝕜 (m + 2), W g.val = (W' g).val := fun g => LinearMap.congr_fun hW g
    have h1 := exchange_inj W (fun g hg => by rw [hW1 ⟨g, hg⟩]; exact (W' ⟨g, hg⟩).property) (by
      intro x u h hh
      rw [hΓ W W' hW1 x u ⟨h, hh⟩, hW']; rfl)
    ext1 g
    apply Subtype.ext
    rw [← hW1, h1 _ g.property]; rfl
  obtain ⟨W', hW'⟩ := surjective_of_injective Γ hinj (H.restrict hH)
  obtain ⟨W, hW⟩ := LinearMap.exists_extend ((Sy 𝕜 m).subtype.comp W')
  have hW1 : ∀ g : Sy 𝕜 (m + 2), W g.val = (W' g).val := fun g => LinearMap.congr_fun hW g
  refine ⟨W, fun g hg => by rw [hW1 ⟨g, hg⟩]; exact (W' ⟨g, hg⟩).property, ?_⟩
  intro x u h hh
  rw [hΓ W W' hW1 x u ⟨h, hh⟩, hW']
  rfl

/-- The dimension of `Sy 𝕜 k` is at least `(k + 2) choose 2`. -/
theorem choose_le_finrank (k : ℕ) : (k + 2).choose 2 ≤ finrank 𝕜 (Sy 𝕜 k) := by
  classical
  let ι := {p : Finset (Fin (k + 2)) // p.card = 2}
  have hpair : ∀ p : ι, ∃ a b : Fin (k + 2), a ≠ b ∧ p.val = {a, b} := fun p => card_eq_two.mp p.property
  choose a b hab hp using hpair
  let t : Fin (k + 2) → 𝕜 := fun i => Infinite.natEmbedding 𝕜 (i : ℕ)
  have ht : Function.Injective t := fun i j h => Fin.ext ((Infinite.natEmbedding 𝕜).injective h)
  let f : ι → Sy 𝕜 k := fun p => ⟨∏ i ∈ p.valᶜ, ell (t i), by
    have h1 := prod_ell_mem p.valᶜ t
    rwa [card_compl, Fintype.card_fin, p.property, Nat.add_sub_cancel] at h1⟩
  have hf : ∀ p : ι, (f p).val = ∏ i ∈ p.valᶜ, ell (t i) := fun _ => rfl
  have h0 : ∀ p q : ι, p ≠ q → (f p).val (t (a q)) (t (b q)) = 0 := by
    intro p q hpq
    have h1 : ∃ i ∈ q.val, i ∉ p.val := by
      by_contra h
      push Not at h
      apply hpq
      apply Subtype.ext
      exact (eq_of_subset_of_card_le h (by rw [p.property, q.property])).symm
    obtain ⟨i, hi, hi'⟩ := h1
    rw [hf, Finset.prod_apply, Finset.prod_apply]
    apply prod_eq_zero (mem_compl.mpr hi')
    rw [hp q] at hi
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl <;> simp [ell]
  have h1 : ∀ p : ι, (f p).val (t (a p)) (t (b p)) ≠ 0 := by
    intro p
    rw [hf, Finset.prod_apply, Finset.prod_apply]
    apply prod_ne_zero_iff.mpr
    intro i hi
    rw [mem_compl, hp p] at hi
    simp only [mem_insert, mem_singleton, not_or] at hi
    simp only [ell]
    exact mul_ne_zero (sub_ne_zero.mpr (ht.ne hi.1)) (sub_ne_zero.mpr (ht.ne hi.2))
  have hli : LinearIndependent 𝕜 f := by
    rw [Fintype.linearIndependent_iff]
    intro c hc q
    have h2 := congrArg (fun g : Sy 𝕜 k => g.val (t (a q)) (t (b q))) hc
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Submodule.coe_zero, Pi.zero_apply] at h2
    rw [sum_eq_single q] at h2
    · exact (mul_eq_zero.mp h2).resolve_right (h1 q)
    · intro p _ hpq; rw [h0 p q hpq, mul_zero]
    · intro h; exact absurd (mem_univ _) h
  have h2 := hli.fintype_card_le_finrank
  have h3 : Fintype.card ι = (k + 2).choose 2 := by
    rw [Fintype.card_finset_len, Fintype.card_fin]
  omega

end OddCrossing.Lines
