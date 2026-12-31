import OddCrossing.Tournament.DualData
import OddCrossing.Tournament.GlueData

/-! **The theorem on tournaments.** Constant data with the largest positive excess would be contained in their dual data. In characteristic two this
is impossible. So no constant data for a tournament have a positive excess, and for many copies of the vertices all subspaces have a small excess. -/

set_option linter.unusedSectionVars false

noncomputable section
open Finset Module
open scoped Classical BigOperators

namespace OddCrossing

section Tournament

variable {K V : Type} [Field K] [Fintype V]

/-- The extremal data and the common best subspaces for the two rows of every vertex are stable data. -/
theorem Extremal.exists_stableData [Infinite K] [Nonempty V] (h2 : (2 : K) = 0) {b r : ℕ} (hV : Fintype.card V = b + r) (hb : 1 ≤ b) (hr : 1 ≤ r)
    {T : V → V → Prop} (hT : IsTournament T) {E : Type} [AddCommGroup E] [Module K E] [FiniteDimensional K E] {e : E} {β : E →ₗ[K] K}
    {Γ : V → Submodule K E} (hE : Extremal K b r T e β Γ) : ∃ L, StableData b r T e β Γ L := by
  have h1 : ∀ q, ∃ L, IsMaxDeg b (twistIf e β (twinArc T (q, false)) Γ) L ∧ IsMaxDeg b (twistIf e β (twinArc T (q, true)) Γ) L ∧
      ∀ M₀ M₁, IsMaxDeg b (twistIf e β (twinArc T (q, false)) Γ) M₀ → IsMaxDeg b (twistIf e β (twinArc T (q, true)) Γ) M₁ → L ≤ M₀ ⊔ M₁ :=
    fun q => exists_common_max h2 hE.apply_eq_zero b Γ fun v hv => by
      rw [twinArc, twinArc, ite_eq_right (Ne.symm hv), ite_eq_right (Ne.symm hv)]
  choose L hL0 hL1 hL2 using h1
  have hmax : ∀ p : V × Bool, IsMaxDeg b (twistIf e β (twinArc T p) Γ) (L p.1) := by
    rintro ⟨q, _ | _⟩
    exacts [hL0 q, hL1 q]
  have hL : ∀ p : V × Bool, deg b (twistIf e β (twinArc T p) Γ) (L p.1) = gMax b e β Γ (twinArc T p) := fun p =>
    le_antisymm (le_maxDeg b _ (P := fun _ => True) trivial) (maxDeg_le b _ (P := fun _ => True) (L₀ := ⊥) trivial fun M _ => hmax p M)
  exact ⟨L, {
    two := h2
    tournament := hT
    card := hV
    beta := hE.apply_eq_zero
    ker_neg := hE.ker_neg
    mem_lt := hE.lt_top
    isMax := hmax
    le_sup := hL2
    sum_ker := fun X hX => by exact_mod_cast hE.sum_inf_le h2 hV hb hL hX
    sum_mem := fun X hX hXt => hE.lt_sum_quotient h2 hV hb hr hL hX hXt }⟩

/-- **No constant data for a tournament have a positive excess.** -/
theorem psiVal_nonpos [Infinite K] [Nonempty V] (h2 : (2 : K) = 0) {b r : ℕ} (hV : Fintype.card V = b + r) (hb : 1 ≤ b) (hr : 1 ≤ r)
    {T : V → V → Prop} (hT : IsTournament T) (E : Type) [AddCommGroup E] [Module K E] [FiniteDimensional K E] (e : E) (β : E →ₗ[K] K)
    (Γ : V → Submodule K E) (he : e ≠ 0) (hβ : β e = 0) : psiVal b r T e β Γ ≤ 0 := by
  by_contra hpos
  rw [not_le] at hpos
  obtain ⟨E, _, _, _, e, β, Γ, hE⟩ := exists_extremal h2 hV T ⟨E, inferInstance, inferInstance, inferInstance, e, β, Γ, he, hβ, hpos⟩
  obtain ⟨L, h⟩ := hE.exists_stableData h2 hV hb hr hT
  have hβ' : Module.Dual.eval K E e β = 0 := hE.apply_eq_zero
  have h3 : psiVal b r T (β : Module.Dual K E) (Module.Dual.eval K E e) (dualFam L) ≤ psiVal b r T e β Γ :=
    hE.le_psi (Module.Dual K E) β (Module.Dual.eval K E e) (dualFam L) hE.functional_ne_zero hβ'
  have h4 : psiVal b r T e β Γ ≤ psiVal b r T (β : Module.Dual K E) (Module.Dual.eval K E e) (dualFam L) := by
    rw [h.psiVal_dual]
    exact le_add_of_nonneg_right (sum_nonneg fun p _ => sub_nonneg.mpr (le_maxDeg b _ (P := fun _ => True) trivial))
  obtain ⟨X, hX, hdeg⟩ := hE.exists_glue h2 hV hb hE.functional_ne_zero hβ' h4
  let D : Submodule K (E × Module.Dual K E) :=
    LinearMap.ker (β.comp (LinearMap.fst K E (Module.Dual K E)) - (Module.Dual.eval K E e).comp (LinearMap.snd K E (Module.Dual K E)))
  have hD : ∀ z, z ∈ D ↔ β z.1 = z.2 e := fun z => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]; rfl
  refine hE.functional_ne_zero (h.beta_eq_zero h3 (X := X ⊓ D) (fun z hz => (hD z).mp hz.2) ⟨hX, (hD _).mpr ?_⟩ (hdeg.trans ?_))
  · exact hE.apply_eq_zero.trans hE.apply_eq_zero.symm
  · have h5 : ∀ p, X ⊓ glue β (Module.Dual.eval K E e) Γ (dualFam L) p = X ⊓ D ⊓ (Γ p).prod (dualFam L p) := fun p => by
      rw [glue, inf_right_comm, ← inf_assoc]
    have h6 : (finrank K (X ⊓ D : Submodule K (E × Module.Dual K E)) : ℤ) ≤ finrank K X := by exact_mod_cast Submodule.finrank_mono inf_le_left
    simp only [deg]
    rw [sum_congr rfl fun p _ => by rw [h5 p]]
    have h7 : (0 : ℤ) ≤ b := Nat.cast_nonneg b
    nlinarith

/-- **The dual form of the theorem.** For every tournament with `b + r` vertices, `θ > 0` and all large `n` there are `n` different points for every
vertex such that all subspaces of the dual space have an excess of at most `θ * n`. -/
theorem exists_dual_points [Infinite K] (h2 : (2 : K) = 0) {b r : ℕ} (hV : Fintype.card V = b + r) (hb : 1 ≤ b) (hr : 1 ≤ r) {T : V → V → Prop}
    (hT : IsTournament T) {θ : ℝ} (hθ : 0 < θ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ x : Fin n × V → K, Function.Injective x ∧ ∀ W ≤ codeDual x (n * b),
      ∑ p : V × Bool, (finrank K (W ⊓ LinearMap.ker (localMap x (n * b) (fun p (s : Fin n × V) => twinArc T p s.2) p) :
        Submodule K (Fin (n * b) ⊕ (Fin n × V) → K)) : ℝ) - 2 * r * finrank K W ≤ θ * n := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨ι, _, S, ε, hε, h1⟩ := exists_family h2 hV hb T (q := 1) (κ₁ := 0) le_rfl (Nat.zero_le 1) (m₀ := 0) le_rfl (fun E _ _ _ e β Γ he hβ => by
    have h3 : (psiVal b r T e β Γ : ℝ) ≤ 0 := by exact_mod_cast psiVal_nonpos h2 hV hb hr hT E e β Γ he hβ
    simpa using h3) hθ
  obtain ⟨n₀, hn₀⟩ := exists_nodes S hε
  refine ⟨n₀ + 1, fun n hn => ?_⟩
  obtain ⟨x, hx, hgood⟩ := hn₀ n (by omega) (fun _ => n * b) fun _ => Nat.mul_le_mul_left _ (by omega)
  exact ⟨x, hx, fun W hW => by simpa using h1 n (by omega) x hx hgood W hW⟩

end Tournament

end OddCrossing
