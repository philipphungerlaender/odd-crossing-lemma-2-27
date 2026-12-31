import OddCrossing.Tournament.ConstantData
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! **The dual data.** For constant data with the largest excess there are subspaces `L q` that have the largest degree for both rows of the
vertex `q`. The annihilators of these subspaces give data on the dual space with the same excess, because the relation is a tournament. If the
data are contained in the dual data, then this gives a bilinear form `B` with `B x y + B y x = β x * β y`. In characteristic two this is
possible only for `β = 0`. -/

set_option linter.unusedSectionVars false

noncomputable section
open Finset Module
open scoped Classical BigOperators

namespace OddCrossing

section Maximizers

variable {K V E : Type} [Field K] [Fintype V] [AddCommGroup E] [Module K E] [FiniteDimensional K E]

/-- A subspace with the largest degree. -/
def IsMaxDeg (b : ℕ) (Γ : V → Submodule K E) (L : Submodule K E) : Prop := ∀ L', deg b Γ L' ≤ deg b Γ L

theorem IsMaxDeg.inf {b : ℕ} {Γ : V → Submodule K E} {L L' : Submodule K E} (h : IsMaxDeg b Γ L) (h' : IsMaxDeg b Γ L') :
    IsMaxDeg b Γ (L ⊓ L') := fun M => by
  have h1 := deg_add_le b Γ L L'
  have h2 := h (L ⊔ L')
  have h3 := h' M
  linarith

/-- There is a smallest subspace with the largest degree. -/
theorem exists_least_max (b : ℕ) (Γ : V → Submodule K E) : ∃ L, IsMaxDeg b Γ L ∧ ∀ L', IsMaxDeg b Γ L' → L ≤ L' := by
  have h1 : ∃ k, ∃ L, IsMaxDeg b Γ L ∧ finrank K L = k := by
    obtain ⟨L, -, hL⟩ := exists_maxDeg b Γ (P := fun _ => True) (L₀ := ⊥) trivial
    exact ⟨_, L, fun L' => by rw [hL]; exact le_maxDeg b Γ (P := fun _ => True) trivial, rfl⟩
  obtain ⟨L, hL, hk⟩ := Nat.find_spec h1
  refine ⟨L, hL, fun L' hL' => ?_⟩
  have h2 := hL.inf hL'
  have h3 := Nat.find_min' h1 ⟨_, h2, rfl⟩
  rw [← hk] at h3
  exact inf_eq_left.mp (Submodule.eq_of_le_of_finrank_le (inf_le_left : L ⊓ L' ≤ L) h3)

theorem finrank_eq_inf_ker (β : E →ₗ[K] K) (M : Submodule K E) :
    (finrank K M : ℤ) = finrank K (M ⊓ LinearMap.ker β : Submodule K E) + if M ≤ LinearMap.ker β then 0 else 1 := by
  split_ifs with h
  · rw [inf_eq_left.mpr h, add_zero]
  · have h1 := finrank_le_inf_ker_add_one β M
    have h2 : finrank K (M ⊓ LinearMap.ker β : Submodule K E) < finrank K M :=
      Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left fun h' => h (inf_eq_left.mp h'))
    omega

/-- Two families that differ only at one vertex. -/
theorem deg_sub_deg (b : ℕ) {G₀ G₁ : V → Submodule K E} {q : V} (h : ∀ p, p ≠ q → G₀ p = G₁ p) (L : Submodule K E) :
    deg b G₁ L - deg b G₀ L = (finrank K (L ⊓ G₁ q : Submodule K E) : ℤ) - finrank K (L ⊓ G₀ q : Submodule K E) := by
  have h1 : ∑ p ∈ univ.erase q, (finrank K (L ⊓ G₁ p : Submodule K E) : ℤ) =
      ∑ p ∈ univ.erase q, (finrank K (L ⊓ G₀ p : Submodule K E) : ℤ) :=
    sum_congr rfl fun p hp => by rw [h p (ne_of_mem_erase hp)]
  have h2 := add_sum_erase univ (fun p => (finrank K (L ⊓ G₁ p : Submodule K E) : ℤ)) (mem_univ q)
  have h3 := add_sum_erase univ (fun p => (finrank K (L ⊓ G₀ p : Submodule K E) : ℤ)) (mem_univ q)
  simp only [deg]
  rw [← h2, ← h3, h1]
  ring

variable {e : E} {β : E →ₗ[K] K}

/-- **A common subspace for two rows.** If two sets of vertices differ only at one vertex, then there is a subspace with the largest degree for
both rows. It is contained in the sum of any two subspaces with the largest degree for the two rows. -/
theorem exists_common_max (h2 : (2 : K) = 0) (hβ : β e = 0) (b : ℕ) (Γ : V → Submodule K E) {S₀ S₁ : V → Prop} {q : V}
    (hS : ∀ v, v ≠ q → (S₀ v ↔ S₁ v)) :
    ∃ L, IsMaxDeg b (twistIf e β S₀ Γ) L ∧ IsMaxDeg b (twistIf e β S₁ Γ) L ∧
      ∀ M₀ M₁, IsMaxDeg b (twistIf e β S₀ Γ) M₀ → IsMaxDeg b (twistIf e β S₁ Γ) M₁ → L ≤ M₀ ⊔ M₁ := by
  obtain ⟨L₀, hL₀, hl₀⟩ := exists_least_max b (twistIf e β S₀ Γ)
  obtain ⟨L₁, hL₁, hl₁⟩ := exists_least_max b (twistIf e β S₁ Γ)
  have hG : ∀ p, p ≠ q → twistIf e β S₀ Γ p = twistIf e β S₁ Γ p := fun p hp => by
    rw [twistIf, twistIf, propext (hS p hp)]
  have hΔ : ∀ L, deg b (twistIf e β S₁ Γ) L - deg b (twistIf e β S₀ Γ) L =
      (if L ⊓ twistIf e β S₁ Γ q ≤ LinearMap.ker β then (0 : ℤ) else 1) - if L ⊓ twistIf e β S₀ Γ q ≤ LinearMap.ker β then 0 else 1 := by
    intro L
    have h3 : L ⊓ twistIf e β S₁ Γ q ⊓ LinearMap.ker β = L ⊓ twistIf e β S₀ Γ q ⊓ LinearMap.ker β := by
      rw [inf_right_comm, inf_right_comm L (twistIf e β S₀ Γ q), inf_twistIf_of_le_ker h2 hβ inf_le_right, inf_twistIf_of_le_ker h2 hβ inf_le_right]
    rw [deg_sub_deg b hG L, finrank_eq_inf_ker β (L ⊓ twistIf e β S₁ Γ q), finrank_eq_inf_ker β (L ⊓ twistIf e β S₀ Γ q), h3]
    ring
  by_cases h3 : deg b (twistIf e β S₁ Γ) L₁ ≤ deg b (twistIf e β S₁ Γ) L₀
  · exact ⟨L₀, hL₀, fun L' => (hL₁ L').trans h3, fun M₀ M₁ hM₀ _ => (hl₀ _ hM₀).trans le_sup_left⟩
  by_cases h4 : deg b (twistIf e β S₀ Γ) L₀ ≤ deg b (twistIf e β S₀ Γ) L₁
  · exact ⟨L₁, fun L' => (hL₀ L').trans h4, hL₁, fun M₀ M₁ _ hM₁ => (hl₁ _ hM₁).trans le_sup_right⟩
  push Not at h3 h4
  have h5 := hΔ L₀
  have h6 := hΔ L₁
  by_cases ha : L₀ ⊓ twistIf e β S₀ Γ q ≤ LinearMap.ker β
  · rw [ite_eq_left ha] at h5; split_ifs at h5 h6 <;> omega
  by_cases hb : L₁ ⊓ twistIf e β S₁ Γ q ≤ LinearMap.ker β
  · rw [ite_eq_left hb] at h6; split_ifs at h5 h6 <;> omega
  rw [ite_eq_right ha] at h5
  rw [ite_eq_right hb] at h6
  by_cases hc : L₀ ⊓ twistIf e β S₁ Γ q ≤ LinearMap.ker β
  swap
  · rw [ite_eq_right hc] at h5; split_ifs at h6 <;> omega
  by_cases hd : L₁ ⊓ twistIf e β S₀ Γ q ≤ LinearMap.ker β
  swap
  · rw [ite_eq_right hd] at h6; split_ifs at h5; omega
  rw [ite_eq_left hc] at h5
  rw [ite_eq_left hd] at h6
  have h9 : ¬L₀ ≤ L₁ := fun h => ha ((inf_le_inf_right _ h).trans hd)
  have h10 : ¬L₁ ≤ L₀ := fun h => hb ((inf_le_inf_right _ h).trans hc)
  have h11 : deg b (twistIf e β S₀ Γ) (L₀ ⊓ L₁) < deg b (twistIf e β S₀ Γ) L₀ := by
    by_contra h
    push Not at h
    exact h9 ((hl₀ _ fun L' => (hL₀ L').trans h).trans inf_le_right)
  have h12 : deg b (twistIf e β S₁ Γ) (L₀ ⊓ L₁) < deg b (twistIf e β S₁ Γ) L₁ := by
    by_contra h
    push Not at h
    exact h10 ((hl₁ _ fun L' => (hL₁ L').trans h).trans inf_le_left)
  have h13 := deg_add_le b (twistIf e β S₀ Γ) L₀ L₁
  have h14 := deg_add_le b (twistIf e β S₁ Γ) L₀ L₁
  exact ⟨L₀ ⊔ L₁, fun L' => (hL₀ L').trans (by omega), fun L' => (hL₁ L').trans (by omega), fun M₀ M₁ hM₀ hM₁ => sup_le_sup (hl₀ _ hM₀) (hl₁ _ hM₁)⟩

end Maximizers

section Image

variable {K V E E' : Type} [Field K] [Fintype V] [AddCommGroup E] [Module K E] [FiniteDimensional K E] [AddCommGroup E'] [Module K E']
  [FiniteDimensional K E']

/-- The degree of a subspace, its intersection with the kernel of a linear map and its image. -/
theorem deg_eq_inf_ker_add (b : ℕ) (G : V → Submodule K E) (f : E →ₗ[K] E') (M : Submodule K E) :
    deg b G M = deg b G (M ⊓ LinearMap.ker f) + (∑ p, (finrank K ((M ⊓ G p).map f) : ℤ) - b * finrank K (M.map f)) := by
  have h1 : ∀ p, (finrank K (M ⊓ G p : Submodule K E) : ℤ) =
      finrank K (M ⊓ LinearMap.ker f ⊓ G p : Submodule K E) + finrank K ((M ⊓ G p).map f) := fun p => by
    have h2 := finrank_inf_ker_add (M ⊓ G p) f
    rw [inf_right_comm] at h2
    exact_mod_cast h2.symm
  have h3 : (finrank K M : ℤ) = finrank K (M ⊓ LinearMap.ker f : Submodule K E) + finrank K (M.map f) := by
    exact_mod_cast (finrank_inf_ker_add M f).symm
  simp only [deg]
  rw [sum_congr rfl fun p _ => h1 p, sum_add_distrib, h3]
  ring

theorem deg_le_inf_ker_add (b : ℕ) {G : V → Submodule K E} {H : V → Submodule K E'} (f : E →ₗ[K] E') (hf : ∀ p, (G p).map f ≤ H p)
    (M : Submodule K E) : deg b G M ≤ deg b G (M ⊓ LinearMap.ker f) + deg b H (M.map f) := by
  rw [deg_eq_inf_ker_add b G f M]
  have h1 : ∑ p, (finrank K ((M ⊓ G p).map f) : ℤ) ≤ ∑ p, (finrank K (M.map f ⊓ H p : Submodule K E') : ℤ) := sum_le_sum fun p _ => by
    exact_mod_cast Submodule.finrank_mono (le_inf (Submodule.map_mono inf_le_left) ((Submodule.map_mono inf_le_right).trans (hf p)))
  rw [deg.eq_1 b H]
  linarith

/-- A smallest subspace with the largest degree goes into every subspace with the largest degree. -/
theorem map_le_of_isMaxDeg (b : ℕ) {G : V → Submodule K E} {H : V → Submodule K E'} (f : E →ₗ[K] E') (hf : ∀ p, (G p).map f ≤ H p)
    {M : Submodule K E} (hM : IsMaxDeg b G M) (hM' : ∀ L, IsMaxDeg b G L → M ≤ L) {Y : Submodule K E'} (hY : IsMaxDeg b H Y) :
    M.map f ≤ Y := by
  have h1 := deg_eq_inf_ker_add b G (Y.mkQ.comp f) M
  have h2 := deg_eq_inf_ker_add b H Y.mkQ (M.map f)
  have h3 : ∑ p, (finrank K ((M ⊓ G p).map (Y.mkQ.comp f)) : ℤ) ≤ ∑ p, (finrank K ((M.map f ⊓ H p).map Y.mkQ) : ℤ) := sum_le_sum fun p _ => by
    rw [Submodule.map_comp]
    exact_mod_cast Submodule.finrank_mono (Submodule.map_mono (le_inf (Submodule.map_mono inf_le_left)
      ((Submodule.map_mono inf_le_right).trans (hf p))))
  rw [Submodule.map_comp] at h1
  rw [Submodule.ker_mkQ] at h2
  have h5 := deg_add_le b H (M.map f) Y
  have h6 := hY (M.map f ⊔ Y)
  have h7 : deg b G M ≤ deg b G (M ⊓ LinearMap.ker (Y.mkQ.comp f)) := by linarith
  have h8 := hM' _ fun L => (hM L).trans h7
  rw [Submodule.map_le_iff_le_comap]
  intro x hx
  have h9 := (h8 hx).2
  rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h9
  exact h9

end Image

section Dual

variable {K V E : Type} [Field K] [Fintype V] [AddCommGroup E] [Module K E] [FiniteDimensional K E] {e : E} {β : E →ₗ[K] K}

/-- The annihilators of the twisted subspaces are the twisted annihilators. -/
theorem twistIf_dualAnnihilator (h2 : (2 : K) = 0) (hβ : β e = 0) (S : V → Prop) (L : V → Submodule K E) (q : V) :
    twistIf β (Module.Dual.eval K E e) S (fun q => (L q).dualAnnihilator) q = (twistIf e β S L q).dualAnnihilator := by
  have hβ' : Module.Dual.eval K E e β = 0 := hβ
  have h3 : ∀ (ξ : Module.Dual K E) (y : E), twistIfMap β (Module.Dual.eval K E e) (S q) ξ y = ξ (twistIfMap e β (S q) y) := fun ξ y => by
    rw [twistIfMap_apply, twistIfMap_apply, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul, Module.Dual.eval_apply]
    split_ifs
    · rw [smul_eq_mul, smul_eq_mul, mul_comm]
    · rw [zero_smul, zero_smul]
  ext ξ
  rw [mem_twistIf h2 hβ', Submodule.mem_dualAnnihilator, Submodule.mem_dualAnnihilator]
  constructor
  · intro h y hy
    have h4 := h _ ((mem_twistIf h2 hβ).mp hy)
    rwa [h3, twistIfMap_twistIfMap h2 hβ] at h4
  · intro h y hy
    rw [h3]
    exact h _ ((mem_twistIf h2 hβ).mpr (by rwa [twistIfMap_twistIfMap h2 hβ]))

theorem finrank_dualAnnihilator (W : Submodule K E) :
    (finrank K W.dualAnnihilator : ℤ) = finrank K E - finrank K W := by
  have h1 := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  omega

theorem finrank_dual_inf (U W : Submodule K E) :
    (finrank K (U.dualAnnihilator ⊓ W.dualAnnihilator : Submodule K (Module.Dual K E)) : ℤ) =
      finrank K E - finrank K U - finrank K W + finrank K (U ⊓ W : Submodule K E) := by
  rw [← Submodule.dualAnnihilator_sup_eq, finrank_dualAnnihilator]
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq U W
  omega

/-- The degree of an annihilator with respect to annihilators. -/
theorem deg_dualAnnihilator {b r : ℕ} (hV : Fintype.card V = b + r) (G : V → Submodule K E) (X : Submodule K E) :
    deg b (fun q => (G q).dualAnnihilator) X.dualAnnihilator =
      r * ((finrank K E : ℤ) - finrank K X) - ∑ q, ((finrank K (G q) : ℤ) - finrank K (X ⊓ G q : Submodule K E)) := by
  simp only [deg]
  rw [sum_congr rfl fun q _ => finrank_dual_inf X (G q), finrank_dualAnnihilator]
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, hV, nsmul_eq_mul]
  push_cast
  ring

theorem finrank_twistIf (h2 : (2 : K) = 0) (hβ : β e = 0) (S : V → Prop) (G : V → Submodule K E) (p : V) :
    finrank K (twistIf e β S G p) = finrank K (G p) := by
  by_cases h : S p
  · have h1 : twistIf e β S G p = (G p).map (twist e β) := ite_eq_left h
    rw [h1]
    exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective (twist e β) (twist_injective h2 hβ) (G p))).symm
  · have h1 : twistIf e β S G p = G p := ite_eq_right h
    rw [h1]

/-- The intersection of a subspace with a twisted subspace. -/
def rowDim (e : E) (β : E →ₗ[K] K) (Γ L : V → Submodule K E) (q p : V) (c : Prop) : ℤ :=
  finrank K (L q ⊓ (if c then (Γ p).map (twist e β) else Γ p) : Submodule K E)

theorem finrank_twist_inf (h2 : (2 : K) = 0) (hβ : β e = 0) (S : V → Prop) (Γ L : V → Submodule K E) (p q : V) :
    (finrank K ((Γ p).map (twist e β) ⊓ twistIf e β S L q : Submodule K E) : ℤ) = rowDim e β Γ L q p (¬S q) := by
  unfold rowDim twistIf
  by_cases h : S q
  · rw [ite_eq_left h, ite_eq_right (not_not.mpr h), ← Submodule.map_inf _ (twist_injective h2 hβ), inf_comm]
    exact_mod_cast (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (twist_injective h2 hβ) _)).symm
  · rw [ite_eq_right h, ite_eq_left h, inf_comm]

end Dual

section Stable

variable {K V E : Type} [Field K] [Fintype V] [AddCommGroup E] [Module K E] [FiniteDimensional K E]

/-- Reduced data with a subspace for every vertex that has the largest degree for both rows of the vertex and is stable. -/
structure StableData (b r : ℕ) (T : V → V → Prop) (e : E) (β : E →ₗ[K] K) (Γ L : V → Submodule K E) : Prop where
  two : (2 : K) = 0
  tournament : IsTournament T
  card : Fintype.card V = b + r
  beta : β e = 0
  ker_neg : ∀ X ≤ LinearMap.ker β, X ≠ ⊥ → deg b Γ X < 0
  mem_lt : ∀ X : Submodule K E, e ∈ X → X ≠ ⊤ → deg b Γ X < deg b Γ ⊤
  isMax : ∀ p : V × Bool, IsMaxDeg b (twistIf e β (twinArc T p) Γ) (L p.1)
  le_sup : ∀ q M₀ M₁, IsMaxDeg b (twistIf e β (twinArc T (q, false)) Γ) M₀ → IsMaxDeg b (twistIf e β (twinArc T (q, true)) Γ) M₁ → L q ≤ M₀ ⊔ M₁
  sum_ker : ∀ X ≤ LinearMap.ker β, ∑ q, (finrank K (L q ⊓ X : Submodule K E) : ℤ) ≤ r * finrank K X
  sum_mem : ∀ X : Submodule K E, e ∈ X → X ≠ ⊤ → (r : ℤ) * ((finrank K E : ℤ) - finrank K X) <
    ∑ q, ((finrank K (L q) : ℤ) - finrank K (L q ⊓ X : Submodule K E))

/-- The annihilators, a family of subspaces of the dual space. -/
def dualFam (L : V → Submodule K E) (q : V) : Submodule K (Module.Dual K E) := (L q).dualAnnihilator

/-- The subspace of the dual space for the rows of the vertex `p`. -/
def dualSub (e : E) (β : E →ₗ[K] K) (Γ : V → Submodule K E) (p : V) : Submodule K (Module.Dual K E) :=
  ((Γ p).map (twist e β)).dualAnnihilator

variable {b r : ℕ} {T : V → V → Prop} {e : E} {β : E →ₗ[K] K} {Γ L : V → Submodule K E}

theorem exists_eq_dualAnnihilator (Y : Submodule K (Module.Dual K E)) : ∃ X : Submodule K E, X.dualAnnihilator = Y :=
  ⟨Y.dualCoannihilator, Subspace.dualCoannihilator_dualAnnihilator_eq⟩

theorem sum_rowDim (hT : IsTournament T) (e : E) (β : E →ₗ[K] K) (Γ L : V → Submodule K E) :
    ∑ p : V × Bool, ∑ q, rowDim e β Γ L q p.1 (¬twinArc T p q) = ∑ q : V × Bool, ∑ p, rowDim e β Γ L q.1 p (twinArc T q p) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, ← sum_add_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => sum_congr rfl fun p _ => ?_
  by_cases h : p = q
  · subst h
    simp [twinArc, add_comm]
  · have h1 : ∀ ε, (¬twinArc T (p, ε) q) = T q p := fun ε => by
      rw [twinArc, ite_eq_right h, propext (hT q p (Ne.symm h))]
    have h2 : ∀ ε, twinArc T (q, ε) p = T q p := fun ε => ite_eq_right (Ne.symm h)
    rw [h1, h1, h2, h2]

namespace StableData

/-- For the dual data the degrees are negative on the subspaces of the kernel. -/
theorem dual_neg (h : StableData b r T e β Γ L) {Y : Submodule K (Module.Dual K E)} (hY : ∀ ξ ∈ Y, ξ e = 0) (hY0 : Y ≠ ⊥) :
    deg b (dualFam L) Y < 0 := by
  obtain ⟨X, rfl⟩ := exists_eq_dualAnnihilator Y
  have h1 : e ∈ X := by
    rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := X)]
    exact (Submodule.mem_dualCoannihilator _).mpr hY
  have h2 : X ≠ ⊤ := by
    rintro rfl
    exact hY0 Submodule.dualAnnihilator_top
  have h3 := h.sum_mem X h1 h2
  have h4 := deg_dualAnnihilator h.card L X
  rw [sum_congr rfl fun q _ => by rw [inf_comm X (L q)]] at h4
  change deg b (fun q => (L q).dualAnnihilator) X.dualAnnihilator < 0
  rw [h4]
  linarith

theorem deg_dual_top (h : StableData b r T e β Γ L) : deg b (dualFam L) ⊤ = r * finrank K E - ∑ q, (finrank K (L q) : ℤ) := by
  have h4 := deg_dualAnnihilator h.card L ⊥
  rw [Submodule.dualAnnihilator_bot] at h4
  have h5 : ∀ q, (finrank K (⊥ ⊓ L q : Submodule K E) : ℤ) = 0 := fun q => by rw [bot_inf_eq, finrank_bot, Nat.cast_zero]
  change deg b (fun q => (L q).dualAnnihilator) ⊤ = _
  rw [h4, sum_sub_distrib, sum_eq_zero fun q _ => h5 q, finrank_bot]
  ring

theorem dual_le_top (h : StableData b r T e β Γ L) {Y : Submodule K (Module.Dual K E)} (hY : β ∈ Y) :
    deg b (dualFam L) Y ≤ deg b (dualFam L) ⊤ := by
  obtain ⟨X, rfl⟩ := exists_eq_dualAnnihilator Y
  have h1 : X ≤ LinearMap.ker β := fun x hx => (Submodule.mem_dualAnnihilator β).mp hY x hx
  have h3 := h.sum_ker X h1
  have h4 := deg_dualAnnihilator h.card L X
  rw [sum_congr rfl fun q _ => by rw [inf_comm X (L q)], sum_sub_distrib] at h4
  rw [h.deg_dual_top]
  change deg b (fun q => (L q).dualAnnihilator) X.dualAnnihilator ≤ _
  rw [h4]
  linarith

theorem deg_dualSub (h : StableData b r T e β Γ L) (S : V → Prop) (p : V) :
    deg b (twistIf β (Module.Dual.eval K E e) S (dualFam L)) (dualSub e β Γ p) =
      r * ((finrank K E : ℤ) - finrank K (Γ p)) - ∑ q, (finrank K (L q) : ℤ) + ∑ q, rowDim e β Γ L q p (¬S q) := by
  have h1 : twistIf β (Module.Dual.eval K E e) S (dualFam L) = fun q => (twistIf e β S L q).dualAnnihilator :=
    funext fun q => twistIf_dualAnnihilator h.two h.beta S L q
  rw [h1, dualSub, deg_dualAnnihilator h.card]
  rw [sum_congr rfl fun q _ => by rw [finrank_twistIf h.two h.beta, finrank_twist_inf h.two h.beta], sum_sub_distrib,
    LinearEquiv.finrank_eq (Submodule.equivMapOfInjective (twist e β) (twist_injective h.two h.beta) (Γ p)).symm]
  ring

/-- **The two sums are equal**, because the relation is a tournament. -/
theorem sum_deg_dualSub (h : StableData b r T e β Γ L) :
    ∑ p : V × Bool, deg b (twistIf β (Module.Dual.eval K E e) (twinArc T p) (dualFam L)) (dualSub e β Γ p.1) - 2 * r * deg b (dualFam L) ⊤ =
      ∑ p : V × Bool, deg b (twistIf e β (twinArc T p) Γ) (L p.1) - 2 * r * deg b Γ ⊤ := by
  have h1 := sum_rowDim h.tournament e β Γ L
  have h2 : ∀ q : V × Bool, deg b (twistIf e β (twinArc T q) Γ) (L q.1) = ∑ p, rowDim e β Γ L q.1 p (twinArc T q p) - b * finrank K (L q.1) :=
    fun q => rfl
  have h3 : deg b Γ ⊤ = ∑ p, (finrank K (Γ p) : ℤ) - b * finrank K E := by
    rw [deg, finrank_top, sum_congr rfl fun p _ => by rw [top_inf_eq]]
  rw [h.deg_dual_top, h3, sum_congr rfl fun p _ => h.deg_dualSub (twinArc T p) p.1, sum_congr rfl fun q _ => h2 q, sum_add_distrib, h1,
    sum_sub_distrib]
  have h4 : ∀ f : V → ℤ, ∑ p : V × Bool, f p.1 = 2 * ∑ p, f p := fun f => by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, ← two_mul, mul_sum]
  rw [sum_sub_distrib, h4 fun p => (r : ℤ) * ((finrank K E : ℤ) - finrank K (Γ p)), h4 fun q => (b : ℤ) * finrank K (L q),
    ← mul_sum, ← mul_sum, sum_sub_distrib, sum_const, sum_const, card_univ, card_univ, Fintype.card_prod, Fintype.card_bool, h.card,
    nsmul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

theorem zMax_eq (h : StableData b r T e β Γ L) : zMax b β Γ = 0 := by
  refine le_antisymm (maxDeg_le b Γ (P := fun X => X ≤ LinearMap.ker β) (L₀ := ⊥) bot_le fun X hX => ?_) ?_
  · by_cases h0 : X = ⊥
    · rw [h0, deg_bot]
    · exact (h.ker_neg X hX h0).le
  · rw [← deg_bot b Γ]
    exact le_maxDeg b Γ (P := fun X => X ≤ LinearMap.ker β) bot_le

theorem tMax_eq (h : StableData b r T e β Γ L) : tMax b e Γ = deg b Γ ⊤ := by
  refine le_antisymm (maxDeg_le b Γ (P := fun X => e ∈ X) (L₀ := ⊤) Submodule.mem_top fun X hX => ?_)
    (le_maxDeg b Γ (P := fun X => e ∈ X) Submodule.mem_top)
  by_cases h0 : X = ⊤
  · rw [h0]
  · exact (h.mem_lt X hX h0).le

theorem gMax_eq (h : StableData b r T e β Γ L) (p : V × Bool) :
    gMax b e β Γ (twinArc T p) = deg b (twistIf e β (twinArc T p) Γ) (L p.1) :=
  le_antisymm (maxDeg_le b _ (P := fun _ => True) (L₀ := ⊥) trivial fun X _ => h.isMax p X) (le_maxDeg b _ (P := fun _ => True) trivial)

theorem dual_zMax (h : StableData b r T e β Γ L) : zMax b (Module.Dual.eval K E e) (dualFam L) = 0 := by
  refine le_antisymm (maxDeg_le b _ (P := fun X => X ≤ LinearMap.ker (Module.Dual.eval K E e)) (L₀ := ⊥) bot_le fun X hX => ?_) ?_
  · by_cases h0 : X = ⊥
    · rw [h0, deg_bot]
    · exact (h.dual_neg (fun ξ hξ => hX hξ) h0).le
  · rw [← deg_bot b (dualFam L)]
    exact le_maxDeg b _ (P := fun X => X ≤ LinearMap.ker (Module.Dual.eval K E e)) bot_le

theorem dual_tMax (h : StableData b r T e β Γ L) : tMax b (β : Module.Dual K E) (dualFam L) = deg b (dualFam L) ⊤ :=
  le_antisymm (maxDeg_le b _ (P := fun X => (β : Module.Dual K E) ∈ X) (L₀ := ⊤) Submodule.mem_top fun _ hX => h.dual_le_top hX)
    (le_maxDeg b _ (P := fun X => (β : Module.Dual K E) ∈ X) Submodule.mem_top)

/-- **The excess of the dual data.** -/
theorem psiVal_dual (h : StableData b r T e β Γ L) :
    psiVal b r T (β : Module.Dual K E) (Module.Dual.eval K E e) (dualFam L) = psiVal b r T e β Γ +
      ∑ p : V × Bool, (gMax b (β : Module.Dual K E) (Module.Dual.eval K E e) (dualFam L) (twinArc T p) -
        deg b (twistIf β (Module.Dual.eval K E e) (twinArc T p) (dualFam L)) (dualSub e β Γ p.1)) := by
  have h1 := h.sum_deg_dualSub
  rw [psiVal, psiVal, fVal, fVal, h.zMax_eq, h.tMax_eq, h.dual_zMax, h.dual_tMax]
  simp only [sub_zero, sum_sub_distrib]
  rw [sum_congr rfl fun p _ => h.gMax_eq p]
  linarith

/-- If the dual data have no larger excess, then the subspaces of the vertices have the largest degree for both rows. -/
theorem dualSub_isMax (h : StableData b r T e β Γ L)
    (hmax : psiVal b r T (β : Module.Dual K E) (Module.Dual.eval K E e) (dualFam L) ≤ psiVal b r T e β Γ) (p : V × Bool) :
    IsMaxDeg b (twistIf β (Module.Dual.eval K E e) (twinArc T p) (dualFam L)) (dualSub e β Γ p.1) := by
  have h1 : ∀ p : V × Bool, 0 ≤ gMax b (β : Module.Dual K E) (Module.Dual.eval K E e) (dualFam L) (twinArc T p) -
      deg b (twistIf β (Module.Dual.eval K E e) (twinArc T p) (dualFam L)) (dualSub e β Γ p.1) :=
    fun p => sub_nonneg.mpr (le_maxDeg b _ (P := fun _ => True) trivial)
  have h2 := h.psiVal_dual
  have h3 := le_antisymm (by linarith) (sum_nonneg fun p (_ : p ∈ univ) => h1 p)
  have h4 := (sum_eq_zero_iff_of_nonneg fun p _ => h1 p).mp h3 p (mem_univ p)
  intro Y
  have h5 : deg b (twistIf β (Module.Dual.eval K E e) (twinArc T p) (dualFam L)) Y ≤
      gMax b (β : Module.Dual K E) (Module.Dual.eval K E e) (dualFam L) (twinArc T p) := le_maxDeg b _ (P := fun _ => True) trivial
  linarith

/-- **The contradiction.** If the data are contained in the dual data, then the functional is zero. -/
theorem beta_eq_zero (h : StableData b r T e β Γ L)
    (hmax : psiVal b r T (β : Module.Dual K E) (Module.Dual.eval K E e) (dualFam L) ≤ psiVal b r T e β Γ)
    {X : Submodule K (E × Module.Dual K E)} (hX : ∀ z ∈ X, β z.1 = z.2 e) (hX1 : ((e, β) : E × Module.Dual K E) ∈ X)
    (hX2 : deg b Γ ⊤ ≤ deg b (fun p => (Γ p).prod (dualFam L p)) X) : β = 0 := by
  have hβ' : Module.Dual.eval K E e β = 0 := h.beta
  have h2 := h.two
  -- the two projections
  have a1 := deg_le_inf_ker_add b (G := fun p => (Γ p).prod (dualFam L p)) (H := Γ) (LinearMap.fst K E (Module.Dual K E))
    (fun p => by rintro _ ⟨z, hz, rfl⟩; exact hz.1) X
  have a2 := deg_le_inf_ker_add b (G := fun p => (Γ p).prod (dualFam L p)) (H := dualFam L) (LinearMap.snd K E (Module.Dual K E))
    (fun p => by rintro _ ⟨z, hz, rfl⟩; exact hz.2) (X ⊓ LinearMap.ker (LinearMap.fst K E (Module.Dual K E)))
  have a3 : X ⊓ LinearMap.ker (LinearMap.fst K E (Module.Dual K E)) ⊓ LinearMap.ker (LinearMap.snd K E (Module.Dual K E)) = ⊥ := by
    rw [eq_bot_iff]
    rintro z ⟨⟨_, hx⟩, hξ⟩
    exact (Submodule.mem_bot K).mpr (Prod.ext hx hξ)
  rw [a3, deg_bot, zero_add] at a2
  have hY : ∀ ξ ∈ (X ⊓ LinearMap.ker (LinearMap.fst K E (Module.Dual K E))).map (LinearMap.snd K E (Module.Dual K E)), ξ e = 0 := by
    rintro _ ⟨z, ⟨hz, hz0⟩, rfl⟩
    have a4 := hX z hz
    rw [show z.1 = 0 from hz0, map_zero] at a4
    exact a4.symm
  have he : e ∈ X.map (LinearMap.fst K E (Module.Dual K E)) := ⟨_, hX1, rfl⟩
  have hle : deg b Γ (X.map (LinearMap.fst K E (Module.Dual K E))) ≤ deg b Γ ⊤ := by
    by_cases h0 : X.map (LinearMap.fst K E (Module.Dual K E)) = ⊤
    · rw [h0]
    · exact (h.mem_lt _ he h0).le
  have hY0 : (X ⊓ LinearMap.ker (LinearMap.fst K E (Module.Dual K E))).map (LinearMap.snd K E (Module.Dual K E)) = ⊥ := by
    by_contra hne
    have a4 := h.dual_neg hY hne
    linarith
  rw [hY0, deg_bot] at a2
  have hX0 : X.map (LinearMap.fst K E (Module.Dual K E)) = ⊤ := by
    by_contra hne
    have a4 := h.mem_lt _ he hne
    linarith
  -- the subspace is the graph of a linear map
  have hinj : ∀ z ∈ X, z.1 = 0 → z = 0 := fun z hz h0 => by
    have a4 : z.2 ∈ (X ⊓ LinearMap.ker (LinearMap.fst K E (Module.Dual K E))).map (LinearMap.snd K E (Module.Dual K E)) := ⟨z, ⟨hz, h0⟩, rfl⟩
    rw [hY0] at a4
    exact Prod.ext h0 ((Submodule.mem_bot K).mp a4)
  have hker : X ⊓ LinearMap.ker (LinearMap.fst K E (Module.Dual K E)) = ⊥ := by
    rw [eq_bot_iff]
    rintro z ⟨hz, h0⟩
    exact (Submodule.mem_bot K).mpr (hinj z hz h0)
  have a5 := deg_eq_inf_ker_add b (fun p => (Γ p).prod (dualFam L p)) (LinearMap.fst K E (Module.Dual K E)) X
  rw [hker, deg_bot, zero_add, hX0] at a5
  have a6 : ∀ p, (X ⊓ (Γ p).prod (dualFam L p)).map (LinearMap.fst K E (Module.Dual K E)) ≤ Γ p := fun p => by
    rintro _ ⟨z, hz, rfl⟩
    exact hz.2.1
  have a7 : ∀ p, (finrank K ((X ⊓ (Γ p).prod (dualFam L p)).map (LinearMap.fst K E (Module.Dual K E))) : ℤ) ≤ finrank K (Γ p) :=
    fun p => by exact_mod_cast Submodule.finrank_mono (a6 p)
  have a8 : ∑ p, (finrank K ((X ⊓ (Γ p).prod (dualFam L p)).map (LinearMap.fst K E (Module.Dual K E))) : ℤ) = ∑ p, (finrank K (Γ p) : ℤ) := by
    refine le_antisymm (sum_le_sum fun p _ => a7 p) ?_
    have a9 : deg b Γ ⊤ = ∑ p, (finrank K (Γ p) : ℤ) - b * finrank K (⊤ : Submodule K E) := by
      rw [deg, sum_congr rfl fun p _ => by rw [top_inf_eq]]
    linarith
  have a9 := (sum_eq_sum_iff_of_le fun p _ => a7 p).mp a8
  have a10 : ∀ p, ∀ x ∈ Γ p, ∃ z ∈ X, z.1 = x ∧ z.2 ∈ dualFam L p := fun p x hx => by
    rw [← Submodule.eq_of_le_of_finrank_eq (a6 p) (by exact_mod_cast a9 p (mem_univ p))] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    exact ⟨z, hz.1, rfl, hz.2.2⟩
  have hbij : Function.Bijective ((LinearMap.fst K E (Module.Dual K E)).domRestrict X) := by
    refine ⟨(injective_iff_map_eq_zero _).mpr fun z hz => Subtype.ext (hinj z.1 z.2 hz), fun x => ?_⟩
    have a11 : x ∈ X.map (LinearMap.fst K E (Module.Dual K E)) := by rw [hX0]; trivial
    obtain ⟨z, hz, rfl⟩ := a11
    exact ⟨⟨z, hz⟩, rfl⟩
  let φ : X ≃ₗ[K] E := LinearEquiv.ofBijective _ hbij
  let ι : E →ₗ[K] Module.Dual K E := ((LinearMap.snd K E (Module.Dual K E)).comp X.subtype).comp φ.symm.toLinearMap
  have hι : ∀ z ∈ X, ι z.1 = z.2 := fun z hz => by
    have a11 : φ.symm z.1 = ⟨z, hz⟩ := by rw [LinearEquiv.symm_apply_eq]; rfl
    change (φ.symm z.1).val.2 = z.2
    rw [a11]
  have hι1 : ι e = β := hι _ hX1
  have hι2 : ∀ x, ι x e = β x := fun x => by
    have a11 : x ∈ X.map (LinearMap.fst K E (Module.Dual K E)) := by rw [hX0]; trivial
    obtain ⟨z, hz, rfl⟩ := a11
    change ι z.1 e = β z.1
    rw [hι z hz, hX z hz]
  have hι3 : ∀ p, ∀ x ∈ Γ p, ι x ∈ dualFam L p := fun p x hx => by
    obtain ⟨z, hz, rfl, hz2⟩ := a10 p x hx
    rwa [hι z hz]
  -- the subspaces of the rows
  have hmap : ∀ (S : V → Prop) p, (twistIf e β S Γ p).map ι ≤ twistIf β (Module.Dual.eval K E e) S (dualFam L) p := by
    rintro S p _ ⟨x, hx, rfl⟩
    rw [mem_twistIf h2 hβ']
    have a11 := hι3 p _ ((mem_twistIf h2 h.beta).mp hx)
    rw [twistIfMap_apply, map_add, map_smul, hι1] at a11
    rw [twistIfMap_apply, Module.Dual.eval_apply, hι2]
    exact a11
  have hsub : ∀ q, (L q).map ι ≤ dualSub e β Γ q := fun q => by
    obtain ⟨M₀, hM₀, hm₀⟩ := exists_least_max b (twistIf e β (twinArc T (q, false)) Γ)
    obtain ⟨M₁, hM₁, hm₁⟩ := exists_least_max b (twistIf e β (twinArc T (q, true)) Γ)
    have a12 := map_le_of_isMaxDeg b ι (hmap (twinArc T (q, false))) hM₀ hm₀ (h.dualSub_isMax hmax (q, false))
    have a13 := map_le_of_isMaxDeg b ι (hmap (twinArc T (q, true))) hM₁ hm₁ (h.dualSub_isMax hmax (q, true))
    refine (Submodule.map_mono (h.le_sup q M₀ M₁ hM₀ hM₁)).trans ?_
    rw [Submodule.map_sup]
    exact sup_le a12 a13
  have h4 : ∀ q, ∀ l ∈ L q, ∀ x ∈ Γ q, ι l x + β x * β l = 0 := fun q l hl x hx => by
    have a14 := (Submodule.mem_dualAnnihilator _).mp (hsub q ⟨l, hl, rfl⟩) (twist e β x) ⟨x, hx, rfl⟩
    rwa [twist_apply, map_add, map_smul, hι2, smul_eq_mul] at a14
  -- the difference of the two forms
  have htwo : ∀ a : K, a + a = 0 := fun a => by rw [← two_mul, h2, zero_mul]
  let δ : E →ₗ[K] Module.Dual K E := ι + ι.flip + β.smulRight (β : Module.Dual K E)
  have hδ : ∀ x y, δ x y = ι x y + ι y x + β x * β y := fun x y => rfl
  have hδe : e ∈ LinearMap.ker δ := by
    rw [LinearMap.mem_ker]
    refine LinearMap.ext fun y => ?_
    rw [hδ, hι1, hι2, h.beta, zero_mul, add_zero, htwo]
    rfl
  have hδ1 : ∀ ξ ∈ (⊤ : Submodule K E).map δ, ξ e = 0 := by
    rintro _ ⟨x, _, rfl⟩
    rw [hδ, hι1, hι2, h.beta, mul_zero, add_zero, htwo]
  have hδ2 : ∀ p, (Γ p).map δ ≤ dualFam L p := by
    rintro p _ ⟨x, hx, rfl⟩
    refine (Submodule.mem_dualAnnihilator _).mpr fun l hl => ?_
    have a15 : ι x l = 0 := (Submodule.mem_dualAnnihilator _).mp (hι3 p x hx) l hl
    rw [hδ, a15, zero_add]
    exact h4 p l hl x hx
  have a16 := deg_le_inf_ker_add b δ hδ2 ⊤
  rw [top_inf_eq] at a16
  have hδ0 : LinearMap.ker δ = ⊤ := by
    by_contra hne
    have a17 := h.mem_lt _ hδe hne
    have a18 : (⊤ : Submodule K E).map δ ≠ ⊥ := fun h0 => hne (LinearMap.ker_eq_top.mpr (LinearMap.range_eq_bot.mp (by rwa [LinearMap.range_eq_map])))
    have a19 := h.dual_neg hδ1 a18
    linarith
  refine LinearMap.ext fun x => ?_
  have a20 : δ x x = 0 := by
    have a21 : x ∈ LinearMap.ker δ := by rw [hδ0]; trivial
    rw [LinearMap.mem_ker.mp a21]
    rfl
  rw [hδ, htwo, zero_add] at a20
  exact mul_self_eq_zero.mp a20

end StableData

end Stable

end OddCrossing
