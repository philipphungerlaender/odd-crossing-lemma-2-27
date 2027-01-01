module

public import OddCrossing.Graphs.GridCorner
public import OddCrossing.Graphs.Vertex

/-! Bipartite graphs: the chains that belong to a family of polynomials, and the potentials of these chains. -/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
open Finset Module
open scoped BigOperators Classical

open OAI.Paper170

namespace OddCrossing.Grid

variable {𝕜 : Type} [Field 𝕜] [Infinite 𝕜]

open OddCrossing.Lines (Pol Pol_le Pol_mul Pol_zero Pol_zero_of_finite)

variable {V E : Type} {G : Graph V E}

/-- The point that belongs to an edge: the two numbers at its endpoints, in the coordinates of their classes. -/
def pt (G : Graph V E) (c : V → Bool) (t : V → 𝕜) (e : E) : Bool → 𝕜 :=
  mk (c (G.src e)) (t (G.src e)) (t (G.dst e))

theorem pt_at {c : V → Bool} (hc : ∀ e, c (G.src e) ≠ c (G.dst e)) (t : V → 𝕜) {v : V} {e : E} (he : At G v e) :
    pt G c t e = mk (c v) (t v) (t (other G v e)) := by
  unfold pt other
  split_ifs with h
  · rw [h]
  · have h1 := he.resolve_left h
    have h2 : c (G.src e) = !(c (G.dst e)) := Bool.eq_not_of_ne (hc e)
    rw [h2, mk_not, h1]

theorem other_class {c : V → Bool} (hc : ∀ e, c (G.src e) ≠ c (G.dst e)) {v : V} {e : E} (he : At G v e) :
    c (other G v e) = !(c v) := by
  unfold other
  split_ifs with h
  · rw [← h]; exact Bool.eq_not_of_ne (hc e).symm
  · rw [← he.resolve_left h]; exact Bool.eq_not_of_ne (hc e)

/-- The chain of the family `φ` at the point `P`, multiplied by `g`. -/
def chain (G : Graph V E) (c : V → Bool) (t : V → 𝕜) (φ : E → (Fun 𝕜)) (g : (Fun 𝕜)) (P : Bool → 𝕜) : E → 𝕜 :=
  fun f => g (pt G c t f) * φ f P

/-- `chain` as a linear map in `g`. -/
def chainL (G : Graph V E) (c : V → Bool) (t : V → 𝕜) (φ : E → (Fun 𝕜)) (P : Bool → 𝕜) : (Fun 𝕜) →ₗ[𝕜] (E → 𝕜) where
  toFun g := chain G c t φ g P
  map_add' g g' := by funext f; simp only [chain, Pi.add_apply]; ring
  map_smul' a g := by funext f; simp only [chain, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem chainL_apply (c : V → Bool) (t : V → 𝕜) (φ : E → (Fun 𝕜)) (P : Bool → 𝕜) (g : (Fun 𝕜)) :
    chainL G c t φ P g = chain G c t φ g P := rfl

theorem chain_ell {c : V → Bool} (hc : ∀ e, c (G.src e) ≠ c (G.dst e)) (t : V → 𝕜) (φ : E → (Fun 𝕜)) (P : Bool → 𝕜)
    {v : V} {e : E} (he : At G v e) (k : (Fun 𝕜)) : chain G c t φ (ell (c v) (t v) * k) P e = 0 := by
  simp only [chain, Pi.mul_apply, ell]
  rw [pt_at hc t he, mk_self, sub_self, zero_mul, zero_mul]

/-- The numbers at the two ends of an edge, in the first and in the second coordinate. -/
def ea (G : Graph V E) (c : V → Bool) (e : E) (σ : Bool) : V := if c (G.src e) = σ then G.src e else G.dst e

theorem ea_at (c : V → Bool) (e : E) (σ : Bool) : At G (ea G c e σ) e := by
  unfold ea; split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem ea_class {c : V → Bool} (hc : ∀ e, c (G.src e) ≠ c (G.dst e)) (e : E) (σ : Bool) : c (ea G c e σ) = σ := by
  unfold ea; split_ifs with h
  · exact h
  · have := hc e
    revert h this
    cases c (G.src e) <;> cases c (G.dst e) <;> cases σ <;> simp

theorem pt_ea {c : V → Bool} (hc : ∀ e, c (G.src e) ≠ c (G.dst e)) (t : V → 𝕜) (e : E) (σ : Bool) :
    pt G c t e σ = t (ea G c e σ) := by
  have h := pt_at hc t (ea_at (G := G) c e σ)
  rw [ea_class hc] at h
  rw [h, mk_self]

variable [Fintype E]

theorem functional_mem {c : V → Bool} {t : V → 𝕜} {φ : E → (Fun 𝕜)} {σ : Bool} {a b : ℕ} (h1 : ∀ f, φ f ∈ Gr 𝕜 σ a b)
    (ℓ : (E → 𝕜) →ₗ[𝕜] 𝕜) (g : (Fun 𝕜)) (s : 𝕜) : (fun u => ℓ (chain G c t φ g (mk σ s u))) ∈ Pol 𝕜 b := by
  have h : (fun u => ℓ (chain G c t φ g (mk σ s u))) =
      ∑ f, (g (pt G c t f) * ℓ (fun j => if f = j then 1 else 0)) • (fun u => φ f (mk σ s u)) := by
    funext u
    rw [LinearMap.pi_apply_eq_sum_univ ℓ, Finset.sum_apply]
    apply sum_congr rfl; intro f _
    simp only [chain, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h]
  exact Submodule.sum_mem _ fun f _ => Submodule.smul_mem _ _ (other_mem (h1 f) s)

/-- The potential at `v` of a chain with the factor that belongs to `v`. -/
theorem potential_factor {ω : V → ((E → 𝕜) →ₗ[𝕜] 𝕜)} {c : V → Bool} {t : V → 𝕜} {φ : E → (Fun 𝕜)} {W : (Fun 𝕜) →ₗ[𝕜] (Fun 𝕜)}
    {v : V} {σ : Bool} {a b : ℕ} (h1 : ∀ f, φ f ∈ Gr 𝕜 σ a b) (hW : ∀ g ∈ Gr 𝕜 σ (a + 1) (b + 1), W g ∈ Gr 𝕜 σ a b)
    (h4 : ∀ u, ∀ h ∈ Gr 𝕜 σ a b, ω v (chain G c t φ (ell σ (t v) * (ell (!σ) u * h)) (mk σ (t v) u)) =
      W (ell σ (t v) * (ell (!σ) u * h)) (mk σ (t v) u)) (u : 𝕜) {k : (Fun 𝕜)} (hk : k ∈ Gr 𝕜 σ a (b + 1)) :
    ω v (chain G c t φ (ell σ (t v) * k) (mk σ (t v) u)) = W (ell σ (t v) * k) (mk σ (t v) u) := by
  let ρ : (Fun 𝕜) →ₗ[𝕜] (𝕜 → 𝕜) := LinearMap.pi fun u =>
    ((ω v).comp (chainL G c t φ (mk σ (t v) u)) -
      (LinearMap.proj (R := 𝕜) (φ := fun _ : Bool → 𝕜 => 𝕜) (mk σ (t v) u)).comp W).comp
        (LinearMap.mulLeft 𝕜 (ell σ (t v)))
  have hρ : ∀ k u, ρ k u = ω v (chain G c t φ (ell σ (t v) * k) (mk σ (t v) u)) - W (ell σ (t v) * k) (mk σ (t v) u) :=
    fun _ _ => rfl
  have key := zero_count σ (a := a) (b := b) ρ (by
    intro k hk
    have e1 : ρ k = (fun u => ω v (chain G c t φ (ell σ (t v) * k) (mk σ (t v) u))) -
        (fun u => W (ell σ (t v) * k) (mk σ (t v) u)) := rfl
    rw [e1]
    exact Submodule.sub_mem _ (functional_mem h1 _ _ _) (other_mem (hW _ (ell_mul_self σ _ hk)) _)) (by
    intro u h hh
    rw [hρ, h4 u h hh, sub_self]) k hk
  have := congrFun key u
  rw [hρ] at this
  exact sub_eq_zero.mp this

variable [Fintype V]

omit [Fintype V] in
/-- The potentials of the chains with the factor of the vertex, for the vertices of the first class. -/
theorem potential_true {ω : V → ((E → 𝕜) →ₗ[𝕜] 𝕜)} {c : V → Bool} {t : V → 𝕜} {p q : ℕ} {φ : E → (Fun 𝕜)} (h1 : ∀ f, φ f ∈ Gr 𝕜 true p q)
    {W : (Fun 𝕜) →ₗ[𝕜] (Fun 𝕜)} (hW : ∀ g ∈ Gr 𝕜 true (p + 1) (q + 1), W g ∈ Gr 𝕜 true p q)
    (h4 : ∀ v u, ∀ h ∈ Gr 𝕜 true p q,
      ω v (chain G c t φ (ell true (mk (c v) (t v) u true) * (ell false (mk (c v) (t v) u false) * h)) (mk (c v) (t v) u)) =
      W (ell true (mk (c v) (t v) u true) * (ell false (mk (c v) (t v) u false) * h)) (mk (c v) (t v) u)) :
    ∀ w, c w = true → ∀ u, ∀ k ∈ Gr 𝕜 true p (q + 1),
      ω w (chain G c t φ (ell true (t w) * k) (mk true (t w) u)) = W (ell true (t w) * k) (mk true (t w) u) := by
  intro w hw u k hk
  apply potential_factor (σ := true) (a := p) (b := q) h1 hW _ u hk
  intro u h hh
  have := h4 w u h hh
  rwa [hw] at this

omit [Fintype V] in
/-- The same for the vertices of the second class. -/
theorem potential_false {ω : V → ((E → 𝕜) →ₗ[𝕜] 𝕜)} {c : V → Bool} {t : V → 𝕜} {p q : ℕ} {φ : E → (Fun 𝕜)} (h1 : ∀ f, φ f ∈ Gr 𝕜 true p q)
    {W : (Fun 𝕜) →ₗ[𝕜] (Fun 𝕜)} (hW : ∀ g ∈ Gr 𝕜 true (p + 1) (q + 1), W g ∈ Gr 𝕜 true p q)
    (h4 : ∀ v u, ∀ h ∈ Gr 𝕜 true p q,
      ω v (chain G c t φ (ell true (mk (c v) (t v) u true) * (ell false (mk (c v) (t v) u false) * h)) (mk (c v) (t v) u)) =
      W (ell true (mk (c v) (t v) u true) * (ell false (mk (c v) (t v) u false) * h)) (mk (c v) (t v) u)) :
    ∀ w, c w = false → ∀ u, ∀ k ∈ Gr 𝕜 false q (p + 1),
      ω w (chain G c t φ (ell false (t w) * k) (mk false (t w) u)) = W (ell false (t w) * k) (mk false (t w) u) := by
  have e1 : ∀ a b, Gr 𝕜 false b a = Gr 𝕜 true a b := fun a b => Gr_not true a b
  intro w hw u k hk
  apply potential_factor (σ := false) (a := q) (b := p) (fun f => by rw [e1]; exact h1 f)
    (fun g hg => by rw [e1] at hg ⊢; exact hW g hg) _ u hk
  intro u h hh
  have := h4 w u h (by rwa [e1] at hh)
  rw [hw, mul_left_comm] at this
  exact this

theorem ell_pair (σ : Bool) (P : Bool → 𝕜) (h : (Fun 𝕜)) :
    ell σ (P σ) * (ell (!σ) (P (!σ)) * h) = ell true (P true) * (ell false (P false) * h) := by
  cases σ
  · exact mul_left_comm _ _ _
  · rfl

end OddCrossing.Grid
