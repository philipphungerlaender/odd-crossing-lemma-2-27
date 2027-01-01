module

public import OddCrossing.Defs
public import OddCrossing.Graphs.Exchange

/-!
The edges at a vertex, the boundary of a chain of edges, and the chains that belong to a family of symmetric polynomials.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
open Finset Module OAI.Paper170
open scoped BigOperators Classical
open OddCrossing.Lines

namespace OddCrossing

variable {𝕜 : Type} [Field 𝕜] {V E : Type}

/-- `e` is an edge at `v`. -/
def At (G : Graph V E) (v : V) (e : E) : Prop := G.src e = v ∨ G.dst e = v

/-- The edges at a vertex. -/
abbrev _root_.OAI.Paper170.Graph.IncidentEdge (G : Graph V E) (v : V) := {e : E // G.src e = v ∨ G.dst e = v}

/-! ### The other endpoint of an edge -/

variable {G : Graph V E}

/-- The other endpoint of an edge at `v`. -/
def other (G : Graph V E) (v : V) (e : E) : V := if G.src e = v then G.dst e else G.src e

theorem other_ne (v : V) (e : E) : other G v e ≠ v := by
  unfold other
  split_ifs with h
  · intro h'; exact G.loopless e (h.trans h'.symm)
  · exact h

theorem other_at (v : V) (e : E) : At G (other G v e) e := by
  unfold other
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem other_inj {v : V} {e f : E} (he : At G v e) (hf : At G v f) (h : other G v e = other G v f) : e = f := by
  unfold other at h
  apply G.simple
  split_ifs at h with h1 h2 h2
  · left; exact ⟨h1.trans h2.symm, h⟩
  · right; exact ⟨h1.trans (hf.resolve_left h2).symm, h⟩
  · right; exact ⟨h, (he.resolve_left h1).trans h2.symm⟩
  · left; exact ⟨h, (he.resolve_left h1).trans (hf.resolve_left h2).symm⟩

theorem other_src (f : E) : other G (G.src f) f = G.dst f := by simp [other]

theorem other_dst (f : E) : other G (G.dst f) f = G.src f := by
  unfold other; rw [ite_eq_right (G.loopless f)]

/-! ### The boundary -/

section Boundary

variable [Fintype V] [Fintype E]

variable (𝕜) in
/-- `1` if the edge `e` starts at `v`, `-1` if it ends at `v`, and `0` otherwise. -/
def endpointSign (G : Graph V E) (v : V) (e : E) : 𝕜 := if G.src e = v then 1 else if G.dst e = v then -1 else 0

/-- The boundary of a chain. A chain is a cycle if its boundary is zero at every vertex. -/
def boundary (G : Graph V E) (z : E → 𝕜) (v : V) : 𝕜 := ∑ e, z e * ((if G.dst e = v then 1 else 0) - (if G.src e = v then 1 else 0))

/-- The boundary as a linear map. -/
def boundaryLinear (G : Graph V E) : (E → 𝕜) →ₗ[𝕜] (V → 𝕜) where
  toFun z := boundary G z
  map_add' z w := by funext v; simp [boundary, add_mul, Finset.sum_add_distrib]
  map_smul' a z := by funext v; simp [boundary, mul_assoc, Finset.mul_sum]

/-- The cycles: the chains whose boundary is zero at every vertex. -/
def cycles (𝕜 : Type) [Field 𝕜] (G : Graph V E) : Submodule 𝕜 (E → 𝕜) := LinearMap.ker (boundaryLinear G)

theorem mem_cycles {z : E → 𝕜} : z ∈ cycles 𝕜 G ↔ ∀ v, boundary G z v = 0 := LinearMap.mem_ker.trans funext_iff

omit [Fintype V] [Fintype E] in
theorem endpointSign_eq_sub_indicators (v : V) (e : E) :
    endpointSign 𝕜 G v e = (if G.src e = v then 1 else 0) - (if G.dst e = v then 1 else 0) := by
  by_cases hs : G.src e = v
  · have ht : G.dst e ≠ v := fun h => G.loopless e (hs.trans h.symm)
    simp [endpointSign, hs, ht]
  · by_cases ht : G.dst e = v <;> simp [endpointSign, hs, ht]

omit [Fintype E] in
theorem sum_endpointSign (e : E) (f : V → 𝕜) : ∑ v, endpointSign 𝕜 G v e * f v = f (G.src e) - f (G.dst e) := by
  simp [endpointSign_eq_sub_indicators, sub_mul, ite_mul, Finset.sum_sub_distrib]

omit [Fintype V] [Fintype E] in
theorem endpointSign_eq_zero (G : Graph V E) (v : V) (e : E) (h : ¬At G v e) : endpointSign 𝕜 G v e = 0 := by
  simp [endpointSign, (not_or.mp h).1, (not_or.mp h).2]

omit [Fintype V] in
theorem boundary_eq (z : E → 𝕜) (v : V) : boundary G z v = -∑ e, endpointSign 𝕜 G v e * z e := by
  unfold boundary
  rw [← sum_neg_distrib]
  apply sum_congr rfl; intro e _
  rw [endpointSign_eq_sub_indicators]; ring

end Boundary

/-! ### The chains of a family -/

variable [Infinite 𝕜]

/-- The value of a function of two variables at an edge. -/
def ev (G : Graph V E) (t : V → 𝕜) (g : (Fun 𝕜)) (e : E) : 𝕜 := g (t (G.src e)) (t (G.dst e))

theorem ev_at {t : V → 𝕜} {k : ℕ} {g : (Fun 𝕜)} (hg : g ∈ Sy 𝕜 k) {v : V} {e : E} (he : At G v e) :
    ev G t g e = g (t v) (t (other G v e)) := by
  unfold ev other
  split_ifs with h
  · rw [h]
  · rw [he.resolve_left h, symm_of_mem hg]

theorem ev_ell_mul {t : V → 𝕜} {v : V} {e : E} (he : At G v e) (k : (Fun 𝕜)) : ev G t (ell (t v) * k) e = 0 := by
  unfold ev
  simp only [Pi.mul_apply, ell]
  rcases he with h | h <;> rw [h] <;> simp

/-- The chain of the family `φ` at `(x, u)`, multiplied by `g`. -/
def chain (G : Graph V E) (t : V → 𝕜) (φ : E → (Fun 𝕜)) (g : (Fun 𝕜)) (x u : 𝕜) : E → 𝕜 := fun f => ev G t g f * φ f x u

theorem chain_add (t : V → 𝕜) (φ : E → (Fun 𝕜)) (g g' : (Fun 𝕜)) (x u : 𝕜) :
    chain G t φ (g + g') x u = chain G t φ g x u + chain G t φ g' x u := by
  funext f; simp only [chain, ev, Pi.add_apply]; ring

theorem chain_smul (t : V → 𝕜) (φ : E → (Fun 𝕜)) (c : 𝕜) (g : (Fun 𝕜)) (x u : 𝕜) :
    chain G t φ (c • g) x u = c • chain G t φ g x u := by
  funext f; simp only [chain, ev, Pi.smul_apply, smul_eq_mul]; ring

/-- `chain` as a linear map in `g`. -/
def chainL (G : Graph V E) (t : V → 𝕜) (φ : E → (Fun 𝕜)) (x u : 𝕜) : (Fun 𝕜) →ₗ[𝕜] (E → 𝕜) where
  toFun g := chain G t φ g x u
  map_add' g g' := chain_add t φ g g' x u
  map_smul' c g := chain_smul t φ c g x u

theorem chainL_apply (t : V → 𝕜) (φ : E → (Fun 𝕜)) (x u : 𝕜) (g : (Fun 𝕜)) : chainL G t φ x u g = chain G t φ g x u := rfl

section Potential

variable [Fintype E]

/-- A linear functional of the chains depends on `u` like the family. -/
theorem functional_mem {t : V → 𝕜} {φ : E → (Fun 𝕜)} {m : ℕ} (h1 : ∀ f, φ f ∈ Sy 𝕜 m) (ℓ : (E → 𝕜) →ₗ[𝕜] 𝕜) (g : (Fun 𝕜))
    (x : 𝕜) : (fun u => ℓ (chain G t φ g x u)) ∈ Pol 𝕜 m := by
  have h : (fun u => ℓ (chain G t φ g x u)) =
      ∑ f, (ev G t g f * ℓ (fun j => if f = j then 1 else 0)) • (φ f x) := by
    funext u
    rw [LinearMap.pi_apply_eq_sum_univ ℓ, Finset.sum_apply]
    apply sum_congr rfl; intro f _
    simp only [chain, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h]
  exact Submodule.sum_mem _ fun f _ => Submodule.smul_mem _ _ (right_mem (h1 f) x)

/-- The potential at `v` of a chain with the factor that belongs to `v`. -/
theorem potential_factor {ω : V → ((E → 𝕜) →ₗ[𝕜] 𝕜)} {t : V → 𝕜} {m : ℕ} {φ : E → (Fun 𝕜)} (h1 : ∀ f, φ f ∈ Sy 𝕜 m) {W : (Fun 𝕜) →ₗ[𝕜] (Fun 𝕜)}
    (hW : ∀ g ∈ Sy 𝕜 (m + 2), W g ∈ Sy 𝕜 m) (h4 : ∀ v u, ∀ h ∈ Sy 𝕜 m, ω v (chain G t φ (ell (t v) * (ell u * h)) (t v) u) =
      W (ell (t v) * (ell u * h)) (t v) u) (v : V) (u : 𝕜) {k : (Fun 𝕜)} (hk : k ∈ Sy 𝕜 (m + 1)) :
    ω v (chain G t φ (ell (t v) * k) (t v) u) = W (ell (t v) * k) (t v) u := by
  let ρ : (Fun 𝕜) →ₗ[𝕜] (𝕜 → 𝕜) := LinearMap.pi fun u =>
    ((ω v).comp (chainL G t φ (t v) u) - (LinearMap.proj (R := 𝕜) (φ := fun _ : 𝕜 => 𝕜) u).comp
      ((LinearMap.proj (R := 𝕜) (φ := fun _ : 𝕜 => 𝕜 → 𝕜) (t v)).comp W)).comp (LinearMap.mulLeft 𝕜 (ell (t v)))
  have hρ : ∀ k u, ρ k u = ω v (chain G t φ (ell (t v) * k) (t v) u) - W (ell (t v) * k) (t v) u := fun _ _ => rfl
  have key := zero_count (m := m) ρ (by
    intro k hk
    have e1 : ρ k = (fun u => ω v (chain G t φ (ell (t v) * k) (t v) u)) - W (ell (t v) * k) (t v) := rfl
    rw [e1]
    exact Submodule.sub_mem _ (functional_mem h1 _ _ _) (right_mem (hW _ (ell_mul_mem _ hk)) _)) (by
    intro u h hh
    rw [hρ, h4 v u h hh, sub_self]) k hk
  have := congrFun key u
  rw [hρ] at this
  exact sub_eq_zero.mp this

end Potential

/-! ### Division by the factors of an edge -/

theorem vanish_right {a b : 𝕜} (hab : a ≠ b) {k : ℕ} {f : (Fun 𝕜)} (hf : f ∈ Sy 𝕜 k) (h : ∀ v, (ell a * f) b v = 0) :
    ∀ v, f b v = 0 := by
  have h1 := Pol_zero_of_finite (right_mem hf b) {a} (by
    intro v hv
    rw [mem_singleton] at hv
    have h2 := h v
    simp only [Pi.mul_apply, ell] at h2
    exact (mul_eq_zero.mp h2).resolve_left
      (mul_ne_zero (sub_ne_zero.mpr hab) (sub_ne_zero.mpr (Ne.symm hv))))
  exact fun v => congrFun h1 v

theorem zero_of_two {a b : 𝕜} (hab : a ≠ b) {f : (Fun 𝕜)} (hf : f ∈ Sy 𝕜 1) (ha : ∀ v, f a v = 0)
    (hb : ∀ v, f b v = 0) : f = 0 := by
  obtain ⟨f', hf', rfl⟩ := exists_div a 0 hf ha
  rw [eq_zero_of_zero hf' (vanish_right hab hf' hb), mul_zero]

theorem exists_div_two {a b : 𝕜} (hab : a ≠ b) {m : ℕ} {f : (Fun 𝕜)} (hf : f ∈ Sy 𝕜 (m + 2)) (ha : ∀ v, f a v = 0)
    (hb : ∀ v, f b v = 0) : ∃ f' ∈ Sy 𝕜 m, f = ell a * (ell b * f') := by
  obtain ⟨f', hf', rfl⟩ := exists_div a (m + 1) hf ha
  obtain ⟨f'', hf'', rfl⟩ := exists_div b m hf' (vanish_right hab hf' hb)
  exact ⟨f'', hf'', rfl⟩

/-- The chains of a family and of its quotient by the two linear factors. -/
theorem chain_quotient {t : V → 𝕜} {φ φ' : E → (Fun 𝕜)}
    (h : ∀ f, φ f = ell (t (G.src f)) * (ell (t (G.dst f)) * φ' f)) (h' : (Fun 𝕜)) (x u : 𝕜) :
    chain G t φ' (ell x * (ell u * h')) x u = chain G t φ h' x u := by
  funext f
  simp only [chain, ev, h f, Pi.mul_apply]
  have := ell_swap x u (t (G.src f)) (t (G.dst f))
  linear_combination (h' (t (G.src f)) (t (G.dst f)) * φ' f x u) * this

end OddCrossing
