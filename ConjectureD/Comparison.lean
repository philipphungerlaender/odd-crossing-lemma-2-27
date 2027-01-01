module

public import ConjectureD.Translation

/-!
# The comparison of the solution for two systems of nodes

Let `h` be the polynomial from `exists_solution`. We compare `h` for two systems of nodes that differ only in a set `S` of at most `k + 1` nodes (`theta`). The product of the
factors for the nodes of `S` different from `v` selects the node `v` (`bP`). The result does not change if we enlarge `S` (`theta_insert`), it is zero if `v` is the same
node in both systems (`theta_zero`), and the sum for the two orders of the systems is the sum of the terms for the pairs of equal vertices (`theta_swap`).
-/

@[expose] public section

noncomputable section
open Polynomial Finset Matrix
open scoped Classical BigOperators

namespace ConjectureD

variable {F₀ V : Type} [Field F₀] [Fintype V]

/-- The common denominator of the numbers `nodeWeight`, divided by the denominator at `p`. -/
def eP (p : V) : P1 F₀ V := ∏ k ∈ univ.erase p, diffProd F₀ k

/-- The polynomial that selects the node `v` in the set `S`, without denominators. -/
def bP (v : V) (S : Finset V) (p : V) : P1 F₀ V :=
  (∏ u ∈ S.erase v, (MvPolynomial.X p - MvPolynomial.X u)) * ∏ u ∈ univ \ S, (MvPolynomial.X v - MvPolynomial.X u)

section Ring

variable {R : Type} [CommRing R] (ρ : V → V → R) (k : ℕ) (o v : V) (h : (Inv F₀ o)[X][X]) (g₀ g₁ : P1 F₀ V →+* R) (S : Finset V)

/-- One term of the sum `theta`. -/
def thTerm (p q : V) : R := g₀ (eP p) * g₁ (eP q) * ((g₀ (MvPolynomial.X p) + g₁ (MvPolynomial.X q)) ^ (k + 1) * (g₀ (bP v S p) * g₁ (bP v S q)) *
  (evHom o g₀ (g₀ (MvPolynomial.X p) + g₀ (MvPolynomial.X o)) (g₁ (MvPolynomial.X q) + g₀ (MvPolynomial.X o)) h *
    evHom o g₁ (g₁ (MvPolynomial.X q) + g₁ (MvPolynomial.X o)) (g₀ (MvPolynomial.X p) + g₁ (MvPolynomial.X o)) h))

/-- The comparison of the solution for the nodes `g₀ (X p)` and for the nodes `g₁ (X p)`, with the weights `ρ p q`. -/
def theta : R := ∑ p, ∑ q, ρ p q * thTerm k o v h g₀ g₁ S p q

theorem map_thTerm {R' : Type} [CommRing R'] (φ : R →+* R') (p q : V) :
    φ (thTerm k o v h g₀ g₁ S p q) = thTerm k o v h (φ.comp g₀) (φ.comp g₁) S p q := by
  simp only [thTerm, map_mul, map_pow, map_add, evHom_comp, RingHom.comp_apply]

theorem map_theta {R' : Type} [CommRing R'] (φ : R →+* R') :
    φ (theta ρ k o v h g₀ g₁ S) = theta (fun p q => φ (ρ p q)) k o v h (φ.comp g₀) (φ.comp g₁) S := by
  simp only [theta, map_sum, map_mul, map_thTerm]

/-- A common translation of all nodes does not change the sum. -/
theorem theta_translate [CharP R 2] {g₀' g₁' : P1 F₀ V →+* R} (ε : R) (c₀ : ∀ r, g₀ (MvPolynomial.C r) = g₀' (MvPolynomial.C r))
    (c₁ : ∀ r, g₁ (MvPolynomial.C r) = g₁' (MvPolynomial.C r)) (h₀ : ∀ p, g₀ (MvPolynomial.X p) = g₀' (MvPolynomial.X p) + ε)
    (h₁ : ∀ p, g₁ (MvPolynomial.X p) = g₁' (MvPolynomial.X p) + ε) : theta ρ k o v h g₀ g₁ S = theta ρ k o v h g₀' g₁' S := by
  have hε : ∀ a b : R, a + ε + (b + ε) = a + b := fun a b => by
    rw [add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]
  have hc : ∀ g g' : P1 F₀ V →+* R, (∀ r, g (MvPolynomial.C r) = g' (MvPolynomial.C r)) → (∀ p, g (MvPolynomial.X p) = g' (MvPolynomial.X p) + ε) →
      (∀ p, g (eP p) = g' (eP p)) ∧ (∀ p, g (bP v S p) = g' (bP v S p)) ∧ g.comp (shiftHom o) = g'.comp (shiftHom o) := by
    intro g g' hgC hg
    refine ⟨fun p => ?_, fun p => ?_, ?_⟩
    · simp only [eP, diffProd, map_prod, map_sub, hg, add_sub_add_right_eq_sub]
    · simp only [bP, map_mul, map_prod, map_sub, hg, add_sub_add_right_eq_sub]
    · apply MvPolynomial.ringHom_ext
      · intro r
        rw [RingHom.comp_apply, RingHom.comp_apply, shiftHom_C, hgC]
      · intro p
        simp only [RingHom.comp_apply, shiftHom_X, map_add, hg, hε]
  obtain ⟨a₀, b₀, d₀⟩ := hc g₀ g₀' c₀ h₀
  obtain ⟨a₁, b₁, d₁⟩ := hc g₁ g₁' c₁ h₁
  unfold theta
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => congrArg _ ?_
  simp only [thTerm, a₀, a₁, b₀, b₁, evHom_congr d₀, evHom_congr d₁, h₀, h₁, hε]

end Ring

/-! ### The selecting polynomials -/

theorem bP_self {v : V} {S : Finset V} (hv : v ∈ S) : (bP v S v : P1 F₀ V) = ∏ u ∈ univ.erase v, (MvPolynomial.X v - MvPolynomial.X u) := by
  rw [bP, ← prod_union]
  · refine prod_congr ?_ fun _ _ => rfl
    ext u
    simp only [mem_union, mem_erase, mem_sdiff, mem_univ, true_and, and_true]
    constructor
    · rintro (h | h)
      · exact h.1
      · exact fun h' => h (h' ▸ hv)
    · intro h
      by_cases hu : u ∈ S
      · exact Or.inl ⟨h, hu⟩
      · exact Or.inr hu
  · rw [Finset.disjoint_left]
    intro u hu hu'
    exact (mem_sdiff.mp hu').2 (mem_erase.mp hu).2

theorem bP_zero {v p : V} {S : Finset V} (hp : p ∈ S) (hpv : p ≠ v) : (bP v S p : P1 F₀ V) = 0 := by
  rw [bP, prod_eq_zero (mem_erase.mpr ⟨hpv, hp⟩) (sub_self _), zero_mul]

theorem bP_insert {v u : V} {S : Finset V} (hv : v ∈ S) (hu : u ∉ S) (p : V) :
    (bP v (insert u S) p : P1 F₀ V) = bP v S p + (∏ w ∈ S, (MvPolynomial.X p - MvPolynomial.X w)) * ∏ w ∈ univ \ insert u S, (MvPolynomial.X v - MvPolynomial.X w) := by
  have huv : u ≠ v := fun h' => hu (h' ▸ hv)
  have h1 : (insert u S).erase v = insert u (S.erase v) := erase_insert_of_ne huv
  have h2 : univ \ S = insert u (univ \ insert u S) := by
    ext w
    simp only [mem_sdiff, mem_univ, true_and, mem_insert, not_or]
    constructor
    · intro h; by_cases hw : w = u
      · exact Or.inl hw
      · exact Or.inr ⟨hw, h⟩
    · rintro (rfl | h)
      · exact hu
      · exact h.2
  rw [bP, bP, h1, prod_insert (fun h' => hu (mem_erase.mp h').2), h2, prod_insert (by simp), ← mul_prod_erase S _ hv]
  ring

/-! ### The three properties -/

/-- The property of the polynomial `h` from `exists_solution`. -/
def IsSol (ρ : V → V → F₀) (k a b : ℕ) (o : V) (h : (Inv F₀ o)[X][X]) : Prop :=
  ∀ (F : Type) [Field F] [CharP F 2] (g : P1 F₀ V →+* F), Function.Injective (fun p => g (MvPolynomial.X p)) →
    ∃ H ∈ Bi F a b, (∀ x y, at2 x y H = evHom o g (x + g (MvPolynomial.X o)) (y + g (MvPolynomial.X o)) h) ∧
      Sol (fun p q => g (MvPolynomial.C (ρ p q))) k a b (fun p => g (MvPolynomial.X p)) H

variable {F : Type} [Field F]

theorem eP_eq (g : P1 F₀ V →+* F) (hg : Function.Injective fun p => g (MvPolynomial.X p)) (p : V) :
    g (eP p) = (∏ k, g (diffProd F₀ k)) * nodeWeight (fun p => g (MvPolynomial.X p)) p := by
  have h1 : g (diffProd F₀ p) = (nodeWeight (fun p => g (MvPolynomial.X p)) p)⁻¹ := by
    rw [diffProd, map_prod, nodeWeight, inv_inv]
    exact prod_congr rfl fun j _ => by rw [map_sub]
  rw [eP, map_prod, ← mul_prod_erase univ (fun k => g (diffProd F₀ k)) (mem_univ p), h1]
  field_simp [nodeWeight_ne_zero hg p]

theorem bP_eq (g : P1 F₀ V →+* F) (v : V) (S : Finset V) (p : V) : g (bP v S p) =
    (∏ u ∈ S.erase v, (g (MvPolynomial.X p) - g (MvPolynomial.X u))) * g (∏ u ∈ univ \ S, (MvPolynomial.X v - MvPolynomial.X u)) := by
  rw [bP, map_mul, map_prod]
  simp only [map_sub]

variable {ρ : V → V → F₀} {ρ' : V → V → F} {k a b : ℕ} {o v : V} {h : (Inv F₀ o)[X][X]} {g₀ g₁ : P1 F₀ V →+* F} {S : Finset V}

theorem theta_eq {H₀ H₁ : F[X][X]} (h₀ : Function.Injective fun p => g₀ (MvPolynomial.X p)) (h₁ : Function.Injective fun p => g₁ (MvPolynomial.X p))
    (e₀ : ∀ x y, at2 x y H₀ = evHom o g₀ (x + g₀ (MvPolynomial.X o)) (y + g₀ (MvPolynomial.X o)) h)
    (e₁ : ∀ x y, at2 x y H₁ = evHom o g₁ (x + g₁ (MvPolynomial.X o)) (y + g₁ (MvPolynomial.X o)) h) :
    theta ρ' k o v h g₀ g₁ S = (∏ k, g₀ (diffProd F₀ k)) * (∏ k, g₁ (diffProd F₀ k)) *
      gsum ρ' k (fun p => g₀ (MvPolynomial.X p)) (fun p => g₁ (MvPolynomial.X p)) H₀ H₁ (fun p => g₀ (bP v S p)) (fun p => g₁ (bP v S p)) := by
  unfold theta gsum
  rw [mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [thTerm, eP_eq g₀ h₀, eP_eq g₁ h₁, ← e₀, ← e₁]; ring

variable [CharP F 2]

omit [Fintype V] in
theorem bP_poly (y : V → F) (S : Finset V) (c : F) (p : V) : ((∏ u ∈ S, (X + C (y u))) * C c : F[X]).eval (y p) = (∏ u ∈ S, (y p - y u)) * c := by
  rw [eval_mul, eval_prod, eval_C]
  exact congrArg (· * c) (prod_congr rfl fun u _ => by rw [eval_add, eval_X, eval_C, CharTwo.sub_eq_add])

omit [Fintype V] [CharP F 2] in
theorem bP_poly_low (y : V → F) (S : Finset V) (c : F) (hS : S.card ≤ k) : Low (k + 1) ((∏ u ∈ S, (X + C (y u))) * C c : F[X]) := by
  intro m hm
  rw [coeff_mul_C, low_prod S y m (by omega), zero_mul]

/-- **A larger set gives the same value** if only the nodes of the smaller set differ. -/
theorem theta_insert (hρ : IsWeight ρ') (r₀ : ∀ p q, g₀ (MvPolynomial.C (ρ p q)) = ρ' p q) (r₁ : ∀ p q, g₁ (MvPolynomial.C (ρ p q)) = ρ' p q)
    (hh : IsSol ρ k a b o h) (ha : 1 ≤ a) (hN : a + b + 2 * k + 1 = Fintype.card V)
    (h₀ : Function.Injective fun p => g₀ (MvPolynomial.X p)) (h₁ : Function.Injective fun p => g₁ (MvPolynomial.X p))
    {u : V} (hv : v ∈ S) (hu : u ∉ S) (hS : S.card ≤ k) (he : ∀ p ∉ S, g₀ (MvPolynomial.X p) = g₁ (MvPolynomial.X p)) :
    theta ρ' k o v h g₀ g₁ (insert u S) = theta ρ' k o v h g₀ g₁ S := by
  obtain ⟨H₀, m₀, e₀, s₀⟩ := hh F g₀ h₀
  obtain ⟨H₁, m₁, e₁, s₁⟩ := hh F g₁ h₁
  simp only [r₀] at s₀
  simp only [r₁] at s₁
  rw [theta_eq h₀ h₁ e₀ e₁, theta_eq h₀ h₁ e₀ e₁]
  refine congrArg _ ?_
  have hk : (S.erase v).card ≤ k := (card_le_card (erase_subset v S)).trans hS
  have hk' : ((insert u S).erase v).card ≤ k := by rw [card_erase_of_mem (mem_insert_of_mem hv), card_insert_of_notMem hu]; omega
  have i₀ : ∀ g : P1 F₀ V →+* F, (fun p => g (bP v (insert u S) p)) = fun p => g (bP v S p) +
      (∏ w ∈ S, (g (MvPolynomial.X p) - g (MvPolynomial.X w))) * g (∏ w ∈ univ \ insert u S, (MvPolynomial.X v - MvPolynomial.X w)) := by
    intro g
    funext p
    rw [bP_insert hv hu, map_add, map_mul, map_prod]
    simp only [map_sub]
  have j : ∀ (g : P1 F₀ V →+* F) (T : Finset V), (fun p => g (bP v T p)) = fun p => ((∏ u ∈ T.erase v, (X + C (g (MvPolynomial.X u)))) *
      C (g (∏ u ∈ univ \ T, (MvPolynomial.X v - MvPolynomial.X u))) : F[X]).eval (g (MvPolynomial.X p)) := by
    intro g T
    funext p
    rw [bP_poly (fun p => g (MvPolynomial.X p)), bP_eq]
  have v₁ : gsum ρ' k (fun p => g₀ (MvPolynomial.X p)) (fun p => g₁ (MvPolynomial.X p)) H₀ H₁ (fun p => g₀ (bP v S p))
      (fun p => (∏ w ∈ S, (g₁ (MvPolynomial.X p) - g₁ (MvPolynomial.X w))) * g₁ (∏ w ∈ univ \ insert u S, (MvPolynomial.X v - MvPolynomial.X w))) = 0 := by
    rw [gsum_mul_right, j g₀ S]
    rw [gsum_vanish h₀ h₁ he hS m₁ s₀ (bP_poly_low (fun p => g₀ (MvPolynomial.X p)) _ _ hk), mul_zero]
  have v₂ : gsum ρ' k (fun p => g₀ (MvPolynomial.X p)) (fun p => g₁ (MvPolynomial.X p)) H₀ H₁
      (fun p => (∏ w ∈ S, (g₀ (MvPolynomial.X p) - g₀ (MvPolynomial.X w))) * g₀ (∏ w ∈ univ \ insert u S, (MvPolynomial.X v - MvPolynomial.X w)))
      (fun p => g₁ (bP v (insert u S) p)) = 0 := by
    rw [gsum_mul_left, j g₁ (insert u S)]
    rw [gsum_vanish' hρ h₀ h₁ ha hN he hS m₀ m₁ s₁ (bP_poly_low (fun p => g₁ (MvPolynomial.X p)) _ _ hk'), mul_zero]
  rw [i₀ g₀, gsum_add_left, v₂, add_zero, i₀ g₁, gsum_add_right, v₁, add_zero]

/-- **The value is zero** if the node `v` is the same for both systems. -/
theorem theta_zero (r₀ : ∀ p q, g₀ (MvPolynomial.C (ρ p q)) = ρ' p q) (hh : IsSol ρ k a b o h)
    (h₀ : Function.Injective fun p => g₀ (MvPolynomial.X p)) (h₁ : Function.Injective fun p => g₁ (MvPolynomial.X p))
    (hk : (S.erase v).card ≤ k) (he : ∀ p ∉ S.erase v, g₀ (MvPolynomial.X p) = g₁ (MvPolynomial.X p)) :
    theta ρ' k o v h g₀ g₁ S = 0 := by
  obtain ⟨H₀, m₀, e₀, s₀⟩ := hh F g₀ h₀
  obtain ⟨H₁, m₁, e₁, -⟩ := hh F g₁ h₁
  simp only [r₀] at s₀
  rw [theta_eq h₀ h₁ e₀ e₁]
  have j₀ : (fun p => g₀ (bP v S p)) = fun p => ((∏ u ∈ S.erase v, (X + C (g₀ (MvPolynomial.X u)))) *
      C (g₀ (∏ u ∈ univ \ S, (MvPolynomial.X v - MvPolynomial.X u))) : F[X]).eval (g₀ (MvPolynomial.X p)) := by
    funext p
    rw [bP_poly (fun p => g₀ (MvPolynomial.X p)), bP_eq]
  have j₁ : (fun p => g₁ (bP v S p)) = fun p => (∏ u ∈ S.erase v, (g₁ (MvPolynomial.X p) - g₁ (MvPolynomial.X u))) *
      g₁ (∏ u ∈ univ \ S, (MvPolynomial.X v - MvPolynomial.X u)) := funext fun p => bP_eq g₁ v S p
  rw [j₀, j₁, gsum_mul_right, gsum_vanish h₀ h₁ he hk m₁ s₀ (bP_poly_low (fun p => g₀ (MvPolynomial.X p)) _ _ hk), mul_zero, mul_zero]

/-- **The symmetry.** -/
theorem theta_swap (hρ : IsWeight ρ') (hh : IsSol ρ k a b o h) (ha : 1 ≤ a) (hN : a + b + 2 * k + 1 = Fintype.card V)
    (h₀ : Function.Injective fun p => g₀ (MvPolynomial.X p)) (h₁ : Function.Injective fun p => g₁ (MvPolynomial.X p))
    (hk : (S.erase v).card ≤ k) :
    theta ρ' k o v h g₀ g₁ S + theta ρ' k o v h g₁ g₀ S = ∑ p, thTerm k o v h g₀ g₁ S p p := by
  obtain ⟨H₀, m₀, e₀, -⟩ := hh F g₀ h₀
  obtain ⟨H₁, m₁, e₁, -⟩ := hh F g₁ h₁
  rw [theta_eq h₀ h₁ e₀ e₁, theta_eq h₁ h₀ e₁ e₀]
  have j₀ : (fun p => g₀ (bP v S p)) = fun p => ((∏ u ∈ S.erase v, (X + C (g₀ (MvPolynomial.X u)))) *
      C (g₀ (∏ u ∈ univ \ S, (MvPolynomial.X v - MvPolynomial.X u))) : F[X]).eval (g₀ (MvPolynomial.X p)) := by
    funext p
    rw [bP_poly (fun p => g₀ (MvPolynomial.X p)), bP_eq]
  have h2 := gsum_swap (k := k) (y₀ := fun p => g₀ (MvPolynomial.X p)) (y₁ := fun p => g₁ (MvPolynomial.X p)) (γ' := fun p => g₁ (bP v S p)) hρ h₀ ha hN m₀ m₁
    (bP_poly_low (fun p => g₀ (MvPolynomial.X p)) (S.erase v) (g₀ (∏ u ∈ univ \ S, (MvPolynomial.X v - MvPolynomial.X u))) hk)
  rw [← j₀] at h2
  rw [mul_comm (∏ k, g₁ (diffProd F₀ k)), ← mul_add, h2, mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [thTerm, eP_eq g₀ h₀, eP_eq g₁ h₁, ← e₀, ← e₁, ← congrFun j₀ p]
  ring

end ConjectureD
