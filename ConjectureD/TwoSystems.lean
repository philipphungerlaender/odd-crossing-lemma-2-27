module

public import Mathlib.Algebra.CharP.Two
public import ConjectureD.LocalForm

/-!
# Two systems of nodes

Let `y₀` and `y₁` be two systems of nodes and `H₀`, `H₁` polynomials with small degrees. We compare them by the sum `gsum` over all pairs of vertices, with a weight
`ρ p q` for every pair. In the whole proof we use only `ρ p q + ρ q p = 1` for `p ≠ q` (`IsWeight`). For a tournament `ρ p q` is `1` for every arc `p → q` and `0` for the
other pairs. There are two rules: a symmetry that holds for all polynomials (`gsum_swap`), and a vanishing rule if `H₀` is orthogonal to all polynomials of a slightly larger
degree (`gsum_vanish`).
-/

@[expose] public section

noncomputable section
open Polynomial Finset
open scoped Classical BigOperators

namespace ConjectureD

variable {F V : Type} [Field F] [Fintype V]

/-- The condition on the weights: for different vertices `p` and `q` the weights of the pairs `(p, q)` and `(q, p)` have the sum `1`. -/
def IsWeight (ρ : V → V → F) : Prop := ∀ p q, p ≠ q → ρ p q + ρ q p = 1

omit [Fintype V] in
theorem IsWeight.map {K : Type} [Field K] {ρ : V → V → F} (hρ : IsWeight ρ) (φ : F →+* K) : IsWeight fun p q => φ (ρ p q) := fun p q h => by
  rw [← map_add, hρ p q h, map_one]

/-- The sum over all pairs of vertices for two systems of nodes. -/
def gsum (ρ : V → V → F) (k : ℕ) (y₀ y₁ : V → F) (H₀ H₁ : F[X][X]) (γ γ' : V → F) : F :=
  ∑ p, ∑ q, ρ p q * (nodeWeight y₀ p * nodeWeight y₁ q *
    ((y₀ p + y₁ q) ^ (k + 1) * (γ p * γ' q) * (at2 (y₀ p) (y₁ q) H₀ * at2 (y₁ q) (y₀ p) H₁)))

variable {ρ : V → V → F} {k : ℕ} {y₀ y₁ : V → F} {H₀ H₁ : F[X][X]} {γ δ γ' δ' : V → F}

theorem gsum_add_left : gsum ρ k y₀ y₁ H₀ H₁ (fun p => γ p + δ p) γ' = gsum ρ k y₀ y₁ H₀ H₁ γ γ' + gsum ρ k y₀ y₁ H₀ H₁ δ γ' := by
  simp only [gsum, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  ring

theorem gsum_add_right : gsum ρ k y₀ y₁ H₀ H₁ γ (fun p => γ' p + δ' p) = gsum ρ k y₀ y₁ H₀ H₁ γ γ' + gsum ρ k y₀ y₁ H₀ H₁ γ δ' := by
  simp only [gsum, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  ring

theorem gsum_mul_left (c : F) : gsum ρ k y₀ y₁ H₀ H₁ (fun p => γ p * c) γ' = c * gsum ρ k y₀ y₁ H₀ H₁ γ γ' := by
  simp only [gsum, mul_sum]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  ring

theorem gsum_mul_right (c : F) : gsum ρ k y₀ y₁ H₀ H₁ γ (fun p => γ' p * c) = c * gsum ρ k y₀ y₁ H₀ H₁ γ γ' := by
  simp only [gsum, mul_sum]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  ring

variable [CharP F 2]

section Swap

variable {a b : ℕ}

/-- **The symmetry.** It only uses that the degrees are small. -/
theorem gsum_swap (hρ : IsWeight ρ) (hy₀ : Function.Injective y₀) (ha : 1 ≤ a) (hN : a + b + 2 * k + 1 = Fintype.card V)
    (h₀ : H₀ ∈ Bi F a b) (h₁ : H₁ ∈ Bi F a b) {Γ : F[X]} (hΓ : Low (k + 1) Γ) :
    gsum ρ k y₀ y₁ H₀ H₁ (fun p => Γ.eval (y₀ p)) γ' + gsum ρ k y₁ y₀ H₁ H₀ γ' (fun p => Γ.eval (y₀ p)) =
      ∑ p, nodeWeight y₀ p * nodeWeight y₁ p * ((y₀ p + y₁ p) ^ (k + 1) * (Γ.eval (y₀ p) * γ' p) *
        (at2 (y₀ p) (y₁ p) H₀ * at2 (y₁ p) (y₀ p) H₁)) := by
  let t : V → V → F := fun p q => nodeWeight y₀ p * nodeWeight y₁ q *
    ((y₀ p + y₁ q) ^ (k + 1) * (Γ.eval (y₀ p) * γ' q) * (at2 (y₀ p) (y₁ q) H₀ * at2 (y₁ q) (y₀ p) H₁))
  have h1 : ∀ p q, ρ p q * t p q + ρ q p * t p q = t p q + if p = q then t p q else 0 := by
    intro p q
    rw [← add_mul]
    split_ifs with h
    · rw [h, CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, zero_mul]
    · rw [hρ p q h, one_mul, add_zero]
  have h2 : gsum ρ k y₁ y₀ H₁ H₀ γ' (fun p => Γ.eval (y₀ p)) = ∑ p, ∑ q, ρ q p * t p q := by
    rw [sum_comm]
    unfold gsum
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    simp only [t]; rw [add_comm (y₁ p)]; ring
  have h3 : ∑ p, ∑ q, t p q = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun q _ => ?_
    have hP : Low (a + b + 2 * k) ((X + C (y₁ q)) ^ (k + 1) * Γ * (atB (y₁ q) H₀ * atA (y₁ q) H₁)) := by
      refine Low.mono ?_ (((low_X_add_C_pow (y₁ q) (k + 1)).mul hΓ).mul ((atB_low h₀ (y₁ q)).mul (atA_low h₁ (y₁ q))))
      omega
    have h4 := sum_weight hy₀ (hP.mono (by omega))
    rw [hP _ (by omega)] at h4
    have h5 : ∀ p, t p q = nodeWeight y₁ q * γ' q * ((∏ j ∈ univ.erase p, (y₀ p - y₀ j))⁻¹ *
        ((X + C (y₁ q)) ^ (k + 1) * Γ * (atB (y₁ q) H₀ * atA (y₁ q) H₁)).eval (y₀ p)) := by
      intro p
      simp only [t, eval_mul, eval_pow, eval_add, eval_X, eval_C, eval_atB, eval_atA, nodeWeight]
      ring
    rw [sum_congr rfl fun p _ => h5 p, ← mul_sum, h4, mul_zero]
  have h6 : gsum ρ k y₀ y₁ H₀ H₁ (fun p => Γ.eval (y₀ p)) γ' + ∑ p, ∑ q, ρ q p * t p q = (∑ p, ∑ q, t p q) + ∑ p, t p p := by
    change (∑ p, ∑ q, ρ p q * t p q) + _ = _
    simp only [← sum_add_distrib, h1]
    simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
  rw [h2, h6, h3, zero_add]

/-- `H` is orthogonal to all polynomials whose degrees are larger by `k`, with the factor `(x + y) ^ (k + 1)`. -/
def Sol (ρ : V → V → F) (k a b : ℕ) (y : V → F) (H : F[X][X]) : Prop := ∀ G ∈ Bi F (a + k) (b + k),
  pairSum y ρ (fun p q => (y p + y q) ^ (k + 1) * at2 (y p) (y q) H * at2 (y q) (y p) G) = 0

omit [CharP F 2] in
/-- The weights of the nodes for two systems of nodes that agree outside of `S`. -/
theorem weight_change {S : Finset V} (hS : ∀ p ∉ S, y₀ p = y₁ p) {q : V} (hq : q ∉ S) (h1 : Function.Injective y₁) (h0 : Function.Injective y₀) :
    nodeWeight y₁ q * ∏ u ∈ S, (y₁ q - y₁ u) = nodeWeight y₀ q * ∏ u ∈ S, (y₀ q - y₀ u) := by
  have h2 : ∀ y : V → F, Function.Injective y → nodeWeight y q * ∏ u ∈ S, (y q - y u) = (∏ u ∈ (univ.erase q) \ S, (y q - y u))⁻¹ := by
    intro y hy
    have h3 : S ⊆ univ.erase q := fun u hu => mem_erase.mpr ⟨fun h => hq (h ▸ hu), mem_univ u⟩
    have h4 : ∏ u ∈ S, (y q - y u) ≠ 0 := prod_ne_zero_iff.mpr fun u hu => sub_ne_zero.mpr (hy.ne fun h => hq (h ▸ hu))
    rw [nodeWeight, ← prod_sdiff h3, mul_inv, mul_assoc, inv_mul_cancel₀ h4, mul_one]
  rw [h2 y₁ h1, h2 y₀ h0, ← hS q hq]
  refine congrArg _ (prod_congr rfl fun u hu => ?_)
  rw [hS u (mem_sdiff.mp hu).2]

omit [CharP F 2] in
/-- **The vanishing rule.** -/
theorem gsum_vanish (hy₀ : Function.Injective y₀) (hy₁ : Function.Injective y₁) {S : Finset V} (hS : ∀ p ∉ S, y₀ p = y₁ p) (hk : S.card ≤ k)
    (h₁ : H₁ ∈ Bi F a b) (hH : Sol ρ k a b y₀ H₀) {Γ : F[X]} (hΓ : Low (k + 1) Γ) :
    gsum ρ k y₀ y₁ H₀ H₁ (fun p => Γ.eval (y₀ p)) (fun q => ∏ u ∈ S, (y₁ q - y₁ u)) = 0 := by
  let G : F[X][X] := (∏ u ∈ S, (X - C (C (y₀ u)))) * C Γ * H₁
  have hG : G ∈ Bi F (a + k) (b + k) := by
    have h2 := bi_prod S y₀
    have h3 : (C Γ : F[X][X]) ∈ Bi F 1 (k + 1) := by
      refine ⟨fun m hm => by rw [coeff_C, ite_eq_right (by omega)], fun m => ?_⟩
      rw [coeff_C]; split_ifs
      · exact hΓ
      · exact Low.zero _
    exact Bi_mono (by omega) (by omega) (Bi_mul (Bi_mul h2 h3) h₁)
  refine Eq.trans ?_ (hH G hG)
  unfold gsum pairSum
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => congrArg _ ?_
  have h5 : at2 (y₀ q) (y₀ p) G = (∏ u ∈ S, (y₀ q - y₀ u)) * Γ.eval (y₀ p) * at2 (y₀ q) (y₀ p) H₁ := by
    have h6 : ∀ r : F[X], at2 (y₀ q) (y₀ p) (C r) = r.eval (y₀ p) := fun r => by rw [← eval_atA, atA_apply, eval_C]
    simp only [G, map_mul, map_prod, map_sub, at2_X, h6, eval_C]
  beta_reduce
  rw [h5]
  by_cases hq : q ∈ S
  · rw [prod_eq_zero hq (sub_self _), prod_eq_zero hq (sub_self _)]; ring
  · have h7 := weight_change hS hq hy₁ hy₀
    rw [← hS q hq] at h7 ⊢
    linear_combination (nodeWeight y₀ p * (y₀ p + y₀ q) ^ (k + 1) * Γ.eval (y₀ p) * (at2 (y₀ p) (y₀ q) H₀ * at2 (y₀ q) (y₀ p) H₁)) * h7

/-- **The vanishing rule for the other system of nodes.** -/
theorem gsum_vanish' (hρ : IsWeight ρ) (hy₀ : Function.Injective y₀) (hy₁ : Function.Injective y₁) (ha : 1 ≤ a) (hN : a + b + 2 * k + 1 = Fintype.card V)
    {S : Finset V} (hS : ∀ p ∉ S, y₀ p = y₁ p) (hk : S.card ≤ k) (h₀ : H₀ ∈ Bi F a b) (h₁ : H₁ ∈ Bi F a b) (hH : Sol ρ k a b y₁ H₁)
    {Γ : F[X]} (hΓ : Low (k + 1) Γ) :
    gsum ρ k y₀ y₁ H₀ H₁ (fun p => ∏ u ∈ S, (y₀ p - y₀ u)) (fun q => Γ.eval (y₁ q)) = 0 := by
  have h1 : ∀ p, (∏ u ∈ S, (X + C (y₀ u)) : F[X]).eval (y₀ p) = ∏ u ∈ S, (y₀ p - y₀ u) := by
    intro p
    rw [eval_prod]
    exact prod_congr rfl fun u _ => by rw [eval_add, eval_X, eval_C, CharTwo.sub_eq_add]
  have h2 := gsum_swap (k := k) (y₁ := y₁) (γ' := fun q => Γ.eval (y₁ q)) hρ hy₀ ha hN h₀ h₁ ((low_prod S y₀).mono (by omega))
  simp only [h1] at h2
  rw [gsum_vanish hy₁ hy₀ (fun p hp => (hS p hp).symm) hk h₀ hH hΓ, add_zero] at h2
  rw [h2]
  refine sum_eq_zero fun p _ => ?_
  by_cases hp : p ∈ S
  · rw [prod_eq_zero hp (sub_self _)]; ring
  · rw [hS p hp, CharTwo.add_self_eq_zero, zero_pow (by omega)]; ring

end Swap

end ConjectureD
