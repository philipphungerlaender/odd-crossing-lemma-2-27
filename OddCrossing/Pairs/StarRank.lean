import OddCrossing.Pairs.CopyForm
import OddCrossing.Tournament.Semistable

/-! **The rank of the form for one tail.** The edges with the same tail form a tournament. The two rows of every edge appear in the first group of copies.
The families on which the form vanishes satisfy moment equations in the subspaces for these rows. So their dimension is small, because the inequality
for the subspaces holds for every tournament. -/

set_option linter.unusedSectionVars false

noncomputable section
open Finset Module
open scoped Classical BigOperators

namespace OddCrossing

section Star

variable {K V : Type} [Field K] [Fintype V] {n s b r : ℕ}

/-- The subspaces for the rows of a relation. -/
def dualRowSpace (x : Fin n × V → K) (b : ℕ) (T : V → V → Prop) (p : V × Bool) : Submodule K (Fin (n * b) ⊕ (Fin n × V) → K) :=
  codeDual x (n * b) ⊓ LinearMap.ker (localMap x (n * b) (fun p (s : Fin n × V) => twinArc T p s.2) p)

/-- The vector for a polynomial and a row. -/
def rowVector (x l : Fin n × V → K) (b m : ℕ) (T : V → V → Prop) (p : V × Bool) : (Fin m → K) →ₗ[K] (Fin (n * b) ⊕ (Fin n × V) → K) :=
  LinearMap.pi (Sum.elim (fun d => -∑ g, ((if twinArc T p g.2 then x g ^ (d : ℕ) else 0) * l g) • evalCoeff (x g)) fun g => l g • evalCoeff (x g))

theorem rowVector_inl (x l : Fin n × V → K) (b m : ℕ) (T : V → V → Prop) (p : V × Bool) (w : Fin m → K) (d : Fin (n * b)) :
    rowVector x l b m T p w (Sum.inl d) = -∑ g, (if twinArc T p g.2 then x g ^ (d : ℕ) else 0) * (l g * evalCoeff (x g) w) := by
  rw [rowVector, LinearMap.pi_apply, Sum.elim_inl, LinearMap.neg_apply, LinearMap.sum_apply]
  exact congrArg _ (sum_congr rfl fun g _ => by rw [LinearMap.smul_apply, smul_eq_mul, mul_assoc])

theorem rowVector_inr (x l : Fin n × V → K) (b m : ℕ) (T : V → V → Prop) (p : V × Bool) (w : Fin m → K) (g : Fin n × V) :
    rowVector x l b m T p w (Sum.inr g) = l g * evalCoeff (x g) w := rfl

theorem rowVector_mem {x l : Fin n × V → K} (hV : Fintype.card V = b + r) (hl : ∀ k, k + 1 < Fintype.card (Fin n × V) → ∑ i, l i * x i ^ k = 0)
    (T : V → V → Prop) (p : V × Bool) (w : Fin (n * r) → K) : rowVector x l b (n * r) T p w ∈ dualRowSpace x b T p := by
  refine ⟨mem_codeDual.mpr fun d => ?_, LinearMap.mem_ker.mpr (funext fun d => ?_)⟩
  · calc _ = ∑ g, ∑ j : Fin (n * r), w j * (l g * x g ^ ((d : ℕ) + j)) := by
          refine sum_congr rfl fun g _ => ?_
          rw [rowVector_inr, evalCoeff_apply, mul_sum, mul_sum]
          exact sum_congr rfl fun j _ => by rw [pow_add]; ring
      _ = 0 := by
          rw [sum_comm]
          refine sum_eq_zero fun j _ => ?_
          have h1 : (d : ℕ) + j + 1 < Fintype.card (Fin n × V) := by
            rw [Fintype.card_prod, Fintype.card_fin, hV, Nat.mul_add]
            have := d.isLt; have := j.isLt; omega
          rw [← mul_sum, hl _ h1, mul_zero]
  · rw [localMap_apply, rowVector_inl]
    exact neg_add_cancel _

theorem rowVector_injective {x l : Fin n × V → K} (hx : Function.Injective x) (hl : ∀ i, l i ≠ 0) (b : ℕ) {m : ℕ} (hm : m ≤ Fintype.card (Fin n × V))
    (T : V → V → Prop) (p : V × Bool) {w : Fin m → K} (h : rowVector x l b m T p w = 0) : w = 0 := by
  refine eq_zero_of_evalCoeff hx hm fun g => ?_
  have h1 := congrFun h (Sum.inr g)
  rw [rowVector_inr] at h1
  exact (mul_eq_zero.mp h1).resolve_left (hl g)

/-- **The rank of the form for one tail.** -/
theorem star_rank {x : Fin n × V → K} (hV : Fintype.card V = b + r) (T : V → V → Prop) (hx : Function.Injective x) {l : Fin n × V → K}
    (hl0 : ∀ i, l i ≠ 0) (hl : ∀ k, k + 1 < Fintype.card (Fin n × V) → ∑ i, l i * x i ^ k = 0) {t : Fin s × (V × Bool) → K} {σ ε : ℝ}
    (hS : ∀ W ≤ codeDual x (n * b), ∑ p : V × Bool, (finrank K (W ⊓ LinearMap.ker (localMap x (n * b) (fun p (s : Fin n × V) => twinArc T p s.2) p) :
      Submodule K (Fin (n * b) ⊕ (Fin n × V) → K)) : ℝ) - 2 * r * finrank K W ≤ σ)
    (hgood : GoodFor t (dualRowSpace x b T) (s * (2 * r)) ε) :
    2 * r * s * n * b - s * (σ + ε) ≤ (finrank K ((momSol t (fun _ => ⊤) (fun _ => ⊥) (s * (2 * r))).map
      (pairForm t x l (fun f g => if twinArc T f.2 g.2 then 1 else 0) (s * (2 * r)) (n * r) (n * b))) : ℝ) := by
  set X : Submodule K (Fin s × (V × Bool) → Fin (n * r) → K) := momSol t (fun _ => ⊤) (fun _ => ⊥) (s * (2 * r)) with hX
  set F := pairForm t x l (fun f g => if twinArc T f.2 g.2 then 1 else 0) (s * (2 * r)) (n * r) (n * b) with hF
  have h1 := finrank_inf_ker_add X F
  -- the dimension of the space of all families
  have h2 := sum_finrank_le_momSol_bot (K := K) (E := Fin (n * r) → K) t (fun _ => ⊤) (s * (2 * r)) ⊤
  rw [sum_const, card_univ, inf_idem, finrank_top, finrank_fintype_fun_eq_card, Fintype.card_fin, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_bool, hV, smul_eq_mul, ← hX] at h2
  -- the families on which the form is zero
  let Φ : (Fin s × (V × Bool) → Fin (n * r) → K) →ₗ[K] (Fin s × (V × Bool) → Fin (n * b) ⊕ (Fin n × V) → K) :=
    LinearMap.pi fun f => (rowVector x l b (n * r) T f.2).comp (LinearMap.proj f)
  have hΦ : ∀ w f, Φ w f = rowVector x l b (n * r) T f.2 (w f) := fun _ _ => rfl
  have hcard : n * r ≤ Fintype.card (Fin n × V) := by
    rw [Fintype.card_prod, Fintype.card_fin, hV]; exact Nat.mul_le_mul_left _ (by omega)
  have hinj : Function.Injective Φ := (injective_iff_map_eq_zero Φ).mpr fun w hw => funext fun f =>
    rowVector_injective hx hl0 b hcard T f.2 (congrFun hw f)
  have h3 : (X ⊓ LinearMap.ker F).map Φ ≤ momSol t (fun f => dualRowSpace x b T f.2) (fun _ => ⊥) (s * (2 * r)) := by
    rintro _ ⟨w, ⟨hw, hw0⟩, rfl⟩
    have hw' : ∀ k < s * (2 * r), ∑ f, t f ^ k • w f = 0 := (mem_momSol.mp hw).2
    refine mem_momSol.mpr ⟨fun f => ?_, fun k hk => (Submodule.mem_bot K).mpr (funext fun i => ?_)⟩
    · rw [hΦ]; exact rowVector_mem hV hl T f.2 (w f)
    · rw [Finset.sum_apply]
      rcases i with d | g
      · have h4 := congrFun (congrFun (LinearMap.mem_ker.mp hw0) d) ⟨k, hk⟩
        rw [hF, pairForm_apply] at h4
        calc _ = -∑ g, ∑ f, l g * x g ^ (d : ℕ) * (if twinArc T f.2 g.2 then 1 else 0) * t f ^ k * evalCoeff (x g) (w f) := by
              rw [sum_comm, ← sum_neg_distrib]
              refine sum_congr rfl fun f _ => ?_
              rw [Pi.smul_apply, hΦ, rowVector_inl, smul_eq_mul, mul_neg, mul_sum]
              refine congrArg _ (sum_congr rfl fun g _ => ?_)
              split_ifs <;> ring
          _ = 0 := by rw [h4]; exact neg_zero
      · have h4 := congrArg (evalCoeff (x g)) (hw' k hk)
        rw [map_sum, map_zero] at h4
        calc _ = l g * ∑ f, evalCoeff (x g) (t f ^ k • w f) := by
              rw [mul_sum]
              refine sum_congr rfl fun f _ => ?_
              rw [Pi.smul_apply, hΦ, rowVector_inr, map_smul, smul_eq_mul, smul_eq_mul]; ring
          _ = 0 := by rw [h4, mul_zero]
  have h4 : (finrank K (X ⊓ LinearMap.ker F : Submodule K (Fin s × (V × Bool) → Fin (n * r) → K)) : ℝ) ≤ s * (σ + ε) := by
    rw [(Submodule.equivMapOfInjective Φ hinj (X ⊓ LinearMap.ker F)).finrank_eq]
    obtain ⟨L, hL⟩ := hgood
    have h5 : (finrank K ((X ⊓ LinearMap.ker F).map Φ) : ℝ) ≤ finrank K (momSol t (fun f => dualRowSpace x b T f.2) (fun _ => ⊥) (s * (2 * r))) := by
      exact_mod_cast Submodule.finrank_mono h3
    have h6 := hS (L ⊓ codeDual x (n * b)) inf_le_right
    have h7 : ∀ p : V × Bool, L ⊓ codeDual x (n * b) ⊓ LinearMap.ker (localMap x (n * b) (fun p (s : Fin n × V) => twinArc T p s.2) p) =
        L ⊓ dualRowSpace x b T p := fun p => inf_assoc _ _ _
    rw [sum_congr rfl fun p _ => by rw [h7 p]] at h6
    have h8 : (finrank K (L ⊓ codeDual x (n * b) : Submodule K (Fin (n * b) ⊕ (Fin n × V) → K)) : ℝ) ≤ finrank K L := by
      exact_mod_cast Submodule.finrank_mono inf_le_left
    have h9 : 2 * r * (finrank K (L ⊓ codeDual x (n * b) : Submodule K (Fin (n * b) ⊕ (Fin n × V) → K)) : ℝ) ≤ 2 * r * finrank K L :=
      mul_le_mul_of_nonneg_left h8 (by positivity)
    have h10 : (s : ℝ) * (∑ p, (finrank K (L ⊓ dualRowSpace x b T p : Submodule K (Fin (n * b) ⊕ (Fin n × V) → K)) : ℝ) - 2 * r * finrank K L) ≤ s * σ :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg s)
    push_cast at hL
    linarith
  -- the numbers
  have h5 : ((s * ((b + r) * 2) * (n * r) : ℕ) : ℝ) ≤ ((finrank K X + s * (2 * r) * (n * r) : ℕ) : ℝ) := by exact_mod_cast h2
  have h6 : ((finrank K (X ⊓ LinearMap.ker F : Submodule K (Fin s × (V × Bool) → Fin (n * r) → K)) + finrank K (X.map F) : ℕ) : ℝ) = (finrank K X : ℕ) := by
    exact_mod_cast h1
  push_cast at h5 h6
  nlinarith

end Star

end OddCrossing
