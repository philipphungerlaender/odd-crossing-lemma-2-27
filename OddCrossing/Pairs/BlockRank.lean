import OddCrossing.LinearAlgebra
import OddCrossing.Pairs.Weights
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! **An inequality for the ranks of the blocks of a matrix.** Let `M` be a matrix with blocks `M i j`. Then the sum of the ranks of all blocks,
times the rank of `M`, is at least the square of the sum of the ranks of the blocks `M i i`. Here the matrix is given by subspaces `A i` of a space
`Z` and linear maps `Q j` on `Z`; the rank of the block `i j` is the dimension of the image of `A i` under `Q j`, and the rank of the matrix is at
most the dimension of `Z`. First we prove a linear inequality. A random choice of blocks gives the inequality up to a factor. Then we apply this to
tensor powers. -/

set_option linter.unusedSectionVars false

noncomputable section
open Finset Module
open scoped Classical BigOperators TensorProduct

namespace OddCrossing

section Weak

variable {K Z ι : Type} [Field K] [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z] {Y : ι → Type} [∀ j, AddCommGroup (Y j)]
  [∀ j, Module K (Y j)]

/-- The rank of the block `i j`. -/
def blockRank (A : ι → Submodule K Z) (Q : ∀ j, Z →ₗ[K] Y j) (i j : ι) : ℕ := finrank K ((A i).map (Q j))

/-- The inequality for the blocks below the diagonal. -/
theorem sum_blockRank_self_le_lt : ∀ (n : ℕ) (Y : Fin n → Type) [∀ j, AddCommGroup (Y j)] [∀ j, Module K (Y j)] (A : Fin n → Submodule K Z)
    (Q : ∀ j, Z →ₗ[K] Y j) (W : Submodule K Z), (∀ i, A i ≤ W) →
      ∑ i, blockRank A Q i i ≤ finrank K W + ∑ i, ∑ j, if j < i then blockRank A Q i j else 0 := by
  intro n
  induction n with
  | zero => intro Y _ _ A Q W hA; simp
  | succ n ih =>
    intro Y _ _ A Q W hA
    -- we pass to the vectors on which the first map is zero
    have h1 := ih (fun j => Y j.succ) (fun i => A i.succ ⊓ LinearMap.ker (Q 0)) (fun j => Q j.succ) (W ⊓ LinearMap.ker (Q 0))
      fun i => inf_le_inf_right _ (hA _)
    have h2 := finrank_inf_ker_add W (Q 0)
    have h3 : blockRank A Q 0 0 ≤ finrank K (W.map (Q 0)) := Submodule.finrank_mono (Submodule.map_mono (hA 0))
    have h4 : ∀ i : Fin n, blockRank A Q i.succ i.succ ≤
        blockRank (fun i : Fin n => A i.succ ⊓ LinearMap.ker (Q 0)) (fun j => Q j.succ) i i + blockRank A Q i.succ 0 := by
      intro i
      have h5 := finrank_inf_ker_add (A i.succ) (Q 0)
      have h6 := finrank_inf_ker_add (A i.succ) (Q i.succ)
      have h7 := finrank_inf_ker_add (A i.succ ⊓ LinearMap.ker (Q 0)) (Q i.succ)
      have h8 : finrank K (A i.succ ⊓ LinearMap.ker (Q 0) ⊓ LinearMap.ker (Q i.succ) : Submodule K Z) ≤
          finrank K (A i.succ ⊓ LinearMap.ker (Q i.succ) : Submodule K Z) := Submodule.finrank_mono (inf_le_inf_right _ inf_le_left)
      unfold blockRank
      beta_reduce
      omega
    have h5 : (∑ i : Fin n, ∑ j : Fin n, if j < i then blockRank (fun i : Fin n => A i.succ ⊓ LinearMap.ker (Q 0)) (fun j => Q j.succ) i j else 0) ≤
        ∑ i : Fin n, ∑ j : Fin n, if j < i then blockRank A Q i.succ j.succ else 0 :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => by
        split_ifs
        · exact Submodule.finrank_mono (Submodule.map_mono inf_le_left)
        · exact le_rfl
    have h6 := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin n))) => h4 i
    rw [sum_add_distrib] at h6
    have h7 : (∑ i, ∑ j, if j < i then blockRank A Q i j else 0) =
        ∑ i : Fin n, blockRank A Q i.succ 0 + ∑ i : Fin n, ∑ j : Fin n, if j < i then blockRank A Q i.succ j.succ else 0 := by
      rw [Fin.sum_univ_succ, ← sum_add_distrib]
      simp only [Fin.not_lt_zero, ite_false, sum_const_zero, zero_add]
      refine sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_succ, ite_eq_left (Fin.succ_pos i)]
      simp only [Fin.succ_lt_succ_iff]
    rw [Fin.sum_univ_succ, h7]
    omega

variable [Fintype ι]

/-- **The first inequality**: twice the sum of the ranks of the blocks on the diagonal is at most twice the rank of the matrix, plus the sum of the
ranks of the other blocks. -/
theorem two_mul_sum_blockRank_self_le [DecidableEq ι] (A : ι → Submodule K Z) (Q : ∀ j, Z →ₗ[K] Y j) :
    2 * ∑ i, blockRank A Q i i ≤ 2 * finrank K Z + ∑ i, ∑ j ∈ univ.erase i, blockRank A Q i j := by
  -- every order of the indices gives an inequality
  have h1 : ∀ e : ι ≃ Fin (Fintype.card ι), ∑ i, blockRank A Q i i ≤ finrank K Z + ∑ i, ∑ j, if e j < e i then blockRank A Q i j else 0 := by
    intro e
    have h2 := sum_blockRank_self_le_lt _ (fun j => Y (e.symm j)) (fun i => A (e.symm i)) (fun j => Q (e.symm j)) ⊤ fun _ => le_top
    rw [finrank_top] at h2
    refine (le_of_eq ?_).trans (h2.trans (le_of_eq (congrArg _ ?_)))
    · exact (e.symm.sum_comp fun i => blockRank A Q i i).symm
    · rw [← e.symm.sum_comp]
      refine sum_congr rfl fun i _ => ?_
      rw [← e.symm.sum_comp]
      refine sum_congr rfl fun j _ => ?_
      rw [e.apply_symm_apply, e.apply_symm_apply]
      rfl
  -- we add the inequalities for an order and for the reversed order
  have h2 := h1 (Fintype.equivFin ι)
  have h3 := h1 ((Fintype.equivFin ι).trans Fin.revPerm)
  have h4 : ∑ i, ∑ j ∈ univ.erase i, blockRank A Q i j =
      (∑ i, ∑ j, if Fintype.equivFin ι j < Fintype.equivFin ι i then blockRank A Q i j else 0) +
        ∑ i, ∑ j, if ((Fintype.equivFin ι).trans Fin.revPerm) j < ((Fintype.equivFin ι).trans Fin.revPerm) i then blockRank A Q i j else 0 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib, ← filter_ne' univ i, sum_filter]
    refine sum_congr rfl fun j _ => ?_
    simp only [Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_lt_rev]
    rcases lt_trichotomy (Fintype.equivFin ι j) (Fintype.equivFin ι i) with h | h | h
    · have h5 : j ≠ i := fun h' => by rw [h'] at h; exact lt_irrefl _ h
      simp [h, h5, h.not_gt]
    · obtain rfl := (Fintype.equivFin ι).injective h
      simp
    · have h5 : j ≠ i := fun h' => by rw [h'] at h; exact lt_irrefl _ h
      simp [h, h5, h.not_gt]
  omega

variable [∀ j, FiniteDimensional K (Y j)]

/-- The choice of the probability. -/
theorem weak_arith {u c R : ℝ} (hu : 0 ≤ u) (hc : u ≤ c) (hR : 0 ≤ R) (h : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → x * u ≤ R + x ^ 2 * c) :
    u ^ 2 ≤ 4 * (c * R) := by
  rcases hu.eq_or_lt with h0 | h0
  · rw [← h0]
    have h1 := mul_nonneg (hu.trans hc) hR
    linarith
  have hc0 : 0 < c := h0.trans_le hc
  obtain ⟨x, hx⟩ : ∃ x, x = u / (2 * c) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hx1 : x ≤ 1 := by rw [hx, div_le_one (by positivity)]; linarith
  have h5 : x * (2 * c) = u := by rw [hx]; field_simp
  have h6 := h x hx0 hx1
  have h7 : x * u = 2 * (x ^ 2 * c) := by rw [← h5]; ring
  have h8 : x * u ≤ 2 * R := by linarith
  calc u ^ 2 = 2 * c * (x * u) := by rw [← h5]; ring
    _ ≤ 2 * c * (2 * R) := mul_le_mul_of_nonneg_left h8 (by linarith)
    _ = _ := by ring

/-- The inequality for every set of blocks. -/
theorem sum_blockRank_self_le_of_mem (A : ι → Submodule K Z) (Q : ∀ j, Z →ₗ[K] Y j) (S : Finset ι) :
    ∑ i ∈ S, blockRank A Q i i ≤ finrank K Z + ∑ i ∈ S, ∑ j ∈ S.erase i, blockRank A Q i j := by
  have h4 := two_mul_sum_blockRank_self_le (fun i : S => A i.val) fun j : S => Q j.val
  have h5 : ∀ i : S, ∑ j ∈ univ.erase i, blockRank (fun i : S => A i.val) (fun j : S => Q j.val) i j = ∑ j ∈ S.erase i.val, blockRank A Q i.val j := by
    intro i
    refine sum_bij (fun j _ => j.val) (fun j hj => mem_erase.mpr ⟨fun h => (mem_erase.mp hj).1 (Subtype.ext h), j.property⟩)
      (fun j _ j' _ h => Subtype.ext h) (fun j hj => ⟨⟨j, (mem_erase.mp hj).2⟩, mem_erase.mpr ⟨fun h => (mem_erase.mp hj).1 (congrArg Subtype.val h),
        mem_univ _⟩, rfl⟩) fun _ _ => rfl
  rw [sum_congr rfl fun i _ => h5 i, sum_coe_sort S fun i => ∑ j ∈ S.erase i, blockRank A Q i j] at h4
  have h6 : ∑ i : S, blockRank (fun i : S => A i.val) (fun j : S => Q j.val) i i = ∑ i ∈ S, blockRank A Q i i :=
    sum_coe_sort S fun i => blockRank A Q i i
  rw [h6] at h4
  omega

/-- The inequality up to the factor four. -/
theorem sq_sum_blockRank_le_four (A : ι → Submodule K Z) (Q : ∀ j, Z →ₗ[K] Y j) :
    (∑ i, (blockRank A Q i i : ℝ)) ^ 2 ≤ 4 * ((∑ i, ∑ j, (blockRank A Q i j : ℝ)) * finrank K Z) := by
  have h1 : ∑ i, ∑ j, (blockRank A Q i j : ℝ) = ∑ i, (blockRank A Q i i : ℝ) + ∑ i, ∑ j ∈ univ.erase i, (blockRank A Q i j : ℝ) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => (add_sum_erase univ (fun j => (blockRank A Q i j : ℝ)) (mem_univ i)).symm
  have h2 : (0 : ℝ) ≤ ∑ i, ∑ j ∈ univ.erase i, (blockRank A Q i j : ℝ) := sum_nonneg fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hu0 : (0 : ℝ) ≤ ∑ i, (blockRank A Q i i : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine weak_arith hu0 (by rw [h1]; linarith) (Nat.cast_nonneg _) fun x hx0 hx1 => ?_
  -- a random set of blocks
  have h3 : ∀ S : Finset ι, ∑ i ∈ S, (blockRank A Q i i : ℝ) ≤ finrank K Z + ∑ i ∈ S, ∑ j ∈ S.erase i, (blockRank A Q i j : ℝ) := fun S => by
    exact_mod_cast sum_blockRank_self_le_of_mem A Q S
  have h4 := sum_le_sum (s := univ) fun S _ => mul_le_mul_of_nonneg_left (h3 S) (wt_nonneg hx0 (sub_nonneg.mpr hx1) S)
  have hx2 : x + (1 - x) = 1 := by ring
  simp only [mul_add, sum_add_distrib] at h4
  rw [sum_wt_sum hx2, sum_wt_sum_sum hx2, ← sum_mul, sum_wt_one hx2, one_mul] at h4
  rw [h1, mul_add]
  have h5 : 0 ≤ x ^ 2 * ∑ i, (blockRank A Q i i : ℝ) := mul_nonneg (sq_nonneg x) hu0
  linarith

end Weak

section Strong

variable {K : Type} [Field K]

/-- The dimension of the tensor product of two subspaces. -/
theorem finrank_map₂_mk {Z Z' : Type} [AddCommGroup Z] [Module K Z] [AddCommGroup Z'] [Module K Z'] (p : Submodule K Z) (q : Submodule K Z') :
    finrank K (Submodule.map₂ (TensorProduct.mk K Z Z') p q) = finrank K p * finrank K q := by
  rw [← TensorProduct.range_mapIncl, LinearMap.finrank_range_of_inj (Module.Flat.tensorProduct_mapIncl_injective_of_right p q),
    finrank_tensorProduct]

theorem map_map₂_mk {Z Z' W W' : Type} [AddCommGroup Z] [Module K Z] [AddCommGroup Z'] [Module K Z'] [AddCommGroup W] [Module K W]
    [AddCommGroup W'] [Module K W'] (f : Z →ₗ[K] W) (g : Z' →ₗ[K] W') (p : Submodule K Z) (q : Submodule K Z') :
    (Submodule.map₂ (TensorProduct.mk K Z Z') p q).map (TensorProduct.map f g) = Submodule.map₂ (TensorProduct.mk K W W') (p.map f) (q.map g) := by
  rw [Submodule.map₂_map_map, Submodule.map_map₂]
  rfl

/-- The inequality with the factor four for the power `2 ^ k` of both sides. -/
theorem pow_sum_blockRank_le (k : ℕ) : ∀ (ι Z : Type) [Fintype ι] [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z] (Y : ι → Type)
    [∀ j, AddCommGroup (Y j)] [∀ j, Module K (Y j)] [∀ j, FiniteDimensional K (Y j)] (A : ι → Submodule K Z) (Q : ∀ j, Z →ₗ[K] Y j),
    ((∑ i, (blockRank A Q i i : ℝ)) ^ 2) ^ 2 ^ k ≤ 4 * ((∑ i, ∑ j, (blockRank A Q i j : ℝ)) * finrank K Z) ^ 2 ^ k := by
  induction k with
  | zero =>
    intro ι Z _ _ _ _ Y _ _ _ A Q
    rw [pow_zero, pow_one, pow_one]
    exact sq_sum_blockRank_le_four A Q
  | succ k ih =>
    intro ι Z _ _ _ _ Y _ _ _ A Q
    let A' : ι × ι → Submodule K (Z ⊗[K] Z) := fun p => Submodule.map₂ (TensorProduct.mk K Z Z) (A p.1) (A p.2)
    let Q' : ∀ p : ι × ι, Z ⊗[K] Z →ₗ[K] Y p.1 ⊗[K] Y p.2 := fun p => TensorProduct.map (Q p.1) (Q p.2)
    have h1 : ∀ p q, blockRank A' Q' p q = blockRank A Q p.1 q.1 * blockRank A Q p.2 q.2 := fun p q => by
      unfold blockRank
      rw [map_map₂_mk, finrank_map₂_mk]
    have h2 := ih (ι × ι) (Z ⊗[K] Z) (fun p => Y p.1 ⊗[K] Y p.2) A' Q'
    have h3 : ∑ p, (blockRank A' Q' p p : ℝ) = (∑ i, (blockRank A Q i i : ℝ)) ^ 2 := by
      rw [sq, sum_mul_sum, Fintype.sum_prod_type]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [h1]; push_cast; rfl
    have h4 : ∑ p, ∑ q, (blockRank A' Q' p q : ℝ) = (∑ i, ∑ j, (blockRank A Q i j : ℝ)) ^ 2 := by
      rw [sq, sum_mul_sum, Fintype.sum_prod_type]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [sum_mul_sum, Fintype.sum_prod_type]
      exact sum_congr rfl fun i' _ => sum_congr rfl fun j' _ => by rw [h1]; push_cast; rfl
    rw [h3, h4, finrank_tensorProduct] at h2
    rw [pow_succ' 2 k, pow_mul, pow_mul, mul_pow]
    push_cast at h2
    rwa [← sq] at h2

/-- If the powers satisfy an inequality up to a constant factor, then the numbers satisfy the inequality. -/
theorem le_of_pow_le {a b C : ℝ} (hb : 0 ≤ b) (h : ∀ k : ℕ, a ^ 2 ^ k ≤ C * b ^ 2 ^ k) : a ≤ b := by
  by_contra h1
  rw [not_le] at h1
  rcases hb.eq_or_lt with h0 | h0
  · have h2 := h 0
    rw [← h0] at h1 h2
    simp at h2
    linarith
  have h2 : 1 < a / b := (one_lt_div h0).mpr h1
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt C h2
  have h3 : (a / b) ^ k ≤ (a / b) ^ 2 ^ k := pow_le_pow_right₀ h2.le Nat.lt_two_pow_self.le
  have h4 : (a / b) ^ 2 ^ k ≤ C := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    exact h k
  linarith

/-- **The inequality for the ranks of the blocks**: the square of the sum of the ranks of the blocks `i i` is at most the sum of the ranks of all
blocks, times the dimension of the space. -/
theorem sq_sum_blockRank_le {ι Z : Type} [Fintype ι] [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z] {Y : ι → Type}
    [∀ j, AddCommGroup (Y j)] [∀ j, Module K (Y j)] [∀ j, FiniteDimensional K (Y j)] (A : ι → Submodule K Z) (Q : ∀ j, Z →ₗ[K] Y j) :
    (∑ i, (blockRank A Q i i : ℝ)) ^ 2 ≤ (∑ i, ∑ j, (blockRank A Q i j : ℝ)) * finrank K Z :=
  le_of_pow_le (mul_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _) (Nat.cast_nonneg _))
    fun k => pow_sum_blockRank_le k ι Z Y A Q

/-- **The factors in the linear form of the inequality.** These are the numbers `2 * t - 1` and `t ^ 2` for `t ≥ 1 / 2`. The numbers `2` and `2` are
also possible. -/
def RankFactors (α β : ℝ) : Prop := (∃ t : ℝ, 1 / 2 ≤ t ∧ α = 2 * t - 1 ∧ β = t ^ 2) ∨ (α = 2 ∧ β = 2)

theorem RankFactors.nonneg {α β : ℝ} (h : RankFactors α β) : 0 ≤ α := by
  rcases h with ⟨t, h1, h2, -⟩ | ⟨h1, -⟩ <;> linarith

/-- **The linear form of the inequality**: for every lower bound `u` for the sum of the ranks of the blocks `i i`, the sum of the ranks of the other
blocks is at least `α * u - β * dim Z`. -/
theorem le_sum_blockRank_ne {ι Z : Type} [Fintype ι] [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z] {Y : ι → Type}
    [∀ j, AddCommGroup (Y j)] [∀ j, Module K (Y j)] [∀ j, FiniteDimensional K (Y j)] (A : ι → Submodule K Z) (Q : ∀ j, Z →ₗ[K] Y j) {α β u : ℝ}
    (hα : RankFactors α β) (hu : u ≤ ∑ i, (blockRank A Q i i : ℝ)) :
    α * u - β * finrank K Z ≤ ∑ i, ∑ j ∈ univ.erase i, (blockRank A Q i j : ℝ) := by
  have h5 : α * u ≤ α * ∑ i, (blockRank A Q i i : ℝ) := mul_le_mul_of_nonneg_left hu hα.nonneg
  rcases hα with ⟨t, ht, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h1 := sq_sum_blockRank_le A Q
    have h2 : ∑ i, ∑ j, (blockRank A Q i j : ℝ) = ∑ i, (blockRank A Q i i : ℝ) + ∑ i, ∑ j ∈ univ.erase i, (blockRank A Q i j : ℝ) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => (add_sum_erase univ (fun j => (blockRank A Q i j : ℝ)) (mem_univ i)).symm
    have h3 : (0 : ℝ) ≤ ∑ i, ∑ j ∈ univ.erase i, (blockRank A Q i j : ℝ) := sum_nonneg fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hR : (0 : ℝ) ≤ finrank K Z := Nat.cast_nonneg _
    have h4 : (0 : ℝ) ≤ ∑ i, (blockRank A Q i i : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
    rw [h2] at h1
    generalize (∑ i, (blockRank A Q i i : ℝ)) = v at *
    generalize (∑ i, ∑ j ∈ univ.erase i, (blockRank A Q i j : ℝ)) = w at *
    generalize (finrank K Z : ℝ) = R at *
    rcases hR.eq_or_lt with h6 | h6
    · rw [← h6] at h1 ⊢
      have h7 : v = 0 := by nlinarith [sq_nonneg v]
      rw [h7] at h5
      linarith
    · have h7 : 0 ≤ (v - t * R) ^ 2 := sq_nonneg _
      have h8 : R * ((2 * t - 1) * v - t ^ 2 * R) ≤ R * w := by nlinarith
      have h9 := le_of_mul_le_mul_left h8 h6
      linarith
  · have h1 : 2 * ∑ i, (blockRank A Q i i : ℝ) ≤ 2 * finrank K Z + ∑ i, ∑ j ∈ univ.erase i, (blockRank A Q i j : ℝ) := by
      exact_mod_cast two_mul_sum_blockRank_self_le A Q
    linarith

/-- **The same inequality with a smaller dimension.** If the subspaces `A i` are contained in `Z₀` and all maps `Q j` are zero on `Z₁ ≤ Z₀`, then the
dimension of the space can be replaced by the difference of the dimensions of `Z₀` and `Z₁`. -/
theorem le_sum_blockRank_ne_of_le {ι Z : Type} [Fintype ι] [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z] {Y : ι → Type}
    [∀ j, AddCommGroup (Y j)] [∀ j, Module K (Y j)] [∀ j, FiniteDimensional K (Y j)] {A : ι → Submodule K Z} {Q : ∀ j, Z →ₗ[K] Y j}
    {Z₀ Z₁ : Submodule K Z} (h₀ : ∀ i, A i ≤ Z₀) (h₁ : ∀ j, Z₁ ≤ LinearMap.ker (Q j)) (h₁₀ : Z₁ ≤ Z₀) {α β u : ℝ}
    (hα : RankFactors α β) (hu : u ≤ ∑ i, (blockRank A Q i i : ℝ)) :
    α * u - β * ((finrank K Z₀ : ℝ) - finrank K Z₁) ≤ ∑ i, ∑ j ∈ univ.erase i, (blockRank A Q i j : ℝ) := by
  let W : Submodule K (Z ⧸ Z₁) := Z₀.map Z₁.mkQ
  let A' : ι → Submodule K W := fun i => ((A i).map Z₁.mkQ).comap W.subtype
  let Q' : ∀ j, W →ₗ[K] Y j := fun j => (Z₁.liftQ (Q j) (h₁ j)).comp W.subtype
  have h2 : ∀ i j, blockRank A' Q' i j = blockRank A Q i j := by
    intro i j
    unfold blockRank
    have h3 : (A' i).map W.subtype = (A i).map Z₁.mkQ := by
      rw [Submodule.map_comap_subtype]
      exact inf_eq_right.mpr (Submodule.map_mono (h₀ i))
    rw [Submodule.map_comp, h3, ← Submodule.map_comp, Submodule.liftQ_mkQ]
  have h3 : (finrank K W : ℝ) = finrank K Z₀ - finrank K Z₁ := by
    have h4 := finrank_inf_ker_add Z₀ Z₁.mkQ
    rw [Submodule.ker_mkQ, inf_eq_right.mpr h₁₀] at h4
    rw [← h4]; push_cast; ring
  have h4 := le_sum_blockRank_ne A' Q' hα (u := u) (hu.trans (le_of_eq (sum_congr rfl fun i _ => by rw [h2])))
  rw [h3] at h4
  exact h4.trans (le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [h2]))

end Strong

end OddCrossing
