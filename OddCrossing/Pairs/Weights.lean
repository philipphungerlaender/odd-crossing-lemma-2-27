import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Random subsets of a finite set: every element is chosen independently with the same probability. -/

set_option linter.unusedSectionVars false

noncomputable section
open Finset
open scoped Classical BigOperators

namespace OddCrossing

section Weights

variable {V : Type} [Fintype V]

/-- The probability of the set `S` if every vertex is chosen independently with probability `α`. -/
def wt (α β : ℝ) (S : Finset V) : ℝ := α ^ #S * β ^ #(Sᶜ)

theorem wt_nonneg {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (S : Finset V) : 0 ≤ wt α β S := by unfold wt; positivity

/-- The probability that `P` is contained in the set and `Q` is disjoint to it. -/
theorem sum_wt {α β : ℝ} (h : α + β = 1) (P Q : Finset V) (hPQ : Disjoint P Q) :
    ∑ S : Finset V, (if P ⊆ S ∧ Disjoint Q S then wt α β S else 0) = α ^ #P * β ^ #Q := by
  have h1 := prod_add (fun i => if i ∈ Q then 0 else α) (fun i => if i ∈ P then 0 else β) (univ : Finset V)
  have h2 : ∀ i, ((if i ∈ Q then 0 else α) + if i ∈ P then 0 else β) =
      (if i ∈ P then α else 1) * if i ∈ Q then β else 1 := by
    intro i
    by_cases hP : i ∈ P
    · have hQ : i ∉ Q := disjoint_left.mp hPQ hP
      simp [hP, hQ]
    · by_cases hQ : i ∈ Q <;> simp [hP, hQ, h]
  rw [prod_congr rfl fun i _ => h2 i, prod_mul_distrib, prod_ite_mem, prod_ite_mem, univ_inter, univ_inter, prod_const,
    prod_const, powerset_univ] at h1
  rw [h1]
  apply sum_congr rfl; intro S _
  split_ifs with hS
  · have e1 : ∏ i ∈ S, (if i ∈ Q then 0 else α) = α ^ #S := by
      rw [prod_congr rfl fun i hi => ite_eq_right (disjoint_right.mp hS.2 hi), prod_const]
    have e2 : ∏ i ∈ univ \ S, (if i ∈ P then 0 else β) = β ^ #(Sᶜ) := by
      rw [← compl_eq_univ_sdiff, prod_congr rfl fun i hi => ite_eq_right fun h' => mem_compl.mp hi (hS.1 h'), prod_const]
    rw [e1, e2]; rfl
  · symm
    rcases not_and_or.mp hS with h3 | h3
    · obtain ⟨i, hi, hi'⟩ := not_subset.mp h3
      apply mul_eq_zero_of_right
      exact prod_eq_zero (mem_sdiff.mpr ⟨mem_univ i, hi'⟩) (ite_eq_left hi)
    · obtain ⟨i, hi, hi'⟩ := not_disjoint_iff.mp h3
      apply mul_eq_zero_of_left
      exact prod_eq_zero hi' (ite_eq_left hi)

theorem sum_wt_one {α β : ℝ} (h : α + β = 1) : ∑ S : Finset V, wt α β S = 1 := by
  simpa using sum_wt h (∅ : Finset V) ∅ (disjoint_empty_left _)

/-- The expected value of a sum over the chosen elements. -/
theorem sum_wt_sum {α β : ℝ} (h : α + β = 1) (f : V → ℝ) : ∑ S : Finset V, wt α β S * ∑ i ∈ S, f i = α * ∑ i, f i := by
  have h1 : ∀ S : Finset V, wt α β S * ∑ i ∈ S, f i = ∑ i, f i * if ({i} : Finset V) ⊆ S ∧ Disjoint ∅ S then wt α β S else 0 := by
    intro S
    simp only [singleton_subset_iff, disjoint_empty_left, and_true]
    rw [mul_sum, ← sum_subset (subset_univ S) fun i _ hi => by rw [ite_eq_right hi, mul_zero]]
    exact sum_congr rfl fun i hi => by rw [ite_eq_left hi, mul_comm]
  rw [sum_congr rfl fun S _ => h1 S, sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum, sum_wt h {i} ∅ (disjoint_empty_right _), card_singleton, card_empty, pow_one, pow_zero, mul_one, mul_comm]

/-- The expected value of a sum over the pairs of different chosen elements. -/
theorem sum_wt_sum_sum {α β : ℝ} (h : α + β = 1) (f : V → V → ℝ) :
    ∑ S : Finset V, wt α β S * ∑ i ∈ S, ∑ j ∈ S.erase i, f i j = α ^ 2 * ∑ i, ∑ j ∈ univ.erase i, f i j := by
  have h1 : ∀ S : Finset V, wt α β S * ∑ i ∈ S, ∑ j ∈ S.erase i, f i j =
      ∑ i, ∑ j ∈ univ.erase i, f i j * if ({i, j} : Finset V) ⊆ S ∧ Disjoint ∅ S then wt α β S else 0 := by
    intro S
    simp only [insert_subset_iff, singleton_subset_iff, disjoint_empty_left, and_true]
    rw [mul_sum, ← sum_subset (subset_univ S) fun i _ hi => sum_eq_zero fun j _ => by rw [ite_eq_right fun h' => hi h'.1, mul_zero]]
    refine sum_congr rfl fun i hi => ?_
    rw [mul_sum, ← sum_subset (erase_subset_erase i (subset_univ S)) fun j hj hj' => by
      rw [ite_eq_right fun h' => hj' (mem_erase.mpr ⟨(mem_erase.mp hj).1, h'.2⟩), mul_zero]]
    exact sum_congr rfl fun j hj => by rw [ite_eq_left ⟨hi, (mem_erase.mp hj).2⟩, mul_comm]
  rw [sum_congr rfl fun S _ => h1 S, sum_comm, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [← mul_sum, sum_wt h {i, j} ∅ (disjoint_empty_right _), card_pair (mem_erase.mp hj).1.symm, card_empty, pow_zero, mul_one, mul_comm]

omit [Fintype V] in
theorem card_mem (S : Finset V) : Fintype.card {v // v ∈ S} = #S := Fintype.card_coe S

theorem card_notMem (S : Finset V) : Fintype.card {v // v ∉ S} = #(Sᶜ) := by
  rw [Fintype.card_subtype]; congr 1; ext v; simp

end Weights

end OddCrossing
