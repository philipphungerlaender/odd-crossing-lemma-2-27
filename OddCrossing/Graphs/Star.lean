module

public import ConjectureD.LocalForm

/-!
The equations at a vertex, for an arbitrary tournament of its edges. The solutions are elements of the radical of the form of the tournament.
-/

@[expose] public section

noncomputable section
open Polynomial Finset ConjectureD
open scoped Classical BigOperators

namespace OddCrossing.Star

variable {K ι : Type} [Field K] [Fintype ι]

/-- **The equations at a vertex.** The polynomials `Z j` have degree at most `a`, and their moments of order at most `a + 1` are zero. The polynomials `Λ t`
of degree at most `a` and the numbers `s i` are arbitrary. If the form of the tournament is nondegenerate, then all `Z j` are zero. -/
theorem local_solution {x : ι → K} (hx : Function.Injective x) {J : ι → ι → K} (hJ : ∀ i j, J i j = 0 ∨ J i j = 1) {a : ℕ}
    (hd : a + 2 ≤ Fintype.card ι) (hrad : radical x (fun i j => J i j = 1) (a + 1) (Fintype.card ι - a - 2) = ⊥) {Z : ι → K[X]}
    (hZ : ∀ j, Low (a + 1) (Z j)) (hm : ∀ c ≤ a + 1, ∑ j, C (x j ^ c) * Z j = 0) {Λ : ℕ → K[X]} (hΛ : ∀ t ≤ a + 1, Low (a + 1) (Λ t)) {s : ι → K}
    (h : ∀ i, ∀ t ≤ a + 1, (Λ t).eval (x i) + ∑ j, (if j ≠ i then J i j * (x j ^ t * (Z j).eval (x i)) else 0) = s i * x i ^ t) :
    ∀ j, Z j = 0 := by
  have h1 : ∀ m : Fin (a + 1), ∃ R : K[X], Low (Fintype.card ι - (a + 1) - 1) R ∧ ∀ j, (Z j).coeff m = nodeWeight x j * R.eval (x j) :=
    fun m => exists_weighted hx (q := a + 1) (by omega) fun c hc => by
      have h2 := congrArg (fun P => P.coeff (m : ℕ)) (hm c hc)
      simpa only [finsetSum_coeff, coeff_C_mul, coeff_zero] using h2
  choose R hR hRZ using h1
  have hn : Fintype.card ι - (a + 1) - 1 = Fintype.card ι - a - 2 := by omega
  rw [hn] at hR
  let P : Fin (a + 1) → Fin (Fintype.card ι - a - 2) → K := fun m b => (R m).coeff b
  have hval : ∀ u j, (Z j).eval u = nodeWeight x j * value P u (x j) := by
    intro u j
    rw [(hZ j).eval_eq, value, mul_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [hRZ m j, (hR m).eval_eq, mul_sum, mul_sum, sum_mul]
    exact sum_congr rfl fun b _ => by simp only [P]; ring
  have hP : P ∈ radical x (fun i j => J i j = 1) (a + 1) (Fintype.card ι - a - 2) := by
    refine mem_radical _ _ _ fun t ht b hb => ?_
    have h3 : ∀ i, (∑ j, if i ≠ j ∧ J i j = 1 then nodeWeight x i * nodeWeight x j * (x i - x j) * value P (x i) (x j) * (x j ^ t * x i ^ b) else 0) =
        nodeWeight x i * (X ^ b * (Λ (t + 1) - X * Λ t)).eval (x i) := by
      intro i
      have h4 := h i t (by omega)
      have h5 := h i (t + 1) (by omega)
      have h6 : (∑ j, if i ≠ j ∧ J i j = 1 then nodeWeight x i * nodeWeight x j * (x i - x j) * value P (x i) (x j) * (x j ^ t * x i ^ b) else 0) =
          nodeWeight x i * x i ^ b * (x i * ∑ j, (if j ≠ i then J i j * (x j ^ t * (Z j).eval (x i)) else 0) -
            ∑ j, (if j ≠ i then J i j * (x j ^ (t + 1) * (Z j).eval (x i)) else 0)) := by
        rw [mul_sum, ← sum_sub_distrib, mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [hval]
        by_cases hij : j = i
        · subst hij; simp
        · rcases hJ i j with h7 | h7
          · simp [hij, h7]
          · rw [ite_eq_left ⟨Ne.symm hij, h7⟩, ite_eq_left hij, ite_eq_left hij, h7]; ring
      rw [h6, eval_mul, eval_pow, eval_X, eval_sub, eval_mul, eval_X]
      linear_combination nodeWeight x i * x i ^ b * (x i * h4 - h5)
    rw [sum_congr rfl fun i _ => h3 i]
    have h4 : Low (b + (a + 2)) (X ^ b * (Λ (t + 1) - X * Λ t)) := by
      intro m hm'
      rw [coeff_X_pow_mul']
      split_ifs
      · exact ((hΛ (t + 1) (by omega)).mono (by omega) |>.sub (hΛ t (by omega)).X_mul) _ (by omega)
      · rfl
    have h5 := sum_weight hx (h4.mono (by omega))
    exact h5.trans (h4 _ (by omega))
  rw [hrad, Submodule.mem_bot] at hP
  intro j
  ext m
  rw [coeff_zero]
  by_cases hm' : m < a + 1
  · have h2 := hRZ ⟨m, hm'⟩ j
    have h3 : R ⟨m, hm'⟩ = 0 := by
      ext b
      rw [coeff_zero]
      by_cases hb : b < Fintype.card ι - a - 2
      · exact congrFun (congrFun hP ⟨m, hm'⟩) ⟨b, hb⟩
      · exact hR _ _ (by omega)
    rw [h3, eval_zero, mul_zero] at h2
    exact h2
  · exact hZ j m (by omega)

end OddCrossing.Star
