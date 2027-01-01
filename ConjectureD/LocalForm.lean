module

public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Two
public import ConjectureD.Defs
public import ConjectureD.Polynomials

/-!
The form of a tournament for arbitrary different numbers `x i` in the place of the variables (`localForm`), and the polynomials that are orthogonal to all polynomials
with the same bounds for the degrees (`radical`). For the proof we use a more general form that has a weight for every pair of nodes (`pairForm`).
-/

@[expose] public section

noncomputable section
open Polynomial Finset
open scoped Classical BigOperators

namespace ConjectureD

/-! ### Nodes and weights -/

instance (V : Type) : CharP (RatFun V) 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) (RatFun V)).injective 2

theorem var_injective {V : Type} : Function.Injective (var : V → RatFun V) :=
  (IsFractionRing.injective (MvPolynomial V (ZMod 2)) (RatFun V)).comp MvPolynomial.X_injective

section Interpolation

variable {K ι : Type*} [Field K] [Fintype ι]

theorem weight_ne_zero {x : ι → K} (hx : Function.Injective x) (i : ι) : (∏ j ∈ univ.erase i, (x i - x j))⁻¹ ≠ 0 :=
  inv_ne_zero (prod_ne_zero_iff.mpr fun _ hj => sub_ne_zero.mpr (hx.ne (mem_erase.mp hj).1.symm))

/-- The sum of the weighted values of a polynomial of degree less than `d` is its coefficient at `d - 1`. -/
theorem sum_weight {x : ι → K} (hx : Function.Injective x) {P : K[X]} (hP : Low (Fintype.card ι) P) :
    ∑ i, (∏ j ∈ univ.erase i, (x i - x j))⁻¹ * P.eval (x i) = P.coeff (Fintype.card ι - 1) := by
  have h := Lagrange.coeff_eq_sum (s := (univ : Finset ι)) (v := x) hx.injOn (P := P) (by
    rw [card_univ]; exact hP.degree_lt)
  rw [card_univ] at h
  rw [h]
  apply sum_congr rfl; intro i _
  rw [div_eq_mul_inv, mul_comm]

/-- Vectors with vanishing moments are weighted values of polynomials of small degree. -/
theorem exists_weighted {x : ι → K} (hx : Function.Injective x) {q : ℕ} (hq : q + 1 ≤ Fintype.card ι) {w : ι → K}
    (hw : ∀ c ≤ q, ∑ i, x i ^ c * w i = 0) : ∃ P : K[X], Low (Fintype.card ι - q - 1) P ∧
      ∀ i, w i = (∏ j ∈ univ.erase i, (x i - x j))⁻¹ * P.eval (x i) := by
  have h0 : ∀ i, (∏ j ∈ univ.erase i, (x i - x j))⁻¹ ≠ 0 := weight_ne_zero hx
  let P : K[X] := Lagrange.interpolate univ x fun i => w i / (∏ j ∈ univ.erase i, (x i - x j))⁻¹
  have hP : ∀ i, w i = (∏ j ∈ univ.erase i, (x i - x j))⁻¹ * P.eval (x i) := by
    intro i
    rw [Lagrange.eval_interpolate_at_node _ hx.injOn (mem_univ i), mul_div_cancel₀ _ (h0 i)]
  have hd : Low (Fintype.card ι) P := by
    have := Lagrange.degree_interpolate_lt (s := (univ : Finset ι)) (v := x)
      (fun i => w i / (∏ j ∈ univ.erase i, (x i - x j))⁻¹) hx.injOn
    rw [card_univ] at this
    exact (degree_lt_iff_coeff_zero P _).mp this
  have key : ∀ c ≤ q + 1, Low (Fintype.card ι - c) P := by
    intro c
    induction c with
    | zero => intro _; exact hd
    | succ c ih =>
      intro hc
      have h1 := ih (by omega)
      intro m hm
      rcases Nat.lt_or_ge m (Fintype.card ι - c) with h2 | h2
      · have h3 : Low (Fintype.card ι) (X ^ c * P) := by
          intro m' hm'
          rw [coeff_X_pow_mul']
          split_ifs
          · exact h1 _ (by omega)
          · rfl
        have h4 := sum_weight hx h3
        have h5 : ∑ i, (∏ j ∈ univ.erase i, (x i - x j))⁻¹ * (X ^ c * P).eval (x i) = 0 := by
          rw [← hw c (by omega)]
          apply sum_congr rfl; intro i _
          rw [hP i, eval_mul, eval_pow, eval_X]; ring
        rw [h5, coeff_X_pow_mul', ite_eq_left (by omega)] at h4
        rw [show m = Fintype.card ι - 1 - c by omega]
        exact h4.symm
      · exact h1 m h2
  exact ⟨P, by have := key (q + 1) le_rfl; rwa [← Nat.sub_sub] at this, hP⟩

end Interpolation

/-! ### The form and its radical -/

variable {K ι : Type} [Field K] [Fintype ι]

/-- The weight `1 / ∏ (x i - x j)` of a node, where `j` runs through all indices different from `i`. -/
def nodeWeight (x : ι → K) (i : ι) : K := (∏ j ∈ Finset.univ.erase i, (x i - x j))⁻¹

/-- The form of a tournament `L` for arbitrary numbers `x i` in the place of the variables. -/
def localForm (x : ι → K) (L : ι → ι → Prop) {m n : ℕ} (P Q : Fin m → Fin n → K) : K :=
  ∑ i, ∑ j, if i ≠ j ∧ L i j then
    nodeWeight x i * nodeWeight x j * (x i - x j) * value P (x i) (x j) * value Q (x j) (x i) else 0

theorem value_add {m n : ℕ} (P P' : Fin m → Fin n → K) (x y : K) :
    value (P + P') x y = value P x y + value P' x y := by
  simp only [value, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem value_smul {m n : ℕ} (c : K) (P : Fin m → Fin n → K) (x y : K) : value (c • P) x y = c * value P x y := by
  simp only [value, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- The polynomials that are orthogonal to all polynomials with the same bounds for the degrees.  -/
def radical (x : ι → K) (L : ι → ι → Prop) (m n : ℕ) : Submodule K (Fin m → Fin n → K) where
  carrier := {P | ∀ Q : Fin m → Fin n → K, localForm x L P Q = 0}
  zero_mem' Q := by simp [localForm, value]
  add_mem' {P P'} h h' Q := by
    have e : localForm x L (P + P') Q = localForm x L P Q + localForm x L P' Q := by
      simp only [localForm, value_add, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [e, h Q, h' Q, add_zero]
  smul_mem' c P h Q := by
    have e : localForm x L (c • P) Q = c * localForm x L P Q := by
      simp only [localForm, value_smul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [e, h Q, mul_zero]

theorem nodeWeight_ne_zero {x : ι → K} (hx : Function.Injective x) (i : ι) : nodeWeight x i ≠ 0 := weight_ne_zero hx i

theorem nodeWeight_shift (x : ι → K) (c : K) : nodeWeight (fun v => x v + c) = nodeWeight x := by
  funext i
  simp only [nodeWeight, add_sub_add_right_eq_sub]

/-! ### Weights for the pairs of nodes -/

/-- The sum over all pairs of nodes with the weights `ρ i j`. -/
def pairSum (x : ι → K) (ρ c : ι → ι → K) : K := ∑ i, ∑ j, ρ i j * (nodeWeight x i * nodeWeight x j * c i j)

/-- The form with a weight `ρ i j` for every pair of nodes. (The terms with `i = j` are zero, because `x i - x i = 0`.) -/
def pairForm (x : ι → K) (ρ : ι → ι → K) {m n : ℕ} (P Q : Fin m → Fin n → K) : K :=
  pairSum x ρ fun i j => (x i - x j) * value P (x i) (x j) * value Q (x j) (x i)

/-- For a tournament the weight is `1` for every arc and `0` for all other pairs. -/
theorem sum_arcs (x : ι → K) (L : ι → ι → Prop) {c : ι → ι → K} (hc : ∀ i, c i i = 0) :
    (∑ i, ∑ j, if i ≠ j ∧ L i j then nodeWeight x i * nodeWeight x j * c i j else 0) = pairSum x (fun i j => if L i j then 1 else 0) c := by
  unfold pairSum
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  beta_reduce
  by_cases h : i = j
  · subst h; simp [hc]
  · by_cases h' : L i j
    · rw [ite_eq_left ⟨h, h'⟩, ite_eq_left h', one_mul]
    · rw [ite_eq_right (fun h'' => h' h''.2), ite_eq_right h', zero_mul]

/-- The form of a tournament has these weights. -/
theorem localForm_eq_pairForm (x : ι → K) (L : ι → ι → Prop) {m n : ℕ} (P Q : Fin m → Fin n → K) :
    localForm x L P Q = pairForm x (fun i j => if L i j then 1 else 0) P Q := by
  rw [pairForm, ← sum_arcs x L fun i => by rw [sub_self, zero_mul, zero_mul]]
  simp only [localForm, mul_assoc]

/-- The form in terms of the coefficients of `Q`. -/
theorem pairForm_expand (x : ι → K) (ρ : ι → ι → K) {m n : ℕ} (P Q : Fin m → Fin n → K) : pairForm x ρ P Q =
    ∑ a : Fin m, ∑ b : Fin n, Q a b * pairSum x ρ fun i j => (x i - x j) * value P (x i) (x j) * (x j ^ (a : ℕ) * x i ^ (b : ℕ)) := by
  unfold pairForm pairSum
  simp_rw [mul_sum]
  have h1 : ∀ i j, ρ i j * (nodeWeight x i * nodeWeight x j * ((x i - x j) * value P (x i) (x j) * value Q (x j) (x i))) =
      ∑ a : Fin m, ∑ b : Fin n, Q a b * (ρ i j * (nodeWeight x i * nodeWeight x j * ((x i - x j) * value P (x i) (x j) * (x j ^ (a : ℕ) * x i ^ (b : ℕ))))) := by
    intro i j
    change _ * (_ * (_ * (∑ a : Fin m, ∑ b : Fin n, Q a b * x j ^ (a : ℕ) * x i ^ (b : ℕ)))) = _
    simp only [mul_sum]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    ring
  simp_rw [h1]
  calc _ = ∑ i, ∑ a, ∑ j, ∑ b, _ := sum_congr rfl fun i _ => sum_comm
    _ = ∑ a, ∑ i, ∑ j, ∑ b, _ := sum_comm
    _ = ∑ a, ∑ i, ∑ b, ∑ j, _ := sum_congr rfl fun a _ => sum_congr rfl fun i _ => sum_comm
    _ = _ := sum_congr rfl fun a _ => sum_comm

/-- It is enough to test with monomials. -/
theorem mem_radical (x : ι → K) (L : ι → ι → Prop) {m n : ℕ} (P : Fin m → Fin n → K)
    (h : ∀ a < m, ∀ b < n, (∑ i, ∑ j, if i ≠ j ∧ L i j then
      nodeWeight x i * nodeWeight x j * (x i - x j) * value P (x i) (x j) * (x j ^ a * x i ^ b) else 0) = 0) :
    P ∈ radical x L m n := by
  intro Q
  rw [localForm_eq_pairForm, pairForm_expand]
  apply sum_eq_zero; intro a _
  apply sum_eq_zero; intro b _
  have h1 := h a a.isLt b b.isLt
  simp only [mul_assoc] at h1
  rw [← sum_arcs x L fun i => by rw [sub_self, zero_mul, zero_mul]]
  simp only [mul_assoc]
  rw [h1, mul_zero]

/-- The form in terms of polynomials in two variables. -/
theorem pairForm_eq (x : ι → K) (ρ : ι → ι → K) {m n : ℕ} (P Q : Fin m → Fin n → K) : pairForm x ρ P Q =
    pairSum x ρ fun i j => (x i - x j) * at2 (x i) (x j) (toPoly m n P) * at2 (x j) (x i) (toPoly m n Q) := by
  simp only [pairForm, at2_toPoly, value]

/-- If `P` is orthogonal to all families of coefficients, then it is orthogonal to all polynomials with these bounds for the degrees. -/
theorem pairSum_eq_zero {x : ι → K} {ρ : ι → ι → K} {m n : ℕ} {P : Fin m → Fin n → K} (h : ∀ Q : Fin m → Fin n → K, pairForm x ρ P Q = 0)
    {G : K[X][X]} (hG : G ∈ Bi K m n) :
    pairSum x ρ (fun i j => (x i - x j) * at2 (x i) (x j) (toPoly m n P) * at2 (x j) (x i) G) = 0 := by
  obtain ⟨Q, rfl⟩ := Bi_le_range m n hG
  rw [← pairForm_eq]; exact h Q

end ConjectureD
