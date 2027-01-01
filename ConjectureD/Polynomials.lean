module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Tactic.LinearCombination

/-!
Polynomials in one and two variables with bounded degrees. In `K[X][X]` the outer variable is the first one, and `C X` is the second one. `Bi K p q` is the space
of all polynomials whose degree is less than `p` in the first and less than `q` in the second variable.
-/

@[expose] public section

noncomputable section
open Polynomial Finset
open scoped Classical BigOperators

namespace ConjectureD

section Low

variable {R : Type*} [CommRing R]

/-- The degree of `P` is less than `n`. -/
def Low (n : ℕ) (P : R[X]) : Prop := ∀ m, n ≤ m → P.coeff m = 0

theorem Low.add {n : ℕ} {P Q : R[X]} (hP : Low n P) (hQ : Low n Q) : Low n (P + Q) := fun m hm => by
  rw [coeff_add, hP m hm, hQ m hm, add_zero]

theorem Low.sub {n : ℕ} {P Q : R[X]} (hP : Low n P) (hQ : Low n Q) : Low n (P - Q) := fun m hm => by
  rw [coeff_sub, hP m hm, hQ m hm, sub_zero]

theorem Low.zero (n : ℕ) : Low n (0 : R[X]) := fun m _ => coeff_zero m

theorem Low.smul {S : Type*} [SMulZeroClass S R] {n : ℕ} (c : S) {P : R[X]} (hP : Low n P) : Low n (c • P) :=
  fun m hm => by rw [AddMonoidAlgebra.coeff_smul_apply, hP m hm, smul_zero]

theorem Low.sum {ι : Type*} {n : ℕ} (s : Finset ι) {P : ι → R[X]} (hP : ∀ i ∈ s, Low n (P i)) :
    Low n (∑ i ∈ s, P i) := fun m hm => by
  rw [finsetSum_coeff]; exact sum_eq_zero fun i hi => hP i hi m hm

theorem Low.mono {n n' : ℕ} (h : n ≤ n') {P : R[X]} (hP : Low n P) : Low n' P := fun m hm => hP m (h.trans hm)

theorem Low.X_mul {n : ℕ} {P : R[X]} (hP : Low n P) : Low (n + 1) (X * P) := by
  intro m hm
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [coeff_X_mul]; exact hP m (by omega)

theorem Low.degree_lt {n : ℕ} {P : R[X]} (hP : Low n P) : P.degree < n :=
  (degree_lt_iff_coeff_zero P n).mpr hP

/-- Multiplication by `X` in every step is impossible if the degree stays small. -/
theorem shift_zero {n : ℕ} (S : ℕ → R[X]) (h : ∀ d < n, S (d + 1) = X * S d) (hn : Low n (S n)) :
    ∀ d ≤ n, S d = 0 := by
  have h1 : ∀ d ≤ n, S d = X ^ d * S 0 := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih => intro hd; rw [h d (by omega), ih (by omega), pow_succ]; ring
  have h2 : S 0 = 0 := by
    ext m
    have h3 := hn (n + m) (by omega)
    rw [h1 n le_rfl, add_comm n m, coeff_X_pow_mul] at h3
    rw [h3, coeff_zero]
  intro d hd
  rw [h1 d hd, h2, mul_zero]

end Low

variable {K : Type*} [Field K]

/-- A polynomial of small degree with many zeros is zero. -/
theorem Low.eq_zero_of_roots {n : ℕ} {P : K[X]} (hP : Low n P) (s : Finset K) (hs : n ≤ s.card)
    (h : ∀ x ∈ s, P.eval x = 0) : P = 0 :=
  eq_zero_of_degree_lt_of_eval_finset_eq_zero s (lt_of_lt_of_le hP.degree_lt (by exact_mod_cast hs)) h

theorem Low.eval_eq {n : ℕ} {P : K[X]} (hP : Low n P) (x : K) :
    P.eval x = ∑ m : Fin n, P.coeff m * x ^ (m : ℕ) := by
  rw [Fin.sum_univ_eq_sum_range (fun m => P.coeff m * x ^ m) n]
  by_cases h : P = 0
  · simp [h]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact absurd (AddMonoidAlgebra.ext (Finsupp.ext fun m => by rw [hP m (Nat.zero_le _), coeff_zero])) h
  · exact eval_eq_sum_range' ((natDegree_lt_iff_degree_lt h).mpr hP.degree_lt) x

variable {K : Type*} [Field K]

variable (K) in
/-- The polynomials with degree less than `p` in the outer and less than `q` in the inner variable. -/
def Bi (p q : ℕ) : Submodule K K[X][X] where
  carrier := {P | Low p P ∧ ∀ m, Low q (P.coeff m)}
  zero_mem' := ⟨Low.zero p, fun m => by rw [coeff_zero]; exact Low.zero q⟩
  add_mem' := fun h h' => ⟨h.1.add h'.1, fun m => by rw [coeff_add]; exact (h.2 m).add (h'.2 m)⟩
  smul_mem' := fun c _ h => ⟨h.1.smul c, fun m => by rw [AddMonoidAlgebra.coeff_smul_apply]; exact (h.2 m).smul c⟩

theorem Bi_mono {p p' q q' : ℕ} (hp : p ≤ p') (hq : q ≤ q') : Bi K p q ≤ Bi K p' q' :=
  fun _ h => ⟨h.1.mono hp, fun m => (h.2 m).mono hq⟩

/-- The value of the outer variable is `x`. -/
def atA (x : K) : K[X][X] →ₐ[K] K[X] := (aeval (R := K[X]) (C x)).restrictScalars K

/-- The value of the inner variable is `y`. -/
def atB (y : K) : K[X][X] →ₐ[K] K[X] := mapAlgHom (aeval y)

/-- The value at a point. -/
def at2 (x y : K) : K[X][X] →ₐ[K] K := (aeval y).comp (atA x)

theorem atA_apply (x : K) (P : K[X][X]) : atA x P = P.eval (C x) := by
  simp [atA, coe_aeval_eq_eval]

theorem atA_X (x : K) : atA x X = C x := by rw [atA_apply, eval_X]

theorem atA_CX (x : K) : atA x (C X) = X := by rw [atA_apply, eval_C]

theorem atB_coeff (y : K) (P : K[X][X]) (m : ℕ) : (atB y P).coeff m = (P.coeff m).eval y := by
  simp [atB, coeff_map]

theorem eval_atA (x y : K) (P : K[X][X]) : (atA x P).eval y = at2 x y P := by
  simp [at2, coe_aeval_eq_eval]

theorem eval_atB (x y : K) (P : K[X][X]) : (atB y P).eval x = at2 x y P := by
  have h : ((aeval x : K[X] →ₐ[K] K).comp (atB y)) = at2 x y := by
    apply Polynomial.algHom_ext'
    · apply Polynomial.algHom_ext
      simp [atB, at2, atA_apply]
    · simp [atB, at2, atA_apply]
  rw [← h]
  simp [coe_aeval_eq_eval]

theorem atB_low {p q : ℕ} {P : K[X][X]} (h : P ∈ Bi K p q) (y : K) : Low p (atB y P) := by
  intro m hm
  rw [atB_coeff, h.1 m hm, eval_zero]

/-! ### Coefficients -/

/-- The polynomial with given coefficients. -/
def toPoly (p q : ℕ) : (Fin p → Fin q → K) →ₗ[K] K[X][X] where
  toFun w := ∑ a : Fin p, ∑ b : Fin q, monomial (a : ℕ) (monomial (b : ℕ) (w a b))
  map_add' w w' := by simp only [Pi.add_apply, map_add, sum_add_distrib]
  map_smul' c w := by simp only [Pi.smul_apply, smul_sum, RingHom.id_apply, smul_monomial]

theorem coeff_toPoly {p q : ℕ} (w : Fin p → Fin q → K) (m n : ℕ) :
    ((toPoly p q w).coeff m).coeff n = if h : m < p ∧ n < q then w ⟨m, h.1⟩ ⟨n, h.2⟩ else 0 := by
  change ((∑ a : Fin p, ∑ b : Fin q, monomial (a : ℕ) (monomial (b : ℕ) (w a b))).coeff m).coeff n = _
  simp only [finsetSum_coeff, coeff_monomial, Finsupp.single_apply]
  split_ifs with h
  · rw [sum_eq_single ⟨m, h.1⟩]
    · rw [sum_eq_single ⟨n, h.2⟩]
      · simp
      · intro b _ hb
        have : (b : ℕ) ≠ n := fun h' => hb (Fin.ext h')
        simp [coeff_monomial, this]
      · intro h'; exact absurd (mem_univ _) h'
    · intro a _ ha
      have : m ≠ (a : ℕ) := fun h' => ha (Fin.ext h'.symm)
      simp [this]
    · intro h'; exact absurd (mem_univ _) h'
  · apply sum_eq_zero; intro a _
    apply sum_eq_zero; intro b _
    split_ifs with h1
    · rw [coeff_monomial, Finsupp.single_apply, ite_eq_right]
      rintro rfl
      exact h ⟨h1 ▸ a.isLt, b.isLt⟩
    · rw [coeff_zero]

theorem toPoly_mem {p q : ℕ} (w : Fin p → Fin q → K) : toPoly p q w ∈ Bi K p q := by
  constructor
  · intro m hm
    ext n
    rw [coeff_toPoly, dite_eq_right (by omega), coeff_zero]
  · intro m n hn
    rw [coeff_toPoly, dite_eq_right (by omega)]

theorem Bi_le_range (p q : ℕ) : Bi K p q ≤ LinearMap.range (toPoly (K := K) p q) := by
  intro P hP
  refine ⟨fun a b => (P.coeff a).coeff b, ?_⟩
  ext m n
  rw [coeff_toPoly]
  split_ifs with h
  · rfl
  · rcases not_and_or.mp h with h1 | h1
    · rw [hP.1 m (by omega), coeff_zero]
    · exact (hP.2 m n (by omega)).symm

theorem at2_toPoly {p q : ℕ} (w : Fin p → Fin q → K) (x y : K) :
    at2 x y (toPoly p q w) = ∑ a, ∑ b, w a b * x ^ (a : ℕ) * y ^ (b : ℕ) := by
  change at2 x y (∑ a : Fin p, ∑ b : Fin q, monomial (a : ℕ) (monomial (b : ℕ) (w a b))) = _
  rw [map_sum]
  apply sum_congr rfl; intro a _
  rw [map_sum]
  apply sum_congr rfl; intro b _
  rw [← eval_atA, atA_apply, eval_monomial, eval_mul, eval_monomial, eval_pow, eval_C]
  ring

/-! ### Products -/

theorem Low.mul {R : Type*} [CommRing R] {n m : ℕ} {P Q : R[X]} (hP : Low n P) (hQ : Low m Q) :
    Low (n + m - 1) (P * Q) := by
  intro k hk
  rw [coeff_mul]
  apply sum_eq_zero
  rintro ⟨i, j⟩ hij
  rw [mem_antidiagonal] at hij
  simp only at hij ⊢
  rcases Nat.lt_or_ge i n with h | h
  · rw [hQ j (by omega), mul_zero]
  · rw [hP i h, zero_mul]

theorem Bi_mul {p q p' q' : ℕ} {P Q : K[X][X]} (hP : P ∈ Bi K p q) (hQ : Q ∈ Bi K p' q') :
    P * Q ∈ Bi K (p + p' - 1) (q + q' - 1) := by
  refine ⟨hP.1.mul hQ.1, fun m => ?_⟩
  rw [coeff_mul]
  exact Low.sum _ fun ij _ => (hP.2 _).mul (hQ.2 _)

theorem at2_X (x y : K) : at2 x y X = x := by rw [← eval_atA, atA_X, eval_C]

theorem at2_CX (x y : K) : at2 x y (C X) = y := by rw [← eval_atA, atA_CX, eval_X]

theorem at2_monomial (x y : K) (m n : ℕ) (r : K) :
    at2 x y (monomial m (monomial n r)) = r * x ^ m * y ^ n := by
  rw [← eval_atA, atA_apply, eval_monomial, eval_mul, eval_monomial, eval_pow, eval_C]
  ring

theorem atA_low {p q : ℕ} {P : K[X][X]} (h : P ∈ Bi K p q) (x : K) : Low q (atA x P) := by
  intro n hn
  rw [atA_apply, eval_eq_sum_range, finsetSum_coeff]
  refine sum_eq_zero fun m _ => ?_
  rw [← C_pow, coeff_mul_C, h.2 m n hn, zero_mul]

theorem low_X_add_C_pow (c : K) (n : ℕ) : Low (n + 1) ((X + C c) ^ n : K[X]) := by
  intro m hm
  refine coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_pow_le) ?_)
  rw [natDegree_X_add_C, mul_one]; omega

theorem low_prod {V : Type*} (S : Finset V) (y : V → K) : Low (S.card + 1) (∏ u ∈ S, (X + C (y u)) : K[X]) := by
  intro m hm
  refine coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_prod_le _ _) ?_)
  simp only [natDegree_X_add_C, sum_const, smul_eq_mul, mul_one]; omega

theorem bi_prod {V : Type*} (S : Finset V) (y : V → K) : (∏ u ∈ S, (X - C (C (y u))) : K[X][X]) ∈ Bi K (S.card + 1) 1 := by
  induction S using Finset.induction_on with
  | empty =>
    rw [prod_empty, card_empty]
    refine ⟨fun m hm => by rw [coeff_one, ite_eq_right (by omega)], fun m n hn => ?_⟩
    rw [coeff_one]; split_ifs
    · rw [coeff_one, ite_eq_right (by omega)]
    · exact coeff_zero n
  | insert u S hu ih =>
    have h1 : (X - C (C (y u)) : K[X][X]) ∈ Bi K 2 1 := by
      refine ⟨fun m hm => ?_, fun m n hn => ?_⟩
      · rw [coeff_sub, coeff_X, coeff_C, ite_eq_right (by omega), ite_eq_right (by omega), sub_zero]
      · rw [coeff_sub, coeff_X, coeff_C, coeff_sub]
        split_ifs <;> simp [coeff_one, coeff_C, show n ≠ 0 by omega]
    rw [prod_insert hu, card_insert_of_notMem hu]
    exact Bi_mono (by omega) (by omega) (Bi_mul h1 ih)

/-! ### The diagonal -/

theorem eval_diag (P : K[X][X]) (x : K) : (P.eval X).eval x = at2 x x P := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, eval_add, hP, hQ]
  | monomial k a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simp only [map_add, eval_add, ha, hb]
    | monomial l r =>
      rw [at2_monomial, eval_monomial, eval_mul, eval_monomial, eval_pow, eval_X]; ring

theorem diag_low {p q : ℕ} {P : K[X][X]} (h : P ∈ Bi K p q) : Low (p + q - 1) (P.eval X) := by
  rw [eval_eq_sum_range]
  apply Low.sum
  intro a _
  rcases Nat.lt_or_ge a p with ha | ha
  · have h1 : Low (a + 1) (X ^ a : K[X]) := by
      intro m hm; rw [coeff_X_pow, ite_eq_right (by omega)]
    exact ((h.2 a).mul h1).mono (by omega)
  · rw [h.1 a ha, zero_mul]; exact Low.zero _

/-- Division by `X - Y` lowers both degrees. -/
theorem Bi_div_diag {p q : ℕ} {P Q : K[X][X]} (hP : P ∈ Bi K (p + 1) (q + 1)) (h : P = (X - C X) * Q) :
    Q ∈ Bi K p q := by
  have h1 : ∀ m, Q.coeff m = P.coeff (m + 1) + X * Q.coeff (m + 1) := by
    intro m
    rw [h, sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul]; ring
  constructor
  · have h2 : ∀ N m, Q.natDegree < m + N → p ≤ m → Q.coeff m = 0 := by
      intro N
      induction N with
      | zero => intro m hm _; exact coeff_eq_zero_of_natDegree_lt (by omega)
      | succ N ih =>
        intro m hm hp
        rw [h1 m, hP.1 (m + 1) (by omega), ih (m + 1) (by omega) (by omega)]; simp
    exact fun m hm => h2 (Q.natDegree + 1) m (by omega) hm
  · have h3 : ∀ m n, q + 1 ≤ n → (Q.coeff m).coeff (n - 1) = if m = 0 then 0 else (Q.coeff (m - 1)).coeff n := by
      intro m n hn
      obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      rw [Nat.add_sub_cancel]
      have h4 : (P.coeff m).coeff (n + 1) = 0 := hP.2 m _ hn
      cases m with
      | zero =>
        rw [ite_eq_left rfl]
        rw [h, sub_mul, coeff_sub, coeff_X_mul_zero, coeff_C_mul, zero_sub, coeff_neg, coeff_X_mul] at h4
        exact neg_eq_zero.mp h4
      | succ m =>
        rw [ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel]
        rw [h, sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul, coeff_sub, coeff_X_mul] at h4
        exact (sub_eq_zero.mp h4).symm
    intro m
    induction m with
    | zero => intro n hn; have := h3 0 (n + 1) (by omega); rwa [Nat.add_sub_cancel, ite_eq_left rfl] at this
    | succ m ih =>
      intro n hn
      have := h3 (m + 1) (n + 1) (by omega)
      rw [Nat.add_sub_cancel, ite_eq_right (Nat.succ_ne_zero m), Nat.add_sub_cancel] at this
      rw [this]; exact ih (n + 1) (by omega)

/-- A polynomial that vanishes on the diagonal. -/
theorem exists_div_diag {p q : ℕ} {P : K[X][X]} (hP : P ∈ Bi K p q) (h : P.eval X = 0) :
    ∃ Q ∈ Bi K (p - 1) (q - 1), P = (X - C X) * Q := by
  obtain ⟨Q, hQ⟩ := dvd_iff_isRoot.mpr (show P.IsRoot X from h)
  refine ⟨Q, ?_, hQ⟩
  rcases Nat.eq_zero_or_pos p with hp | hp
  · have h1 : P = 0 := AddMonoidAlgebra.ext (Finsupp.ext fun m => hP.1 m (by omega))
    have h2 : Q = 0 := by
      rw [h1] at hQ
      exact (mul_eq_zero.mp hQ.symm).resolve_left (X_sub_C_ne_zero _)
    rw [h2]; exact Submodule.zero_mem _
  rcases Nat.eq_zero_or_pos q with hq | hq
  · have h1 : P = 0 := AddMonoidAlgebra.ext (Finsupp.ext fun m => AddMonoidAlgebra.ext (Finsupp.ext fun n => by
      rw [hP.2 m n (by omega), coeff_zero, coeff_zero]))
    have h2 : Q = 0 := by
      rw [h1] at hQ
      exact (mul_eq_zero.mp hQ.symm).resolve_left (X_sub_C_ne_zero _)
    rw [h2]; exact Submodule.zero_mem _
  obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by omega⟩
  obtain ⟨q, rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  exact Bi_div_diag hP hQ

/-- Division by a power of `X - Y`. -/
theorem bi_div_pow {p q : ℕ} (k : ℕ) {P Q : K[X][X]} (hP : P ∈ Bi K p q) (h : P = (X - C X) ^ k * Q) : Q ∈ Bi K (p - k) (q - k) := by
  induction k generalizing P p q with
  | zero => rw [pow_zero, one_mul] at h; rw [← h]; exact hP
  | succ k ih =>
    obtain ⟨P', hP', h1⟩ := exists_div_diag hP (by rw [h, eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_self, zero_pow (by omega), zero_mul])
    have h2 : P' = (X - C X) ^ k * Q := by
      apply mul_left_cancel₀ (X_sub_C_ne_zero (X : K[X]))
      rw [← h1, h]; ring
    have h3 := ih hP' h2
    rwa [Nat.sub_sub, Nat.sub_sub, add_comm 1 k] at h3

/-! ### Translations of the two variables -/

section Shift

variable {m n : ℕ}

/-- The coefficients of the powers of `x + c`. -/
def shiftMatrix (c : K) (m : ℕ) : Matrix (Fin m) (Fin m) K := fun a b => c ^ ((b : ℕ) - a) * ((b : ℕ).choose a : K)

theorem sum_shiftMatrix (c x : K) (b : Fin m) : ∑ a : Fin m, x ^ (a : ℕ) * shiftMatrix c m a b = (x + c) ^ (b : ℕ) := by
  have h1 : ∑ a : Fin m, x ^ (a : ℕ) * shiftMatrix c m a b =
      ∑ a ∈ range m, x ^ a * (c ^ ((b : ℕ) - a) * ((b : ℕ).choose a : K)) :=
    Fin.sum_univ_eq_sum_range (fun a => x ^ a * (c ^ ((b : ℕ) - a) * ((b : ℕ).choose a : K))) m
  rw [h1, add_pow]
  have h2 : range ((b : ℕ) + 1) ⊆ range m := range_subset_range.mpr b.isLt
  rw [← sum_subset h2]
  · exact sum_congr rfl fun a _ => by ring
  · intro a _ ha
    rw [mem_range, not_lt] at ha
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

/-- The coefficients for two variables. -/
def shiftMatrix2 (c : K) (m n : ℕ) : Matrix (Fin m × Fin n) (Fin m × Fin n) K := fun a b =>
  shiftMatrix c m a.1 b.1 * shiftMatrix c n a.2 b.2

theorem sum_shiftMatrix2 (c x y : K) (b : Fin m × Fin n) :
    ∑ a : Fin m × Fin n, (x ^ (a.1 : ℕ) * y ^ (a.2 : ℕ)) * shiftMatrix2 c m n a b = (x + c) ^ (b.1 : ℕ) * (y + c) ^ (b.2 : ℕ) := by
  rw [← sum_shiftMatrix c x, ← sum_shiftMatrix c y, sum_mul_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun a' _ => ?_
  rw [shiftMatrix2]; ring

theorem bi_shift {a b : ℕ} {H : K[X][X]} (hH : H ∈ Bi K a b) (c : K) :
    ∃ H' ∈ Bi K a b, ∀ x y, at2 x y H' = at2 (x + c) (y + c) H := by
  obtain ⟨w, rfl⟩ := Bi_le_range a b hH
  refine ⟨toPoly a b fun i j => ∑ t : Fin a × Fin b, w t.1 t.2 * shiftMatrix2 c a b (i, j) t, toPoly_mem _, fun x y => ?_⟩
  rw [at2_toPoly, at2_toPoly]
  have h1 := sum_shiftMatrix2 (m := a) (n := b) c x y
  calc _ = ∑ s : Fin a × Fin b, ∑ t : Fin a × Fin b, w t.1 t.2 * ((x ^ (s.1 : ℕ) * y ^ (s.2 : ℕ)) * shiftMatrix2 c a b s t) := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        rw [sum_mul, sum_mul]
        exact sum_congr rfl fun t _ => by ring
    _ = ∑ t : Fin a × Fin b, w t.1 t.2 * ((x + c) ^ (t.1 : ℕ) * (y + c) ^ (t.2 : ℕ)) := by
        rw [sum_comm]
        refine sum_congr rfl fun t _ => ?_
        rw [← mul_sum, h1]
    _ = _ := by
        rw [Fintype.sum_prod_type]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

end Shift

end ConjectureD
