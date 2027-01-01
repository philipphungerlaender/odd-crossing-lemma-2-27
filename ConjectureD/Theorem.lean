module

public import Mathlib.Algebra.Order.Antidiag.Finsupp
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import ConjectureD.Displacement

/-!
# The form of a tournament is nondegenerate (Conjecture D of Schulze)

For every tournament on `A + B + 1` vertices the form on the polynomials of degree less than `A` in the first and less than `B` in the second variable is nondegenerate for
independent variables (`conjecture_D`). We prove this for more general sums over all pairs `(p, q)` with weights `ρ p q` from a field of characteristic two such that
`ρ p q + ρ q p = 1` for all `p ≠ q` (`conjecture_D_weights`).

**The proof.** Suppose that the determinant is zero. Let `h` be the polynomial from `exists_solution`, and let `v` be a vertex. We displace the nodes of a set `S` with at most
`k + 1` elements that contains `v`, and we compare `h` for the two systems of nodes (`TT S`). The coefficient of a monomial in the displacements does not depend on `S`. So
we have one equation for every monomial of degree `k + 1` (`coeff_eq`). The coefficients do not change under translations (`trans_coeff`), and if we give the same value
to all displacements, then the sum of all equations says that the square of `h (X v, X v)` times a nonzero factor is zero (`dd_zero`). Therefore `h` is zero on the
diagonal, and this is a contradiction.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Classical BigOperators Polynomial

namespace ConjectureD

variable {F₀ V : Type} [Field F₀] [Fintype V] {ρ : V → V → F₀}

section Coefficients

variable {k a b : ℕ} {o v : V} {h : (Inv F₀ o)[X][X]}

/-- The value that we want to be zero. -/
def dd (o v : V) (h : (Inv F₀ o)[X][X]) : P1 F₀ V := (eP v * (∏ u ∈ univ.erase v, (MvPolynomial.X v - MvPolynomial.X u)) *
  evHom o (RingHom.id (P1 F₀ V)) (MvPolynomial.X v + MvPolynomial.X o) (MvPolynomial.X v + MvPolynomial.X o) h) ^ 2

theorem thTerm_diag [CharP F₀ 2] (S : Finset V) (p : V) : thTerm k o v h (MvPolynomial.C : P1 F₀ V →+* P2 F₀ V) dis S p p = MvPolynomial.X p ^ (k + 1) *
    (MvPolynomial.C (eP p) * dis (eP p) * ((MvPolynomial.C (bP v S p) * dis (bP v S p)) *
      (evHom o MvPolynomial.C (MvPolynomial.C (MvPolynomial.X p) + MvPolynomial.C (MvPolynomial.X o)) (dis (MvPolynomial.X p) + MvPolynomial.C (MvPolynomial.X o)) h *
        evHom o dis (dis (MvPolynomial.X p) + dis (MvPolynomial.X o)) (MvPolynomial.C (MvPolynomial.X p) + dis (MvPolynomial.X o)) h))) := by
  have h1 : (MvPolynomial.C (MvPolynomial.X p) + dis (MvPolynomial.X p) : P2 F₀ V) = MvPolynomial.X p := by
    rw [dis_X, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  rw [thTerm, h1]; ring

omit [Fintype V] in
theorem comp_dis : (MvPolynomial.constantCoeff : P2 F₀ V →+* P1 F₀ V).comp dis = RingHom.id _ := RingHom.ext constantCoeff_dis

omit [Fintype V] in
theorem comp_C : (MvPolynomial.constantCoeff : P2 F₀ V →+* P1 F₀ V).comp MvPolynomial.C = RingHom.id _ := RingHom.ext (MvPolynomial.constantCoeff_C V)

/-- **The equation for the coefficients of degree `k + 1`.** -/
theorem coeff_eq [CharP F₀ 2] (hρ : IsWeight ρ) (hh : IsSol ρ k a b o h) (ha : 1 ≤ a) (hN : a + b + 2 * k + 1 = Fintype.card V) {S : Finset V} (hv : v ∈ S)
    (hS : S.card ≤ k + 1) {κ : V →₀ ℕ} (hκ : κ.support ⊆ S) (hd : κ.sum (fun _ e => e) = k + 1) :
    (TT ρ k o v h S).coeff κ + ∑ x ∈ antidiagonal κ, (dis ((TT ρ k o v h S).coeff x.1)).coeff x.2 =
      if κ = Finsupp.single v (k + 1) then dd o v h else 0 := by
  have hc : (S.erase v).card + 1 = S.card := card_erase_add_one hv
  have h1 := congrArg (fun G : P2 F₀ V => G.coeff κ) (TT_swap (v := v) (S := S) hρ hh ha hN (by omega))
  simp only [AddMonoidAlgebra.coeff_add, add_apply, coeff_disAll] at h1
  rw [h1, MvPolynomial.coeff_sum, sum_eq_single v]
  · rw [thTerm_diag, coeff_X_pow_mul_top hd]
    refine if_congr Iff.rfl ?_ rfl
    simp only [map_mul, evHom_comp, comp_dis, comp_C, constantCoeff_dis, MvPolynomial.constantCoeff_C, map_add, bP_self hv, dd]
    ring
  · intro p _ hp
    rw [thTerm_diag]
    by_cases hpS : p ∈ S
    · rw [bP_zero hpS hp]; simp
    · exact coeff_X_pow_mul_zero (fun h' => hpS (hκ h')) (by omega) _
  · intro h'; exact absurd (mem_univ v) h'

/-! ### Translations of all nodes -/

/-- The translation of all nodes by a new variable. -/
def trans : P1 F₀ V →+* (P1 F₀ V)[X] := MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C) fun p => Polynomial.C (MvPolynomial.X p) + Polynomial.X

omit [Fintype V] in
theorem trans_X (p : V) : trans (MvPolynomial.X p) = (Polynomial.C (MvPolynomial.X p) + Polynomial.X : (P1 F₀ V)[X]) := MvPolynomial.eval₂Hom_X' _ _ p

omit [Fintype V] in
theorem trans_C (r : F₀) : trans (MvPolynomial.C r) = (Polynomial.C (MvPolynomial.C r) : (P1 F₀ V)[X]) := MvPolynomial.eval₂Hom_C _ _ r

/-- **The coefficients do not change under translations.** -/
theorem trans_coeff [CharP F₀ 2] (S : Finset V) (l : V →₀ ℕ) : trans ((TT ρ k o v h S).coeff l) = Polynomial.C ((TT ρ k o v h S).coeff l) := by
  have c0 : CharP (P1 F₀ V)[X] 2 := charP_of_injective_ringHom (Polynomial.C_injective (R := P1 F₀ V)) 2
  have c1 : CharP (MvPolynomial V (P1 F₀ V)[X]) 2 := charP_of_injective_ringHom (MvPolynomial.C_injective V (P1 F₀ V)[X]) 2
  have h1 : MvPolynomial.map trans (TT ρ k o v h S) = MvPolynomial.map Polynomial.C (TT ρ k o v h S) := by
    have e := fun φ : P1 F₀ V →+* (P1 F₀ V)[X] =>
      map_theta (R' := MvPolynomial V (P1 F₀ V)[X]) (fun p q => MvPolynomial.C (MvPolynomial.C (ρ p q))) k o v h MvPolynomial.C dis S (MvPolynomial.map φ)
    refine (e trans).trans (Eq.trans ?_ (e Polynomial.C).symm)
    simp only [MvPolynomial.map_C, trans_C]
    apply theta_translate (ε := MvPolynomial.C Polynomial.X)
    · intro r
      simp only [RingHom.comp_apply, MvPolynomial.map_C, trans_C]
    · intro r
      simp only [RingHom.comp_apply, dis_C, MvPolynomial.map_C, trans_C]
    · intro p
      simp only [RingHom.comp_apply, MvPolynomial.map_C, trans_X, map_add]
    · intro p
      simp only [RingHom.comp_apply, dis_X, map_add, MvPolynomial.map_C, MvPolynomial.map_X, trans_X]
      ring
  have h2 := congrArg (fun G : MvPolynomial V (P1 F₀ V)[X] => G.coeff l) h1
  simpa only [MvPolynomial.coeff_map] using h2

/-- All displacements get the same value. -/
def same : P2 F₀ V →+* (P1 F₀ V)[X] := MvPolynomial.eval₂Hom Polynomial.C fun _ => Polynomial.X

omit [Fintype V] in
theorem same_dis (r : P1 F₀ V) : same (dis r) = trans r := by
  have h1 : (same : P2 F₀ V →+* (P1 F₀ V)[X]).comp dis = trans := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply, dis_C, trans_C, same, MvPolynomial.eval₂Hom_C]
    · intro p
      rw [RingHom.comp_apply, dis_X, map_add, trans_X, same, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
  exact RingHom.congr_fun h1 r

omit [Fintype V] in
theorem same_monomial (l : V →₀ ℕ) (r : P1 F₀ V) : same (MvPolynomial.monomial l r) = Polynomial.monomial (l.sum fun _ e => e) r := by
  rw [same, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial, Finsupp.prod, prod_pow_eq_pow_sum, ← Polynomial.C_mul_X_pow_eq_monomial]
  rfl

/-- The exponents of degree `n`. -/
def expo (V : Type) [Fintype V] (n : ℕ) : Finset (V →₀ ℕ) := finsuppAntidiag univ n

theorem mem_expo {n : ℕ} {l : V →₀ ℕ} : l ∈ expo V n ↔ (l.sum fun _ e => e) = n := by
  rw [expo, mem_finsuppAntidiag, Finsupp.sum_fintype _ _ fun _ => rfl]
  simp

theorem coeff_same (G : P2 F₀ V) (n : ℕ) : (same G).coeff n = ∑ l ∈ expo V n, G.coeff l := by
  induction G using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, AddMonoidAlgebra.coeff_add, add_apply, hp, hq, sum_add_distrib]
  | monomial u r =>
    rw [same_monomial, Polynomial.coeff_monomial]
    simp only [MvPolynomial.coeff_monomial]
    rw [sum_ite_eq', Finsupp.single_apply]
    simp only [mem_expo]
    exact ite_congr (propext eq_comm) (fun _ => rfl) fun _ => rfl

/-! ### The sum over all exponents -/

omit [Fintype V] in
theorem card_support_le (l : V →₀ ℕ) : l.support.card ≤ l.sum fun _ e => e := by
  rw [card_eq_sum_ones]
  exact sum_le_sum fun p hp => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp)

/-- **The value is zero.** -/
theorem dd_zero [CharP F₀ 2] (hρ : IsWeight ρ) (hh : IsSol ρ k a b o h) (ha : 1 ≤ a) (hN : a + b + 2 * k + 1 = Fintype.card V) (v : V) : dd o v h = 0 := by
  let μ : (V →₀ ℕ) → P1 F₀ V := fun l => if v ∈ l.support then (TT ρ k o v h l.support).coeff l else 0
  have hμ : ∀ l, trans (μ l) = Polynomial.C (μ l) := by
    intro l
    simp only [μ]
    split_ifs
    · exact trans_coeff _ _
    · rw [map_zero, map_zero]
  -- the coefficients do not depend on the set
  have h1 : ∀ (S : Finset V) (l : V →₀ ℕ), v ∈ S → S.card ≤ k + 1 → l.support ⊆ S → (TT ρ k o v h S).coeff l = μ l := by
    intro S l hv hS hl
    simp only [μ]
    split_ifs with hvl
    · rw [← coeff_res (le_refl l.support) (TT ρ k o v h S), res_TT_eq hρ hh ha hN hvl (S.card - l.support.card) S hl (by have := card_le_card hl; omega) hS,
        coeff_res (le_refl l.support)]
    · have h2 : l.support ⊆ S.erase v := fun p hp => mem_erase.mpr ⟨fun h' => hvl (h' ▸ hp), hl hp⟩
      have h3 : (S.erase v).card + 1 = S.card := card_erase_add_one hv
      rw [← coeff_res h2, res_TT_zero hh (by omega), AddMonoidAlgebra.coeff_zero, zero_apply]
  -- the equations for the coefficients
  have h2 : ∀ κ ∈ expo V (k + 1), μ κ + ∑ x ∈ antidiagonal κ, (dis (μ x.1)).coeff x.2 = if κ = Finsupp.single v (k + 1) then dd o v h else 0 := by
    intro κ hκ
    rw [mem_expo] at hκ
    have hsub : ∀ x ∈ antidiagonal κ, x.1.support ⊆ κ.support := by
      intro x hx p hp
      rw [mem_antidiagonal] at hx
      rw [Finsupp.mem_support_iff] at hp ⊢
      rw [← hx, add_apply]; omega
    by_cases hv : v ∈ κ.support
    · have h3 := (card_support_le κ).trans hκ.le
      rw [← coeff_eq hρ hh ha hN hv h3 (le_refl _) hκ, h1 κ.support κ hv h3 (le_refl _)]
      refine congrArg _ (sum_congr rfl fun x hx => ?_)
      rw [h1 κ.support x.1 hv h3 (hsub x hx)]
    · have h3 : ∀ l : V →₀ ℕ, l.support ⊆ κ.support → μ l = 0 := fun l hl => ite_eq_right fun h' => hv (hl h')
      rw [h3 κ (le_refl _), sum_eq_zero fun x hx => by rw [h3 x.1 (hsub x hx), map_zero, AddMonoidAlgebra.coeff_zero, zero_apply], ite_eq_right, add_zero]
      rintro rfl
      exact hv (by rw [Finsupp.mem_support_iff, Finsupp.single_eq_same]; omega)
  -- all coefficients in one polynomial
  let M : P2 F₀ V := ∑ n ∈ range (k + 2), ∑ l ∈ expo V n, MvPolynomial.monomial l (μ l)
  have hM : ∀ l : V →₀ ℕ, (l.sum fun _ e => e) ≤ k + 1 → M.coeff l = μ l := by
    intro l hl
    simp only [M, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [sum_eq_single (l.sum fun _ e => e)]
    · rw [sum_ite_eq, ite_eq_left (mem_expo.mpr rfl)]
    · intro n _ hn
      rw [sum_ite_eq, ite_eq_right]
      exact fun h' => hn (mem_expo.mp h').symm
    · intro h'; exact absurd (mem_range.mpr (by omega)) h'
  have h3 : same (disAll M) = same M := by
    simp only [M, map_sum]
    refine sum_congr rfl fun n _ => sum_congr rfl fun l _ => ?_
    have h4 : disAll (MvPolynomial.monomial l (μ l)) = MvPolynomial.monomial l 1 * dis (μ l) := by
      rw [disAll, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial, MvPolynomial.monomial_eq, map_one, one_mul, mul_comm]
    rw [h4, map_mul, same_dis, hμ, same_monomial, same_monomial, mul_comm, Polynomial.C_mul_monomial, mul_one]
  have h5 : ∑ κ ∈ expo V (k + 1), (M.coeff κ + (disAll M).coeff κ) = 0 := by
    have h6 := coeff_same (M + disAll M) (k + 1)
    rw [map_add same M (disAll M), h3] at h6
    have c0 : CharP (P1 F₀ V)[X] 2 := charP_of_injective_ringHom (Polynomial.C_injective (R := P1 F₀ V)) 2
    rw [CharTwo.add_self_eq_zero, Polynomial.coeff_zero] at h6
    simpa only [AddMonoidAlgebra.coeff_add, add_apply] using h6.symm
  rw [sum_congr rfl fun κ hκ => show M.coeff κ + (disAll M).coeff κ = if κ = Finsupp.single v (k + 1) then dd o v h else 0 by
    rw [← h2 κ hκ, hM κ (mem_expo.mp hκ).le, coeff_disAll]
    refine congrArg _ (sum_congr rfl fun x hx => ?_)
    rw [hM]
    rw [← mem_expo.mp hκ, ← mem_antidiagonal.mp hx, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
    exact Nat.le_add_right _ _] at h5
  rw [sum_ite_eq', ite_eq_left] at h5
  · exact h5
  · rw [mem_expo, Finsupp.sum_single_index rfl]

end Coefficients

/-! ### The theorem -/

/-- **The determinant.** If `ρ p q + ρ q p = 1` for all `p ≠ q`, then for `A + B + 1` vertices the determinant of the matrix of the form on the polynomials of degree less
than `A` in the first and less than `B` in the second variable is different from zero. -/
theorem det_polyMatrix_ne_zero [CharP F₀ 2] (hρ : IsWeight ρ) {A B : ℕ} (hN : A + B + 1 = Fintype.card V) : (polyMatrix ρ A B).det ≠ 0 := by
  intro hne
  have hV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨o⟩ := hV
  obtain ⟨k, a, b, h, ha, hb, hA, hB, h0, hh⟩ := exists_solution A B o hne
  have hN' : a + b + 2 * k + 1 = Fintype.card V := by omega
  have h1 : ∀ v, evHom o (RingHom.id (P1 F₀ V)) (MvPolynomial.X v + MvPolynomial.X o) (MvPolynomial.X v + MvPolynomial.X o) h = 0 := by
    intro v
    have h2 := dd_zero hρ hh ha hN' v
    rw [dd, pow_eq_zero_iff two_ne_zero, mul_eq_zero, mul_eq_zero] at h2
    have h3 : ∀ p q : V, q ≠ p → (MvPolynomial.X p - MvPolynomial.X q : P1 F₀ V) ≠ 0 := fun p q hpq h' => hpq (MvPolynomial.X_injective (sub_eq_zero.mp h')).symm
    have h4 : ∀ p : V, diffProd F₀ p ≠ 0 := fun p => prod_ne_zero_iff.mpr fun q hq => h3 p q (mem_erase.mp hq).1
    rcases h2 with (h2 | h2) | h2
    · exact absurd h2 (prod_ne_zero_iff.mpr fun p _ => h4 p)
    · exact absurd h2 (prod_ne_zero_iff.mpr fun q hq => h3 v q (mem_erase.mp hq).1)
    · exact h2
  -- the polynomial on the diagonal
  let g : P1 F₀ V →+* K1 F₀ V := algebraMap (P1 F₀ V) (K1 F₀ V)
  have hg : Function.Injective fun p => g (MvPolynomial.X p) := (IsFractionRing.injective (P1 F₀ V) (K1 F₀ V)).comp MvPolynomial.X_injective
  obtain ⟨H, hH, hH', -⟩ := hh (K1 F₀ V) g hg
  have h2 : H.eval Polynomial.X = 0 := by
    apply Low.eq_zero_of_roots (n := Fintype.card V) ((diag_low hH).mono (by omega)) (univ.image fun p => g (MvPolynomial.X p))
    · rw [card_image_of_injective _ hg, card_univ]
    · intro u hu
      obtain ⟨p, _, rfl⟩ := mem_image.mp hu
      rw [eval_diag, hH']
      have h3 := congrArg g (h1 p)
      rw [evHom_comp, map_zero, map_add] at h3
      exact h3
  apply h0
  have hinj : Function.Injective (Polynomial.map (g.comp (Inv F₀ o).subtype)) :=
    Polynomial.map_injective _ ((IsFractionRing.injective (P1 F₀ V) (K1 F₀ V)).comp Subtype.val_injective)
  apply hinj
  have hP : Infinite (P1 F₀ V) := by
    refine Infinite.of_injective (fun n : ℕ => (MvPolynomial.X o : P1 F₀ V) ^ n) fun m n hmn => ?_
    have h5 := congrArg MvPolynomial.totalDegree hmn
    simpa using h5
  have : Infinite (K1 F₀ V) := Infinite.of_injective g (IsFractionRing.injective (P1 F₀ V) (K1 F₀ V))
  rw [Polynomial.map_zero]
  apply Polynomial.funext
  intro x
  have h4 := hH' (x + g (MvPolynomial.X o)) (x + g (MvPolynomial.X o))
  rw [← eval_diag, h2, Polynomial.eval_zero, add_assoc, CharTwo.add_self_eq_zero, add_zero, ← at2_coe2, ← eval_diag] at h4
  rw [Polynomial.eval_zero, h4]
  congr 1
  rw [coe2, Polynomial.coe_mapRingHom, ← Polynomial.map_X (g.comp (Inv F₀ o).subtype), ← Polynomial.coe_mapRingHom, Polynomial.eval_map, Polynomial.eval₂_hom]

/-- If the two arguments change their places, then also the weights `ρ p q` and `ρ q p` change their places. -/
theorem pairForm_reverse {K : Type} [Field K] [CharP K 2] (x : V → K) (ρ : V → V → K) {m n : ℕ} (f g : Fin m → Fin n → K) :
    pairForm x (fun p q => ρ q p) g f = pairForm x ρ f g := by
  unfold pairForm pairSum
  rw [sum_comm]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => congrArg _ ?_
  beta_reduce
  rw [CharTwo.sub_eq_add, CharTwo.sub_eq_add, add_comm (x q)]; ring

/-- **The theorem for weights.** Let `F` be a field of characteristic two, and let the elements `x p`, `p ∈ V`, of a larger field `K` be algebraically independent over `F`.
If the weights `ρ p q` are elements of `F` with `ρ p q + ρ q p = 1` for all `p ≠ q`, then the form with these weights is nondegenerate. -/
theorem conjecture_D_weights {F K V : Type} [Field F] [CharP F 2] [Field K] [Algebra F K] [Fintype V] {x : V → K} (hx : AlgebraicIndependent F x)
    {ρ : V → V → F} (hρ : ∀ p q, p ≠ q → ρ p q + ρ q p = 1) {A B : ℕ} (hN : A + B + 1 = Fintype.card V) :
    (∀ f : Fin A → Fin B → K, (∀ g, pairForm x (fun p q => algebraMap F K (ρ p q)) f g = 0) → f = 0) ∧
      ∀ g : Fin A → Fin B → K, (∀ f, pairForm x (fun p q => algebraMap F K (ρ p q)) f g = 0) → g = 0 := by
  have hK : CharP K 2 := charP_of_injective_algebraMap (algebraMap F K).injective 2
  have key : ∀ ρ : V → V → F, IsWeight ρ → ∀ f : Fin A → Fin B → K, (∀ g, pairForm x (fun p q => algebraMap F K (ρ p q)) f g = 0) → f = 0 := by
    intro ρ hρ f hf
    refine eq_zero_of_det (ρ := ρ) (MvPolynomial.aeval x : P1 F V →ₐ[F] K).toRingHom hx (det_polyMatrix_ne_zero hρ hN) fun g => ?_
    simpa using hf g
  refine ⟨key ρ hρ, fun g hg => key (fun p q => ρ q p) (fun p q hpq => hρ q p hpq.symm) g fun f => ?_⟩
  exact (pairForm_reverse x (fun p q => algebraMap F K (ρ p q)) f g).trans (hg f)

/-! ### Tournaments -/

variable {L : V → V → Prop}

/-- The weights for a tournament: `1` for every arc, `0` for the other pairs. -/
def arcWeight (L : V → V → Prop) (p q : V) : ZMod 2 := if L p q then 1 else 0

omit [Fintype V] in
theorem isWeight_arcWeight (hL : IsTournament L) : IsWeight (arcWeight L) := by
  intro p q hpq
  unfold arcWeight
  by_cases h : L p q
  · rw [ite_eq_left h, ite_eq_right ((hL p q hpq).mp h), add_zero]
  · rw [ite_eq_right h, ite_eq_left (by_contra fun h' => h ((hL p q hpq).mpr h')), zero_add]

/-- The form of a tournament is the form with these weights. -/
theorem localForm_eq_arcWeight {K : Type} [Field K] [Algebra (ZMod 2) K] (x : V → K) {m n : ℕ} (f g : Fin m → Fin n → K) :
    localForm x L f g = pairForm x (fun p q => algebraMap (ZMod 2) K (arcWeight L p q)) f g := by
  rw [localForm_eq_pairForm]
  congr 1
  funext p q
  unfold arcWeight
  split_ifs
  · exact (map_one _).symm
  · exact (map_zero _).symm

/-- The form of a tournament is nondegenerate for algebraically independent numbers in the place of the variables. -/
theorem radical_eq_bot {K : Type} [Field K] [Algebra (ZMod 2) K] {x : V → K} (hx : AlgebraicIndependent (ZMod 2) x) (hL : IsTournament L) {A B : ℕ}
    (hN : A + B + 1 = Fintype.card V) : radical x L A B = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  exact (conjecture_D_weights hx (isWeight_arcWeight hL) hN).1 f fun g => (localForm_eq_arcWeight x f g).symm.trans (hf g)

/-- The variables are algebraically independent. -/
theorem var_independent (V : Type) : AlgebraicIndependent (ZMod 2) (var : V → RatFun V) := by
  have h : (MvPolynomial.aeval var : MvPolynomial V (ZMod 2) →ₐ[ZMod 2] RatFun V) =
      IsScalarTower.toAlgHom (ZMod 2) (MvPolynomial V (ZMod 2)) (RatFun V) := MvPolynomial.algHom_ext fun p => MvPolynomial.aeval_X _ p
  unfold AlgebraicIndependent
  rw [h]
  exact IsFractionRing.injective (MvPolynomial V (ZMod 2)) (RatFun V)

/-- The same for different variables from a larger set of variables. -/
theorem radical_var_eq_bot {W : Type} {j : V → W} (hj : Function.Injective j) (hL : IsTournament L) {A B : ℕ} (hN : A + B + 1 = Fintype.card V) :
    radical (fun p => (var (j p) : RatFun W)) L A B = ⊥ := radical_eq_bot ((var_independent W).comp j hj) hL hN

/-- The form in the statement of the conjecture. In characteristic two sums and differences are the same. -/
theorem form_eq_localForm (L : V → V → Prop) {m n : ℕ} (f g : Fin m → Fin n → RatFun V) : form L f g = localForm var L f g := by
  have h1 : ∀ p : V, weight p = nodeWeight var p := fun p => by
    unfold weight nodeWeight
    exact congrArg _ (prod_congr rfl fun q _ => (CharTwo.sub_eq_add _ _).symm)
  unfold form localForm
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  rw [h1, h1, CharTwo.sub_eq_add]
  by_cases h : p = q
  · rw [h, CharTwo.add_self_eq_zero]; simp
  · simp only [ne_eq, h, not_false_iff, true_and]

/-- **Conjecture D of Schulze,** for every tournament and all degrees. -/
theorem conjecture_D {V : Type} [Fintype V] {L : V → V → Prop} (hL : IsTournament L) {A B : ℕ} (hN : A + B + 1 = Fintype.card V) :
    (∀ f : Fin A → Fin B → RatFun V, (∀ g, form L f g = 0) → f = 0) ∧ ∀ g : Fin A → Fin B → RatFun V, (∀ f, form L f g = 0) → g = 0 := by
  simp only [form_eq_localForm, localForm_eq_arcWeight]
  exact conjecture_D_weights (var_independent V) (isWeight_arcWeight hL) hN

end ConjectureD
