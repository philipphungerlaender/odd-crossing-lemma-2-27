module

public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import ConjectureD.Matrix
public import ConjectureD.TwoSystems

/-!
# A solution with coefficients that do not change under translations

If the determinant of the matrix of the form is zero, then there is a polynomial in the radical whose coefficients are polynomials in the differences of the variables
(`Inv`). We divide it by the largest possible power of `X - Y`. The weights `ρ p q` are elements of a field `F₀`. For a tournament this is the field with two elements.
-/

@[expose] public section

noncomputable section
open Polynomial Finset Matrix
open scoped Classical BigOperators

namespace ConjectureD

/-- The polynomials in the variables `X v`, `v ∈ V`, over the field `F₀`. -/
abbrev P1 (F₀ V : Type) [Field F₀] : Type := MvPolynomial V F₀

/-- The field of the rational functions in these variables. -/
abbrev K1 (F₀ V : Type) [Field F₀] : Type := FractionRing (P1 F₀ V)

variable {F₀ V : Type} [Field F₀]

instance [CharP F₀ 2] : CharP (P1 F₀ V) 2 := charP_of_injective_ringHom (MvPolynomial.C_injective V F₀) 2

instance [CharP F₀ 2] : CharP (K1 F₀ V) 2 := charP_of_injective_algebraMap (IsFractionRing.injective (P1 F₀ V) (K1 F₀ V)) 2

/-- The translation by the variable `X o`. -/
def shiftHom (o : V) : P1 F₀ V →+* P1 F₀ V := (MvPolynomial.aeval fun p => MvPolynomial.X p + MvPolynomial.X o).toRingHom

theorem shiftHom_X (o p : V) : shiftHom o (MvPolynomial.X p : P1 F₀ V) = MvPolynomial.X p + MvPolynomial.X o := MvPolynomial.aeval_X _ p

theorem shiftHom_C (o : V) (r : F₀) : shiftHom o (MvPolynomial.C r : P1 F₀ V) = MvPolynomial.C r := MvPolynomial.aeval_C _ r

variable (F₀) in
/-- The polynomials in the differences `X p - X o`. -/
def Inv (o : V) : Subring (P1 F₀ V) := (shiftHom o).range

variable {o : V}

/-- The value of a polynomial in two variables with coefficients in `Inv F₀ o`. -/
def evHom {R : Type} [CommRing R] (o : V) (g : P1 F₀ V →+* R) (y z : R) : (Inv F₀ o)[X][X] →+* R :=
  eval₂RingHom (eval₂RingHom (g.comp (Inv F₀ o).subtype) z) y

theorem evHom_comp {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (g : P1 F₀ V →+* R) (y z : R) (h : (Inv F₀ o)[X][X]) :
    φ (evHom o g y z h) = evHom o (φ.comp g) (φ y) (φ z) h := by
  have h1 : φ.comp (evHom o g y z) = evHom o (φ.comp g) (φ y) (φ z) := by
    apply Polynomial.ringHom_ext
    · intro r
      simp only [evHom, RingHom.comp_apply, coe_eval₂RingHom, eval₂_C]
      rw [hom_eval₂]; rfl
    · simp [evHom]
  exact RingHom.congr_fun h1 h

theorem evHom_congr {R : Type} [CommRing R] {g g' : P1 F₀ V →+* R} (h : g.comp (shiftHom o) = g'.comp (shiftHom o)) (y z : R) :
    evHom o g y z = evHom o g' y z := by
  have h1 : g.comp (Inv F₀ o).subtype = g'.comp (Inv F₀ o).subtype := by
    ext ⟨_, r, rfl⟩
    exact RingHom.congr_fun h r
  rw [evHom, h1]; rfl

/-- The coefficients in a field. -/
def coe2 {F : Type} [Field F] (o : V) (g : P1 F₀ V →+* F) : (Inv F₀ o)[X][X] →+* F[X][X] := mapRingHom (mapRingHom (g.comp (Inv F₀ o).subtype))

theorem at2_coe2 {F : Type} [Field F] (g : P1 F₀ V →+* F) (y z : F) (h : (Inv F₀ o)[X][X]) : at2 y z (coe2 o g h) = evHom o g y z h := by
  have h1 : ((at2 y z : F[X][X] →ₐ[F] F) : F[X][X] →+* F).comp (coe2 o g) = evHom o g y z := by
    apply Polynomial.ringHom_ext
    · intro r
      simp only [evHom, coe2, RingHom.comp_apply, coe_eval₂RingHom, eval₂_C, coe_mapRingHom, map_C, RingHom.coe_coe]
      rw [← eval_atA, atA_apply, eval_C, eval_map]
    · simp [evHom, coe2, at2_X]
  exact RingHom.congr_fun h1 h

section Solution

variable [Fintype V] {ρ : V → V → F₀}

/-- The polynomial with the coefficients `w`. -/
def mkPoly {R : Type} [CommRing R] {A B : ℕ} (w : Fin A × Fin B → R) : R[X][X] := ∑ t, monomial (t.1 : ℕ) (monomial (t.2 : ℕ) (w t))

omit [Fintype V] in
theorem coe2_mkPoly {F : Type} [Field F] (g : P1 F₀ V →+* F) {A B : ℕ} (w : Fin A × Fin B → Inv F₀ o) :
    coe2 o g (mkPoly w) = toPoly A B fun i j => g (w (i, j) : P1 F₀ V) := by
  change _ = ∑ a : Fin A, ∑ b : Fin B, monomial (a : ℕ) (monomial (b : ℕ) (g (w (a, b) : P1 F₀ V)))
  rw [mkPoly, map_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp [coe2]

theorem mkPoly_ne_zero {R : Type} [CommRing R] {A B : ℕ} {w : Fin A × Fin B → R} (hw : w ≠ 0) : mkPoly w ≠ 0 := by
  intro h
  apply hw
  funext s
  have h1 := congrArg (fun P : R[X][X] => (P.coeff s.1).coeff s.2) h
  simp only [mkPoly, finsetSum_coeff, coeff_zero] at h1
  rw [sum_eq_single s] at h1
  · simpa using h1
  · intro t _ ht
    rw [coeff_monomial, Finsupp.single_apply]
    split_ifs with h2
    · rw [coeff_monomial, Finsupp.single_apply, ite_eq_right]
      exact fun h3 => ht (Prod.ext (Fin.ext h2.symm) (Fin.ext h3.symm))
    · exact coeff_zero _
  · intro h'; exact absurd (mem_univ _) h'

/-- **The solution.** If the determinant is zero, then there is a polynomial `h` with coefficients in `Inv F₀ o` that is not divisible by `X - Y` and has the following property.
For all systems of different nodes in a field of characteristic two, the polynomial `h` with these nodes is orthogonal to all polynomials whose degrees are larger by `k`, with
the factor `(x + y) ^ (k + 1)`. -/
theorem exists_solution [CharP F₀ 2] (A B : ℕ) (o : V) (hdet : (polyMatrix ρ A B).det = 0) :
    ∃ (k a b : ℕ) (h : (Inv F₀ o)[X][X]), 1 ≤ a ∧ 1 ≤ b ∧ a + k = A ∧ b + k = B ∧ h.eval X ≠ 0 ∧
      ∀ (F : Type) [Field F] [CharP F 2] (g : P1 F₀ V →+* F), Function.Injective (fun p => g (MvPolynomial.X p)) →
        ∃ H ∈ Bi F a b, (∀ x y, at2 x y H = evHom o g (x + g (MvPolynomial.X o)) (y + g (MvPolynomial.X o)) h) ∧
          Sol (fun p q => g (MvPolynomial.C (ρ p q))) k a b (fun p => g (MvPolynomial.X p)) H := by
  let M : Matrix (Fin A × Fin B) (Fin A × Fin B) (Inv F₀ o) := (polyMatrix ρ A B).map (shiftHom o).rangeRestrict
  have hM : M.det = 0 := by
    change ((shiftHom o).rangeRestrict.mapMatrix (polyMatrix ρ A B)).det = 0
    rw [← RingHom.map_det, hdet, map_zero]
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hM
  have hP0 : mkPoly w ≠ 0 := mkPoly_ne_zero hw0
  obtain ⟨Q, hQ, hQ'⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd (mkPoly w) hP0 (X : (Inv F₀ o)[X])
  set k := rootMultiplicity (X : (Inv F₀ o)[X]) (mkPoly w) with hk
  have hQe : Q.eval X ≠ 0 := fun h0 => hQ' (dvd_iff_isRoot.mpr h0)
  have hQ0 : Q ≠ 0 := fun h0 => hQe (by rw [h0, eval_zero])
  -- the coefficients in a field
  have key : ∀ (F : Type) [Field F] [CharP F 2] (g : P1 F₀ V →+* F), coe2 o g Q ∈ Bi F (A - k) (B - k) := by
    intro F _ _ g
    refine bi_div_pow k (P := coe2 o g (mkPoly w)) ?_ ?_
    · rw [coe2_mkPoly]; exact toPoly_mem _
    · conv_lhs => rw [hQ]
      simp [coe2]
  have hinj : Function.Injective (coe2 o (algebraMap (P1 F₀ V) (K1 F₀ V))) := by
    refine map_injective _ (map_injective _ ?_)
    exact (IsFractionRing.injective (P1 F₀ V) (K1 F₀ V)).comp Subtype.val_injective
  have hab : 1 ≤ A - k ∧ 1 ≤ B - k := by
    have h1 := key (K1 F₀ V) (algebraMap (P1 F₀ V) (K1 F₀ V))
    have h2 : coe2 o (algebraMap (P1 F₀ V) (K1 F₀ V)) Q ≠ 0 := fun h0 => hQ0 (hinj (h0.trans (map_zero _).symm))
    constructor <;> by_contra hc <;> refine h2 ?_
    · exact AddMonoidAlgebra.ext (Finsupp.ext fun m => h1.1 m (by omega))
    · exact AddMonoidAlgebra.ext (Finsupp.ext fun m => AddMonoidAlgebra.ext (Finsupp.ext fun n => h1.2 m n (by omega)))
  refine ⟨k, A - k, B - k, Q, hab.1, hab.2, by omega, by omega, hQe, fun F _ _ g hg => ?_⟩
  obtain ⟨H, hH, hH'⟩ := bi_shift (key F g) (g (MvPolynomial.X o))
  refine ⟨H, hH, fun x y => by rw [hH', at2_coe2], fun G hG => ?_⟩
  rw [show A - k + k = A by omega, show B - k + k = B by omega] at hG
  set c : F := g (MvPolynomial.X o) with hc
  set y : V → F := fun p => g (MvPolynomial.X p) with hy
  have hcc : ∀ u : F, u + c + c = u := fun u => by rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have hy1 : Function.Injective fun p => y p + c := fun p q h => hg (add_right_cancel h)
  have hψ : ∀ p, (g.comp (shiftHom o)) (MvPolynomial.X p) = y p + c := fun p => by rw [RingHom.comp_apply, shiftHom_X, map_add]
  set ρ' : V → V → F := fun p q => g (MvPolynomial.C (ρ p q)) with hρ'
  have hψ' : (fun p q => (g.comp (shiftHom o)) (MvPolynomial.C (ρ p q))) = ρ' := by
    funext p q; rw [RingHom.comp_apply, shiftHom_C]
  -- the vector is orthogonal to all others for the translated nodes
  obtain ⟨δ, hδ, hMδ⟩ := polyMatrix_map ρ (g.comp (shiftHom o)) hψ hy1 A B
  rw [hψ'] at hMδ
  have h1 : ∀ R : Fin A → Fin B → F, pairForm (fun p => y p + c) ρ' (fun i j => g (w (i, j) : P1 F₀ V)) R = 0 := by
    intro R
    rw [pairForm_eq_matrix]
    have h2 : wMatrix ρ' (nodeWeight fun p => y p + c) (fun p => y p + c) A B *ᵥ (fun t : Fin A × Fin B => g (w (t.1, t.2) : P1 F₀ V)) = 0 := by
      have h3 : ((polyMatrix ρ A B).map (g.comp (shiftHom o))) *ᵥ (fun t => g (w t : P1 F₀ V)) = 0 := by
        funext s
        have h4 := RingHom.map_mulVec (g.comp (Inv F₀ o).subtype) M w s
        rw [hw] at h4
        exact h4.symm.trans (map_zero (g.comp (Inv F₀ o).subtype))
      rw [hMδ, Matrix.smul_mulVec] at h3
      exact (smul_eq_zero.mp h3).resolve_left hδ
    rw [h2]
    simp
  obtain ⟨G', hG', hG''⟩ := bi_shift hG c
  have h5 := pairSum_eq_zero h1 hG'
  rw [← coe2_mkPoly, hQ] at h5
  refine Eq.trans ?_ h5
  unfold pairSum
  rw [nodeWeight_shift]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => congrArg _ ?_
  have h6 : ∀ u v : F, at2 u v (coe2 o g ((X - C X) ^ k * Q)) = (u - v) ^ k * at2 u v (coe2 o g Q) := by
    intro u v
    rw [map_mul, map_mul, map_pow, map_pow]
    congr 2
    simp [coe2, at2_X, at2_CX]
  beta_reduce
  rw [h6, hG'', hcc, hcc, hH', add_sub_add_right_eq_sub, CharTwo.sub_eq_add]
  ring

end Solution

end ConjectureD
