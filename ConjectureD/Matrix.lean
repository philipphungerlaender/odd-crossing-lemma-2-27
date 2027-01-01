module

public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Tactic.LinearCombination
public import ConjectureD.LocalForm

/-!
The matrix of the form. We multiply it by a common denominator, and then the entries are polynomials in the variables (`polyMatrix`).
-/

@[expose] public section

noncomputable section
open Finset Matrix
open scoped Classical BigOperators

namespace ConjectureD

variable {R S F K ι : Type} [CommRing R] [CommRing S] [Field F] [Field K] [Fintype ι] {m n : ℕ}

/-- The matrix of the form `pairForm` with the weights `ρ i j`, for any numbers `w i` in the place of `nodeWeight`. -/
def wMatrix (ρ : ι → ι → R) (w y : ι → R) (m n : ℕ) : Matrix (Fin m × Fin n) (Fin m × Fin n) R := fun s t =>
  ∑ i, ∑ j, ρ i j * (w i * w j * (y i - y j) * (y i ^ (t.1 : ℕ) * y j ^ (t.2 : ℕ)) * (y j ^ (s.1 : ℕ) * y i ^ (s.2 : ℕ)))

theorem wMatrix_map (φ : R →+* S) (ρ : ι → ι → R) (w y : ι → R) :
    (wMatrix ρ w y m n).map φ = wMatrix (fun i j => φ (ρ i j)) (fun i => φ (w i)) (fun i => φ (y i)) m n := by
  ext s t
  simp only [wMatrix, Matrix.map_apply, map_sum, map_mul, map_sub, map_pow]

theorem wMatrix_smul (δ : R) (ρ : ι → ι → R) (w y : ι → R) : wMatrix ρ (fun i => δ * w i) y m n = δ ^ 2 • wMatrix ρ w y m n := by
  ext s t
  simp only [wMatrix, Matrix.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem pairForm_eq_matrix (x : ι → K) (ρ : ι → ι → K) (P Q : Fin m → Fin n → K) : pairForm x ρ P Q =
    ∑ s : Fin m × Fin n, Q s.1 s.2 * (wMatrix ρ (nodeWeight x) x m n *ᵥ fun t => P t.1 t.2) s := by
  have h : ∀ (f : ι → ι → (Fin m × Fin n) → K) (g : Fin m × Fin n → K),
      ∑ t, (∑ i, ∑ j, f i j t) * g t = ∑ i, ∑ j, ∑ t, f i j t * g t := by
    intro f g
    simp only [sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  rw [pairForm_expand, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => congrArg _ ?_
  refine Eq.trans ?_ (h _ _).symm
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [value, mul_sum, sum_mul]
  refine sum_congr rfl fun a' _ => sum_congr rfl fun b' _ => ?_
  ring

variable (F) in
/-- The products of the differences, as polynomials. -/
def diffProd (k : ι) : MvPolynomial ι F := ∏ j ∈ univ.erase k, (MvPolynomial.X k - MvPolynomial.X j)

/-- The matrix of the form without denominators. -/
def polyMatrix (ρ : ι → ι → F) (m n : ℕ) : Matrix (Fin m × Fin n) (Fin m × Fin n) (MvPolynomial ι F) :=
  wMatrix (fun i j => MvPolynomial.C (ρ i j)) (fun i => ∏ k ∈ univ.erase i, diffProd F k) MvPolynomial.X m n

theorem polyMatrix_map (ρ : ι → ι → F) (ψ : MvPolynomial ι F →+* K) {y : ι → K} (hψ : ∀ i, ψ (MvPolynomial.X i) = y i)
    (hy : Function.Injective y) (m n : ℕ) :
    ∃ δ : K, δ ≠ 0 ∧ (polyMatrix ρ m n).map ψ = δ • wMatrix (fun i j => ψ (MvPolynomial.C (ρ i j))) (nodeWeight y) y m n := by
  have h1 : ∀ k, ψ (diffProd F k) = (nodeWeight y k)⁻¹ := by
    intro k
    rw [diffProd, map_prod, nodeWeight, inv_inv]
    exact prod_congr rfl fun j _ => by rw [map_sub, hψ, hψ]
  have h2 : ∀ k, ψ (diffProd F k) ≠ 0 := fun k => by rw [h1]; exact inv_ne_zero (nodeWeight_ne_zero hy k)
  have h3 : ∀ i, ψ (∏ k ∈ univ.erase i, diffProd F k) = (∏ k, ψ (diffProd F k)) * nodeWeight y i := by
    intro i
    rw [map_prod, ← mul_prod_erase univ (fun k => ψ (diffProd F k)) (mem_univ i), h1 i]
    field_simp [nodeWeight_ne_zero hy i]
  refine ⟨(∏ k, ψ (diffProd F k)) ^ 2, pow_ne_zero 2 (prod_ne_zero_iff.mpr fun k _ => h2 k), ?_⟩
  rw [polyMatrix, wMatrix_map, funext h3, funext hψ, wMatrix_smul]

/-- **The determinant.** If it is different from zero, then the form is nondegenerate for all numbers `ψ (X i)` that are algebraically independent. -/
theorem eq_zero_of_det {ρ : ι → ι → F} (ψ : MvPolynomial ι F →+* K) (hψ : Function.Injective ψ) (h : (polyMatrix ρ m n).det ≠ 0) {P : Fin m → Fin n → K}
    (hP : ∀ Q : Fin m → Fin n → K, pairForm (fun i => ψ (MvPolynomial.X i)) (fun i j => ψ (MvPolynomial.C (ρ i j))) P Q = 0) : P = 0 := by
  obtain ⟨δ, -, h1⟩ := polyMatrix_map ρ ψ (fun _ => rfl) (hψ.comp MvPolynomial.X_injective) m n
  have h2 : wMatrix (fun i j => ψ (MvPolynomial.C (ρ i j))) (nodeWeight fun i => ψ (MvPolynomial.X i)) (fun i => ψ (MvPolynomial.X i)) m n *ᵥ
      (fun t => P t.1 t.2) = 0 := by
    funext s
    have h3 := hP fun a b => if (a, b) = s then 1 else 0
    rw [pairForm_eq_matrix, sum_eq_single s] at h3
    · simpa using h3
    · intro t _ ht; rw [ite_eq_right (by simpa using ht), zero_mul]
    · intro h'; exact absurd (mem_univ s) h'
  have h3 : ((polyMatrix ρ m n).map ψ).det ≠ 0 := by
    change (ψ.mapMatrix (polyMatrix ρ m n)).det ≠ 0
    rw [← RingHom.map_det]
    exact fun h0 => h (hψ (h0.trans (map_zero ψ).symm))
  have h4 := Matrix.eq_zero_of_mulVec_eq_zero h3 (v := fun t => P t.1 t.2) (by rw [h1, Matrix.smul_mulVec, h2, smul_zero])
  funext a b
  exact congrFun h4 (a, b)

end ConjectureD
