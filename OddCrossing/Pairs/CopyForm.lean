import OddCrossing.Pairs.BlockRank
import OddCrossing.Tournament.MomentSystems

/-! **The form for two groups of copies.** The edges of a bipartite graph have copies in two groups. For every tail `v` we use families of
polynomials for the copies of the edges at `v` in the first group, and special families for the copies in the second group. The form that belongs to
the matrix of the pairs of edges has a small rank, because the matrix is a sum of terms that depend only on one endpoint of one of the two edges. The rank
is even smaller, because the sums of the polynomials at the heads of the first group satisfy the same linear equations as the families, and some
functionals for the heads of the second group vanish on all special families. The inequality for the ranks of the blocks gives a lower bound for the
number of pairs with an entry different from zero. -/

set_option linter.unusedSectionVars false

noncomputable section
open Finset Module
open scoped Classical BigOperators

namespace OddCrossing

section Values

variable {K : Type} [Field K]

/-- The value at `x` of the polynomial with the given coefficients. -/
def evalCoeff {m : ℕ} (x : K) : (Fin m → K) →ₗ[K] K := ∑ d : Fin m, x ^ (d : ℕ) • LinearMap.proj d

theorem evalCoeff_apply {m : ℕ} (x : K) (w : Fin m → K) : evalCoeff x w = ∑ d : Fin m, x ^ (d : ℕ) * w d := by
  rw [evalCoeff, LinearMap.sum_apply]; rfl

/-- A polynomial with many zeros is zero. -/
theorem eq_zero_of_evalCoeff {ι : Type} [Fintype ι] {x : ι → K} (hx : Function.Injective x) {m : ℕ} (hm : m ≤ Fintype.card ι) {w : Fin m → K}
    (h : ∀ i, evalCoeff (x i) w = 0) : w = 0 := by
  obtain ⟨e⟩ : Nonempty (Fin m ↪ ι) := Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin])
  have h1 : Matrix.mulVec (Matrix.vandermonde fun j => x (e j)) w = 0 := funext fun j => by
    have h2 := h (e j)
    rw [evalCoeff_apply] at h2
    exact h2
  exact Matrix.eq_zero_of_mulVec_eq_zero (Matrix.det_vandermonde_ne_zero_iff.mpr fun i j hij => e.injective (hx hij)) h1

end Values

section Form

variable {K I I' : Type} [Field K] [Fintype I] [Fintype I']

/-- The values of the form with the matrix `C` for a family `w` of polynomials of degree less than `Qb` for the first group and the special
families `l g * x g ^ c * T ^ k` for the second group. -/
def pairForm (t : I → K) (x l : I' → K) (C : I → I' → K) (Qa Qb N : ℕ) : (I → Fin Qb → K) →ₗ[K] (Fin N → Fin Qa → K) :=
  LinearMap.pi fun c => LinearMap.pi fun k => ∑ g, ∑ f, (l g * x g ^ (c : ℕ) * C f g * t f ^ (k : ℕ)) • (evalCoeff (x g)).comp (LinearMap.proj f)

variable {t : I → K} {x l : I' → K} {C C' : I → I' → K} {Qa Qb N : ℕ}

theorem pairForm_apply (w : I → Fin Qb → K) (c : Fin N) (k : Fin Qa) :
    pairForm t x l C Qa Qb N w c k = ∑ g, ∑ f, l g * x g ^ (c : ℕ) * C f g * t f ^ (k : ℕ) * evalCoeff (x g) (w f) := by
  rw [pairForm, LinearMap.pi_apply, LinearMap.pi_apply, LinearMap.sum_apply]
  refine sum_congr rfl fun g _ => ?_
  rw [LinearMap.sum_apply]
  rfl

/-- For families with vanishing moments, terms of the matrix that depend only on one of the two edges do not matter. -/
theorem pairForm_congr (hl : ∀ c < N, ∀ d < Qb, ∑ g, l g * x g ^ (c + d) = 0) (p : I' → K) (q : I → K)
    (hC : ∀ f g, C f g = C' f g + p g + q f) {w : I → Fin Qb → K} (hw : w ∈ momSol t (fun _ => ⊤) (fun _ => ⊥) Qa) :
    pairForm t x l C Qa Qb N w = pairForm t x l C' Qa Qb N w := by
  have hw' : ∀ k < Qa, ∑ f, t f ^ k • w f = 0 := (mem_momSol.mp hw).2
  funext c k
  rw [pairForm_apply, pairForm_apply]
  have h1 : ∑ g, ∑ f, l g * x g ^ (c : ℕ) * p g * t f ^ (k : ℕ) * evalCoeff (x g) (w f) = 0 := by
    refine sum_eq_zero fun g _ => ?_
    have h2 := congrArg (evalCoeff (x g)) (hw' k k.isLt)
    rw [map_sum, map_zero] at h2
    calc _ = l g * x g ^ (c : ℕ) * p g * ∑ f, evalCoeff (x g) (t f ^ (k : ℕ) • w f) := by
          rw [mul_sum]
          refine sum_congr rfl fun f _ => ?_
          rw [map_smul, smul_eq_mul]; ring
      _ = 0 := by rw [h2, mul_zero]
  have h3 : ∑ g, ∑ f, l g * x g ^ (c : ℕ) * q f * t f ^ (k : ℕ) * evalCoeff (x g) (w f) = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun f _ => ?_
    calc _ = ∑ g, ∑ d, q f * t f ^ (k : ℕ) * w f d * (l g * x g ^ ((c : ℕ) + d)) := by
          refine sum_congr rfl fun g _ => ?_
          rw [evalCoeff_apply, mul_sum]
          refine sum_congr rfl fun d _ => ?_
          rw [pow_add]; ring
      _ = 0 := by
          rw [sum_comm]
          refine sum_eq_zero fun d _ => ?_
          rw [← mul_sum, hl c c.isLt d d.isLt, mul_zero]
  have h4 : ∀ g f, l g * x g ^ (c : ℕ) * C f g * t f ^ (k : ℕ) * evalCoeff (x g) (w f) =
      l g * x g ^ (c : ℕ) * C' f g * t f ^ (k : ℕ) * evalCoeff (x g) (w f) + l g * x g ^ (c : ℕ) * p g * t f ^ (k : ℕ) * evalCoeff (x g) (w f) +
        l g * x g ^ (c : ℕ) * q f * t f ^ (k : ℕ) * evalCoeff (x g) (w f) := fun g f => by rw [hC]; ring
  rw [sum_congr rfl fun g _ => sum_congr rfl fun f _ => h4 g f]
  simp only [sum_add_distrib]
  rw [h1, h3, add_zero, add_zero]

/-- The rank of the form is at most the number of the entries that are not zero. -/
theorem finrank_map_pairForm_le (S : Submodule K (I → Fin Qb → K)) :
    finrank K (S.map (pairForm t x l C Qa Qb N)) ≤ #{p : I × I' | C p.1 p.2 ≠ 0} := by
  let φ : (I → Fin Qb → K) →ₗ[K] ({p : I × I' // C p.1 p.2 ≠ 0} → K) :=
    LinearMap.pi fun p => (evalCoeff (x p.val.2)).comp (LinearMap.proj p.val.1)
  let ψ : ({p : I × I' // C p.1 p.2 ≠ 0} → K) →ₗ[K] (Fin N → Fin Qa → K) :=
    LinearMap.pi fun c => LinearMap.pi fun k => ∑ p, (l p.val.2 * x p.val.2 ^ (c : ℕ) * C p.val.1 p.val.2 * t p.val.1 ^ (k : ℕ)) • LinearMap.proj p
  have h1 : pairForm t x l C Qa Qb N = ψ.comp φ := by
    refine LinearMap.ext fun w => funext fun c => funext fun k => ?_
    rw [pairForm_apply, LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.pi_apply, LinearMap.sum_apply, sum_comm]
    change _ = ∑ p : {p : I × I' // C p.1 p.2 ≠ 0}, l p.val.2 * x p.val.2 ^ (c : ℕ) * C p.val.1 p.val.2 * t p.val.1 ^ (k : ℕ) * evalCoeff (x p.val.2) (w p.val.1)
    rw [← Fintype.sum_prod_type' fun f g => l g * x g ^ (c : ℕ) * C f g * t f ^ (k : ℕ) * evalCoeff (x g) (w f)]
    rw [← sum_filter_add_sum_filter_not univ (fun p : I × I' => C p.1 p.2 ≠ 0), sum_eq_zero (s := univ.filter fun p : I × I' => ¬C p.1 p.2 ≠ 0) fun p hp => by
      rw [not_not.mp (mem_filter.mp hp).2]; ring, add_zero]
    exact (sum_subtype_eq_sum_filter (s := univ) (p := fun p : I × I' => C p.1 p.2 ≠ 0)
      fun p => l p.2 * x p.2 ^ (c : ℕ) * C p.1 p.2 * t p.1 ^ (k : ℕ) * evalCoeff (x p.2) (w p.1)).symm.trans (by rw [subtype_univ])
  rw [h1, Submodule.map_comp]
  refine (Submodule.finrank_mono LinearMap.map_le_range).trans ((LinearMap.finrank_range_le ψ).trans (le_of_eq ?_))
  rw [finrank_fintype_fun_eq_card, Fintype.card_subtype]

end Form

section Heads

variable {K Ha Hb : Type} [Field K] [Fintype Ha] [Fintype Hb]

/-- The moments of the sums at the heads of the first group. -/
def headMoment (t : Ha → K) (Qa Qb : ℕ) : (Ha × Fin Qb ⊕ Hb × Fin Qa → K) →ₗ[K] (Fin Qb → Fin Qa → K) :=
  LinearMap.pi fun d => LinearMap.pi fun k => ∑ h, t h ^ (k : ℕ) • LinearMap.proj (R := K) (φ := fun _ : Ha × Fin Qb ⊕ Hb × Fin Qa => K) (Sum.inl (h, d))

theorem headMoment_apply (t : Ha → K) (Qa Qb : ℕ) (z : Ha × Fin Qb ⊕ Hb × Fin Qa → K) (d : Fin Qb) (k : Fin Qa) :
    headMoment t Qa Qb z d k = ∑ h, t h ^ (k : ℕ) * z (Sum.inl (h, d)) := by
  rw [headMoment, LinearMap.pi_apply, LinearMap.pi_apply, LinearMap.sum_apply]; rfl

theorem range_headMoment {t : Ha → K} (ht : Function.Injective t) {Qa Qb : ℕ} (hQ : Qa ≤ Fintype.card Ha) :
    LinearMap.range (headMoment (Hb := Hb) t Qa Qb) = ⊤ := by
  rw [LinearMap.range_eq_top]
  intro y
  obtain ⟨e⟩ : Nonempty (Fin Qa ↪ Ha) := Function.Embedding.nonempty_of_card_le (by rwa [Fintype.card_fin])
  let M : Matrix (Fin Qa) (Fin Qa) K := (Matrix.vandermonde fun j => t (e j)).transpose
  have hM : IsUnit M.det := by
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr fun i j hij => e.injective (ht hij))
  let w : Fin Qb → Fin Qa → K := fun d => Matrix.mulVec M⁻¹ (y d)
  have hw : ∀ (d : Fin Qb) (k : Fin Qa), ∑ j, t (e j) ^ (k : ℕ) * w d j = y d k := by
    intro d k
    have h1 : Matrix.mulVec M (w d) = y d := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM, Matrix.one_mulVec]
    exact congrFun h1 k
  refine ⟨Sum.elim (fun p => ∑ j, if e j = p.1 then w p.2 j else 0) fun _ => 0, funext fun d => funext fun k => ?_⟩
  rw [headMoment_apply, ← hw d k]
  simp only [Sum.elim_inl, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by rw [sum_ite_eq univ (e j), ite_eq_left (mem_univ _)]

theorem finrank_ker_headMoment {t : Ha → K} (ht : Function.Injective t) {Qa Qb : ℕ} (hQ : Qa ≤ Fintype.card Ha) :
    (finrank K (LinearMap.ker (headMoment (Hb := Hb) t Qa Qb)) : ℝ) = Fintype.card Ha * Qb + Fintype.card Hb * Qa - Qa * Qb := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (headMoment (Hb := Hb) t Qa Qb)
  rw [range_headMoment ht hQ, finrank_top, finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin, finrank_pi_fintype] at h1
  simp only [finrank_fintype_fun_eq_card, Fintype.card_fin, sum_const, card_univ, smul_eq_mul] at h1
  have h2 : (Qb * Qa + finrank K (LinearMap.ker (headMoment (Hb := Hb) t Qa Qb)) : ℝ) = Fintype.card Ha * Qb + Fintype.card Hb * Qa := by exact_mod_cast h1
  linarith

/-- The values of polynomials at the heads of the second group. -/
def valueMap (x : Hb → K) (Qa Qb : ℕ) : (Fin Qa → Fin Qb → K) →ₗ[K] (Ha × Fin Qb ⊕ Hb × Fin Qa → K) :=
  LinearMap.pi (Sum.elim (fun _ => 0) fun p => (evalCoeff (x p.1)).comp (LinearMap.proj (R := K) (φ := fun _ : Fin Qa => Fin Qb → K) p.2))

theorem valueMap_inl (x : Hb → K) (Qa Qb : ℕ) (y : Fin Qa → Fin Qb → K) (p : Ha × Fin Qb) : valueMap x Qa Qb y (Sum.inl p) = 0 := by
  rw [valueMap, LinearMap.pi_apply, Sum.elim_inl]; rfl

theorem valueMap_inr (x : Hb → K) (Qa Qb : ℕ) (y : Fin Qa → Fin Qb → K) (p : Hb × Fin Qa) :
    valueMap (Ha := Ha) x Qa Qb y (Sum.inr p) = evalCoeff (x p.1) (y p.2) := by
  rw [valueMap, LinearMap.pi_apply, Sum.elim_inr]; rfl

theorem finrank_range_valueMap {x : Hb → K} (hx : Function.Injective x) {Qa Qb : ℕ} (hQ : Qb ≤ Fintype.card Hb) :
    (finrank K (LinearMap.range (valueMap (Ha := Ha) x Qa Qb)) : ℝ) = Qa * Qb := by
  have h1 : Function.Injective (valueMap (Ha := Ha) x Qa Qb) := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    funext k
    refine eq_zero_of_evalCoeff hx hQ fun i => ?_
    rw [← valueMap_inr (Ha := Ha) x Qa Qb y (i, k), hy]; rfl
  rw [LinearMap.finrank_range_of_inj h1, finrank_pi_fintype]
  simp only [finrank_fintype_fun_eq_card, Fintype.card_fin, sum_const, card_univ, smul_eq_mul]
  push_cast; rfl

end Heads

section Rank

variable {K I I' : Type} [Field K] [Fintype I] [Fintype I'] {γ : ℕ}

theorem pairForm_add (t : I → K) (x l : I' → K) (C C' : I → I' → K) (Qa Qb N : ℕ) (w : I → Fin Qb → K) :
    pairForm t x l (fun f g => C f g + C' f g) Qa Qb N w = pairForm t x l C Qa Qb N w + pairForm t x l C' Qa Qb N w := by
  funext c k
  rw [Pi.add_apply, Pi.add_apply, pairForm_apply, pairForm_apply, pairForm_apply, ← sum_add_distrib]
  refine sum_congr rfl fun g _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun f _ => by ring

/-- The moments of the families with the weights `y i`. -/
def weightMap (t : I → K) (y : Fin γ → I → K) (Qa Qb : ℕ) : (I → Fin Qb → K) →ₗ[K] (Fin γ × Fin Qb × Fin Qa → K) :=
  LinearMap.pi fun p => ∑ f, (y p.1 f * t f ^ (p.2.2 : ℕ)) • (LinearMap.proj (R := K) (φ := fun _ : Fin Qb => K) p.2.1).comp
    (LinearMap.proj (R := K) (φ := fun _ : I => Fin Qb → K) f)

theorem weightMap_apply (t : I → K) (y : Fin γ → I → K) (Qa Qb : ℕ) (w : I → Fin Qb → K) (p : Fin γ × Fin Qb × Fin Qa) :
    weightMap t y Qa Qb w p = ∑ f, y p.1 f * t f ^ (p.2.2 : ℕ) * w f p.2.1 := by
  rw [weightMap, LinearMap.pi_apply, LinearMap.sum_apply]; rfl

/-- The special families for the second group, as functionals on these moments. -/
def weightTest (x l : I' → K) (z : Fin γ → I' → K) (Qa Qb N : ℕ) : (Fin γ × Fin Qb × Fin Qa → K) →ₗ[K] (Fin N → Fin Qa → K) :=
  LinearMap.pi fun c => LinearMap.pi fun k => ∑ g, ∑ i, ∑ d : Fin Qb, (l g * x g ^ (c : ℕ) * z i g * x g ^ (d : ℕ)) •
    LinearMap.proj (R := K) (φ := fun _ : Fin γ × Fin Qb × Fin Qa => K) (i, d, k)

theorem weightTest_apply (x l : I' → K) (z : Fin γ → I' → K) (Qa Qb N : ℕ) (v : Fin γ × Fin Qb × Fin Qa → K) (c : Fin N) (k : Fin Qa) :
    weightTest x l z Qa Qb N v c k = ∑ g, ∑ i, ∑ d : Fin Qb, l g * x g ^ (c : ℕ) * z i g * x g ^ (d : ℕ) * v (i, d, k) := by
  rw [weightTest, LinearMap.pi_apply, LinearMap.pi_apply, LinearMap.sum_apply]
  refine sum_congr rfl fun g _ => ?_
  rw [LinearMap.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [LinearMap.sum_apply]
  rfl

/-- **The part of the form that belongs to a matrix of small rank goes through a space of small dimension.** -/
theorem weightTest_weightMap (t : I → K) (x l : I' → K) (y : Fin γ → I → K) (z : Fin γ → I' → K) (Qa Qb N : ℕ) (w : I → Fin Qb → K) :
    weightTest x l z Qa Qb N (weightMap t y Qa Qb w) = pairForm t x l (fun f g => ∑ i, y i f * z i g) Qa Qb N w := by
  funext c k
  rw [weightTest_apply, pairForm_apply]
  refine sum_congr rfl fun g _ => ?_
  have h1 : ∀ f, l g * x g ^ (c : ℕ) * (∑ i, y i f * z i g) * t f ^ (k : ℕ) * evalCoeff (x g) (w f) =
      ∑ i, ∑ d : Fin Qb, l g * x g ^ (c : ℕ) * z i g * x g ^ (d : ℕ) * (y i f * t f ^ (k : ℕ) * w f d) := by
    intro f
    rw [evalCoeff_apply]
    calc _ = (∑ i, y i f * z i g) * (l g * x g ^ (c : ℕ) * t f ^ (k : ℕ) * ∑ d : Fin Qb, x g ^ (d : ℕ) * w f d) := by ring
      _ = _ := by
        rw [sum_mul]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum, mul_sum]
        exact sum_congr rfl fun d _ => by ring
  rw [sum_congr rfl fun (f : I) _ => h1 f, sum_comm (s := (univ : Finset I))]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := (univ : Finset I))]
  refine sum_congr rfl fun d _ => ?_
  rw [weightMap_apply, mul_sum]

/-- The dimension of the product of two subspaces. -/
theorem finrank_prod_submodule {X Y : Type} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y] [FiniteDimensional K X]
    [FiniteDimensional K Y] (S : Submodule K X) (T : Submodule K Y) : finrank K (S.prod T) = finrank K S + finrank K T := by
  let e : (S.prod T) ≃ₗ[K] S × T :=
    { toFun := fun z => (⟨z.1.1, z.2.1⟩, ⟨z.1.2, z.2.2⟩)
      invFun := fun z => ⟨(z.1.1, z.2.1), z.1.2, z.2.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [e.finrank_eq, finrank_prod]

end Rank

section Total

variable {K I I' Ha Hb : Type} [Field K] [Fintype I] [Fintype I'] [Fintype Ha] [Fintype Hb]

/-- The families for the first group with one tail give, for every head of the first group, the sum of the polynomials, and, for every head of the
second group, a functional on polynomials. -/
def headMap (hd : I → Ha) (t : Ha → K) (x : Hb → K) (η : I → Hb → K) (Qa Qb : ℕ) : (I → Fin Qb → K) →ₗ[K] (Ha × Fin Qb ⊕ Hb × Fin Qa → K) :=
  LinearMap.pi (Sum.elim (fun p => ∑ f, (if hd f = p.1 then 1 else 0 : K) • (LinearMap.proj (R := K) (φ := fun _ : Fin Qb => K) p.2).comp
    (LinearMap.proj (R := K) (φ := fun _ : I => Fin Qb → K) f))
    fun p => ∑ f, (η f p.1 * t (hd f) ^ (p.2 : ℕ)) • (evalCoeff (x p.1)).comp (LinearMap.proj f))

theorem headMap_inl (hd : I → Ha) (t : Ha → K) (x : Hb → K) (η : I → Hb → K) (Qa Qb : ℕ) (w : I → Fin Qb → K) (p : Ha × Fin Qb) :
    headMap hd t x η Qa Qb w (Sum.inl p) = ∑ f, (if hd f = p.1 then 1 else 0) * w f p.2 := by
  rw [headMap, LinearMap.pi_apply, Sum.elim_inl, LinearMap.sum_apply]; rfl

theorem headMap_inr (hd : I → Ha) (t : Ha → K) (x : Hb → K) (η : I → Hb → K) (Qa Qb : ℕ) (w : I → Fin Qb → K) (p : Hb × Fin Qa) :
    headMap hd t x η Qa Qb w (Sum.inr p) = ∑ f, η f p.1 * t (hd f) ^ (p.2 : ℕ) * evalCoeff (x p.1) (w f) := by
  rw [headMap, LinearMap.pi_apply, Sum.elim_inr, LinearMap.sum_apply]; rfl

/-- The special families for the second group with one tail, as functionals on the common space. -/
def testMap (hd' : I' → Hb) (t : Ha → K) (x : Hb → K) (l : I' → K) (ω : Ha → I' → K) (Qa Qb N : ℕ) :
    (Ha × Fin Qb ⊕ Hb × Fin Qa → K) →ₗ[K] (Fin N → Fin Qa → K) :=
  LinearMap.pi fun c => LinearMap.pi fun k => ∑ g, (l g * x (hd' g) ^ (c : ℕ)) •
    ((∑ p : Ha × Fin Qb, (ω p.1 g * x (hd' g) ^ (p.2 : ℕ) * t p.1 ^ (k : ℕ)) • LinearMap.proj (Sum.inl p)) + LinearMap.proj (Sum.inr (hd' g, k)))

theorem testMap_apply (hd' : I' → Hb) (t : Ha → K) (x : Hb → K) (l : I' → K) (ω : Ha → I' → K) (Qa Qb N : ℕ) (z : Ha × Fin Qb ⊕ Hb × Fin Qa → K)
    (c : Fin N) (k : Fin Qa) : testMap hd' t x l ω Qa Qb N z c k = ∑ g, l g * x (hd' g) ^ (c : ℕ) *
      (∑ h, ∑ d : Fin Qb, ω h g * x (hd' g) ^ (d : ℕ) * t h ^ (k : ℕ) * z (Sum.inl (h, d)) + z (Sum.inr (hd' g, k))) := by
  rw [testMap, LinearMap.pi_apply, LinearMap.pi_apply, LinearMap.sum_apply]
  refine sum_congr rfl fun g _ => ?_
  rw [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sum_apply, Fintype.sum_prod_type]
  rfl

/-- **The form goes through the common space.** -/
theorem testMap_headMap (hd : I → Ha) (hd' : I' → Hb) (t : Ha → K) (x : Hb → K) (l : I' → K) (ω : Ha → I' → K) (η : I → Hb → K) (Qa Qb N : ℕ)
    (w : I → Fin Qb → K) : testMap hd' t x l ω Qa Qb N (headMap hd t x η Qa Qb w) =
      pairForm (fun f => t (hd f)) (fun g => x (hd' g)) l (fun f g => ω (hd f) g + η f (hd' g)) Qa Qb N w := by
  funext c k
  rw [testMap_apply, pairForm_apply]
  refine sum_congr rfl fun g _ => ?_
  rw [headMap_inr]
  have h1 : ∑ h, ∑ d : Fin Qb, ω h g * x (hd' g) ^ (d : ℕ) * t h ^ (k : ℕ) * headMap hd t x η Qa Qb w (Sum.inl (h, d)) =
      ∑ f, ω (hd f) g * t (hd f) ^ (k : ℕ) * evalCoeff (x (hd' g)) (w f) := by
    calc _ = ∑ h, ∑ f, if hd f = h then ω h g * t h ^ (k : ℕ) * evalCoeff (x (hd' g)) (w f) else 0 := by
          refine sum_congr rfl fun h _ => ?_
          calc _ = ∑ d : Fin Qb, ∑ f, ω h g * x (hd' g) ^ (d : ℕ) * t h ^ (k : ℕ) * ((if hd f = h then 1 else 0) * w f d) :=
                sum_congr rfl fun d _ => by rw [headMap_inl, mul_sum]
            _ = _ := by
              rw [sum_comm]
              refine sum_congr rfl fun f _ => ?_
              split_ifs
              · rw [evalCoeff_apply, mul_sum]
                exact sum_congr rfl fun d _ => by ring
              · exact sum_eq_zero fun d _ => by ring
      _ = _ := by
          rw [sum_comm]
          exact sum_congr rfl fun f _ => by rw [sum_ite_eq univ (hd f), ite_eq_left (mem_univ _)]
  rw [h1, ← sum_add_distrib, mul_sum]
  exact sum_congr rfl fun f _ => by ring

theorem map_eq_map_of_forall {X Y : Type} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y] {S : Submodule K X} {f g : X →ₗ[K] Y}
    (h : ∀ x ∈ S, f x = g x) : S.map f = S.map g := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, (h x hx).symm⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, h x hx⟩

/-- **The lower bound for the number of pairs.** The matrix `C` for the copies of the edges is the sum of terms that depend only on one endpoint of one
of the two edges and of a matrix of rank at most `γ`. If the ranks of the forms for the single tails have the sum `u`, then the number of the pairs
with different tails and an entry that is not zero is at least `α * u - β * d`, where `d = |Ha| * Qb + |Hb| * Qa - (2 - γ) * Qa * Qb` is a bound for
the rank of the whole form. -/
theorem pair_bound {γ : ℕ} {A : Type} [Fintype A] {I I' : A → Type} [∀ v, Fintype (I v)] [∀ v, Fintype (I' v)] {t : Ha → K} {x : Hb → K}
    (ht : Function.Injective t) (hx : Function.Injective x)
    (hd : ∀ v, I v → Ha) (hd' : ∀ v, I' v → Hb) (l : ∀ v, I' v → K) (N : A → ℕ) {Qa Qb : ℕ} (hQa : Qa ≤ Fintype.card Ha) (hQb : Qb ≤ Fintype.card Hb)
    (C : ∀ v v', I v → I' v' → K)
    (ω : ∀ v', Ha → I' v' → K) (η : ∀ v, I v → Hb → K) (p : ∀ _ v', I' v' → K) (q : ∀ v (_ : A), I v → K)
    (y : ∀ v, Fin γ → I v → K) (z : ∀ v', Fin γ → I' v' → K)
    (hl : ∀ v', ∀ c < N v', ∀ d < Qb, ∑ g, l v' g * x (hd' v' g) ^ (c + d) = 0)
    (hC : ∀ v v' f g, C v v' f g = ω v' (hd v f) g + η v f (hd' v' g) + p v v' g + q v v' f + ∑ i, y v i f * z v' i g) {α β u : ℝ} (hα : RankFactors α β)
    (hu : u ≤ ∑ v, (finrank K ((momSol (fun f => t (hd v f)) (fun _ => ⊤) (fun _ => ⊥) Qa).map
      (pairForm (fun f => t (hd v f)) (fun g => x (hd' v g)) (l v) (C v v) Qa Qb (N v))) : ℝ)) :
    α * u - β * (Fintype.card Ha * Qb + Fintype.card Hb * Qa - (2 - γ) * (Qa * Qb)) ≤
      ∑ v, ∑ v' ∈ univ.erase v, (#{p : I v × I' v' | C v v' p.1 p.2 ≠ 0} : ℝ) := by
  let X : ∀ v, Submodule K (I v → Fin Qb → K) := fun v => momSol (fun f => t (hd v f)) (fun _ => ⊤) (fun _ => ⊥) Qa
  let H : ∀ v, (I v → Fin Qb → K) →ₗ[K] (Ha × Fin Qb ⊕ Hb × Fin Qa → K) × (Fin γ × Fin Qb × Fin Qa → K) := fun v =>
    (headMap (hd v) t x (η v) Qa Qb).prod (weightMap (fun f => t (hd v f)) (y v) Qa Qb)
  let P : A → Submodule K ((Ha × Fin Qb ⊕ Hb × Fin Qa → K) × (Fin γ × Fin Qb × Fin Qa → K)) := fun v => (X v).map (H v)
  let Q : ∀ v' : A, (Ha × Fin Qb ⊕ Hb × Fin Qa → K) × (Fin γ × Fin Qb × Fin Qa → K) →ₗ[K] (Fin (N v') → Fin Qa → K) := fun v' =>
    (testMap (hd' v') t x (l v') (ω v') Qa Qb (N v')).coprod (weightTest (fun g => x (hd' v' g)) (l v') (z v') Qa Qb (N v'))
  have h1 : ∀ v v', blockRank P Q v v' = finrank K ((X v).map (pairForm (fun f => t (hd v f)) (fun g => x (hd' v' g)) (l v') (C v v') Qa Qb (N v'))) := by
    intro v v'
    unfold blockRank
    have h2 : (P v).map (Q v') = (X v).map ((Q v').comp (H v)) := (Submodule.map_comp _ _ _).symm
    rw [h2, map_eq_map_of_forall fun w hw => ?_]
    have h3 : (Q v').comp (H v) w = testMap (hd' v') t x (l v') (ω v') Qa Qb (N v') (headMap (hd v) t x (η v) Qa Qb w) +
        weightTest (fun g => x (hd' v' g)) (l v') (z v') Qa Qb (N v') (weightMap (fun f => t (hd v f)) (y v) Qa Qb w) := rfl
    rw [h3, testMap_headMap, weightTest_weightMap, ← pairForm_add]
    exact (pairForm_congr (hl v') (p v v') (q v v') (fun f g => by rw [hC]; ring) hw).symm
  -- the sums at the heads satisfy the equations of the families
  have h₀ : ∀ v, P v ≤ (LinearMap.ker (headMoment (Hb := Hb) t Qa Qb)).prod ⊤ := by
    rintro v _ ⟨w, hw, rfl⟩
    refine ⟨?_, Submodule.mem_top⟩
    change headMap (hd v) t x (η v) Qa Qb w ∈ LinearMap.ker (headMoment (Hb := Hb) t Qa Qb)
    rw [LinearMap.mem_ker]
    funext d k
    rw [headMoment_apply]
    have h2 := congrFun ((mem_momSol.mp hw).2 k k.isLt) d
    rw [Finset.sum_apply] at h2
    change _ = (0 : K)
    calc _ = ∑ h, ∑ f, if hd v f = h then t h ^ (k : ℕ) * w f d else 0 := by
          refine sum_congr rfl fun h _ => ?_
          rw [headMap_inl, mul_sum]
          refine sum_congr rfl fun f _ => ?_
          by_cases h3 : hd v f = h
          · rw [ite_eq_left h3, ite_eq_left h3, one_mul]
          · rw [ite_eq_right h3, ite_eq_right h3, zero_mul, mul_zero]
      _ = ∑ f, t (hd v f) ^ (k : ℕ) * w f d := by
          rw [sum_comm]
          exact sum_congr rfl fun f _ => by rw [sum_ite_eq univ (hd v f), ite_eq_left (mem_univ _)]
      _ = 0 := h2
  have h₁ : ∀ v', (LinearMap.range (valueMap (Ha := Ha) x Qa Qb)).prod ⊥ ≤ LinearMap.ker (Q v') := by
    rintro v' ⟨_, v⟩ ⟨⟨y, rfl⟩, hv⟩
    obtain rfl : v = 0 := hv
    rw [LinearMap.mem_ker, LinearMap.coprod_apply, map_zero, add_zero]
    funext c k
    change testMap (hd' v') t x (l v') (ω v') Qa Qb (N v') (valueMap x Qa Qb y) c k = 0
    rw [testMap_apply]
    calc _ = ∑ g, ∑ d : Fin Qb, y k d * (l v' g * x (hd' v' g) ^ ((c : ℕ) + d)) := by
          refine sum_congr rfl fun g _ => ?_
          rw [valueMap_inr, sum_eq_zero fun h _ => sum_eq_zero fun d _ => by rw [valueMap_inl, mul_zero], zero_add, evalCoeff_apply, mul_sum]
          refine sum_congr rfl fun d _ => ?_
          rw [pow_add]; ring
      _ = 0 := by
          rw [sum_comm]
          exact sum_eq_zero fun d _ => by rw [← mul_sum, hl v' c c.isLt d d.isLt, mul_zero]
  have h₂ : (LinearMap.range (valueMap (Ha := Ha) x Qa Qb)).prod (⊥ : Submodule K (Fin γ × Fin Qb × Fin Qa → K)) ≤
      (LinearMap.ker (headMoment (Hb := Hb) t Qa Qb)).prod ⊤ := by
    refine Submodule.prod_mono ?_ bot_le
    rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker]
    funext d k
    rw [headMoment_apply]
    exact sum_eq_zero fun h _ => by rw [valueMap_inl, mul_zero]
  have h2 := le_sum_blockRank_ne_of_le h₀ h₁ h₂ hα (u := u) (hu.trans (le_of_eq (sum_congr rfl fun v _ => by rw [h1])))
  rw [finrank_prod_submodule, finrank_prod_submodule, finrank_bot, finrank_top, finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at h2
  push_cast at h2
  rw [finrank_ker_headMoment ht hQa, finrank_range_valueMap hx hQb] at h2
  refine le_trans (le_of_eq ?_) (h2.trans (sum_le_sum fun v _ => sum_le_sum fun v' _ => ?_))
  · ring
  · rw [h1]
    exact_mod_cast finrank_map_pairForm_le (X v)

end Total

end OddCrossing
