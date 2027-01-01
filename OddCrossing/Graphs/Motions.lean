module

public import OddCrossing.Graphs.Vertex

/-!
The chains that satisfy the moment conditions, the motions of a graph, and their dimensions.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
open Finset Module OAI.Paper170
open scoped BigOperators Classical
open OddCrossing.Lines

namespace OddCrossing

variable {𝕜 : Type} [Field 𝕜] [Infinite 𝕜]

variable {V E : Type} {G : Graph V E} [Fintype V] [Fintype E]

variable (G) in
/-- The matrix of the moment conditions of order `r`. -/
def moment (t : V → 𝕜) (r : ℕ) : Matrix (V × Fin (r + 1)) E 𝕜 :=
  fun vc f => endpointSign 𝕜 G vc.1 f * t (other G vc.1 f) ^ (vc.2 : ℕ)

variable (G) in
/-- The chains that satisfy the moment conditions of order `r`. -/
def adm (t : V → 𝕜) (r : ℕ) : Submodule 𝕜 (E → 𝕜) := LinearMap.ker (moment G t r).mulVecLin

omit [Fintype V] in
/-- Multiplication with a symmetric polynomial makes cycles from admissible chains. -/
theorem boundary_of_adm {t : V → 𝕜} {r : ℕ} {z : E → 𝕜} (hz : z ∈ adm G t r) {g : (Fun 𝕜)} (hg : g ∈ Sy 𝕜 r) (v : V) :
    boundary G (fun f => ev G t g f * z f) v = 0 := by
  obtain ⟨p, hp, hpe⟩ := right_mem hg (t v)
  have h1 : ∀ c : Fin (r + 1), ∑ f, endpointSign 𝕜 G v f * t (other G v f) ^ (c : ℕ) * z f = 0 :=
    fun c => congrFun (LinearMap.mem_ker.mp hz) (v, c)
  have h2 : ∀ f, endpointSign 𝕜 G v f * (ev G t g f * z f) =
      ∑ c : Fin (r + 1), p.coeff c * (endpointSign 𝕜 G v f * t (other G v f) ^ (c : ℕ) * z f) := by
    intro f
    by_cases hf : At G v f
    · rw [ev_at hg hf, hpe, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp),
        ← Fin.sum_univ_eq_sum_range (fun c => p.coeff c * t (other G v f) ^ c) (r + 1), sum_mul, mul_sum]
      apply sum_congr rfl; intro c _
      ring
    · rw [endpointSign_eq_zero G v f hf]; simp
  rw [boundary_eq, neg_eq_zero]
  simp_rw [h2]
  rw [sum_comm]
  apply sum_eq_zero; intro c _
  rw [← mul_sum, h1, mul_zero]

variable (G) in
/-- The motions: polynomials at the vertices that agree on the edges. -/
def mot (t : V → 𝕜) (r : ℕ) : Submodule 𝕜 (V → 𝕜 → 𝕜) where
  carrier := {X | (∀ v, X v ∈ Pol 𝕜 r) ∧ ∀ f, X (G.src f) (t (G.dst f)) = X (G.dst f) (t (G.src f))}
  zero_mem' := ⟨fun _ => Submodule.zero_mem _, fun _ => rfl⟩
  add_mem' := by
    rintro X Y ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨fun v => Submodule.add_mem _ (h1 v) (h3 v), fun f => by simp only [Pi.add_apply]; rw [h2, h4]⟩
  smul_mem' := by
    rintro c X ⟨h1, h2⟩
    exact ⟨fun v => Submodule.smul_mem _ _ (h1 v), fun f => by simp only [Pi.smul_apply]; rw [h2]⟩

variable (𝕜) in
/-- The polynomials at the vertices with given coefficients. -/
def coeffs (V : Type) [Fintype V] (r : ℕ) : (V × Fin (r + 1) → 𝕜) →ₗ[𝕜] (V → 𝕜 → 𝕜) where
  toFun Y v u := ∑ c : Fin (r + 1), Y (v, c) * u ^ (c : ℕ)
  map_add' Y Z := by funext v u; simp only [Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' a Y := by funext v u; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum, mul_assoc]

omit [Fintype E] in
theorem mot_le (t : V → 𝕜) (r : ℕ) :
    mot G t r ≤ (LinearMap.ker (moment G t r).transpose.mulVecLin).map (coeffs 𝕜 V r) := by
  rintro X ⟨h1, h2⟩
  choose p hp hpe using h1
  let Y : V × Fin (r + 1) → 𝕜 := fun vc => (p vc.1).coeff vc.2
  have hY : coeffs 𝕜 V r Y = X := by
    funext v u
    change ∑ c : Fin (r + 1), (p v).coeff c * u ^ (c : ℕ) = X v u
    rw [hpe, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hp v)),
      Fin.sum_univ_eq_sum_range (fun c => (p v).coeff c * u ^ c) (r + 1)]
  refine ⟨Y, ?_, hY⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  funext f
  change ∑ vc : V × Fin (r + 1), endpointSign 𝕜 G vc.1 f * t (other G vc.1 f) ^ (vc.2 : ℕ) * Y vc = 0
  rw [Fintype.sum_prod_type]
  have h3 : ∀ v, ∑ c : Fin (r + 1), endpointSign 𝕜 G v f * t (other G v f) ^ (c : ℕ) * Y (v, c) =
      endpointSign 𝕜 G v f * X v (t (other G v f)) := by
    intro v
    rw [← hY]
    change _ = endpointSign 𝕜 G v f * ∑ c : Fin (r + 1), Y (v, c) * t (other G v f) ^ (c : ℕ)
    rw [mul_sum]
    apply sum_congr rfl; intro c _; ring
  simp_rw [h3]
  rw [sum_endpointSign (G := G) f (fun v => X v (t (other G v f))), other_src, other_dst, h2, sub_self]

instance finite_mot (t : V → 𝕜) (r : ℕ) : Module.Finite 𝕜 (mot G t r) :=
  Submodule.finiteDimensional_of_le (mot_le t r)

/-- The dimension of the space of admissible chains. -/
theorem finrank_adm (t : V → 𝕜) (r : ℕ) :
    Fintype.card E + finrank 𝕜 (mot G t r) ≤ finrank 𝕜 (adm G t r) + (r + 1) * Fintype.card V := by
  have h1 := (moment G t r).mulVecLin.finrank_range_add_finrank_ker
  have h2 := (moment G t r).transpose.mulVecLin.finrank_range_add_finrank_ker
  have h3 : finrank 𝕜 (LinearMap.range (moment G t r).transpose.mulVecLin) =
      finrank 𝕜 (LinearMap.range (moment G t r).mulVecLin) := by
    rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin, Matrix.rank_transpose]
  have h4 := (Submodule.finrank_mono (mot_le (G := G) t r)).trans (Submodule.finrank_map_le _ _)
  rw [finrank_pi] at h1 h2
  rw [Fintype.card_prod, Fintype.card_fin] at h2
  have h5 : finrank 𝕜 (adm G t r) = finrank 𝕜 (LinearMap.ker (moment G t r).mulVecLin) := rfl
  rw [h5]
  have h6 : (r + 1) * Fintype.card V = Fintype.card V * (r + 1) := mul_comm _ _
  omega

/-- The restriction of a function of two variables to the vertices. -/
def atVertices (t : V → 𝕜) : (Fun 𝕜) →ₗ[𝕜] (V → 𝕜 → 𝕜) where
  toFun H v := H (t v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The trivial motions. -/
def triv (t : V → 𝕜) (r : ℕ) : Submodule 𝕜 (V → 𝕜 → 𝕜) := (Sy 𝕜 r).map (atVertices t)

omit [Fintype V] [Fintype E] in
theorem triv_le (t : V → 𝕜) (r : ℕ) : triv t r ≤ mot G t r := by
  rintro _ ⟨H, hH, rfl⟩
  exact ⟨fun v => right_mem hH _, fun f => symm_of_mem hH _ _⟩

theorem finrank_triv {t : V → 𝕜} (ht : Function.Injective t) {r : ℕ} (hr : r < Fintype.card V) :
    finrank 𝕜 (triv t r) = finrank 𝕜 (Sy 𝕜 r) := by
  let g := (atVertices t).domRestrict (Sy 𝕜 r)
  have hinj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro H hH
    apply Subtype.ext
    funext y u
    have h1 := Pol_zero (left_mem H.property u) (univ.image t)
      (by rw [card_image_of_injective _ ht, card_univ]; exact hr) (by
        intro s hs
        obtain ⟨v, -, rfl⟩ := mem_image.mp hs
        exact congrFun (congrFun hH v) u)
    exact congrFun h1 y
  have h1 : triv t r = LinearMap.range g := by rw [LinearMap.range_domRestrict]; rfl
  rw [h1]
  exact LinearMap.finrank_range_of_inj hinj

end OddCrossing
