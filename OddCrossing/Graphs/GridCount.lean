module

public import OddCrossing.Graphs.LinearAlgebra
public import OddCrossing.Graphs.Cross
public import OddCrossing.Graphs.GridKernel
public import OddCrossing.Graphs.Dimension

/-!
Bipartite graphs: the chains that satisfy the moment conditions, the motions, the families of polynomials, and their values at the crossings.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
open Finset Module OAI.Paper170
open scoped BigOperators Classical

namespace OddCrossing.Grid

variable {𝕜 : Type} [Field 𝕜] [Infinite 𝕜]

open OddCrossing.Lines (Pol Pol_le Pol_mul Pol_zero Pol_zero_of_finite)

variable {V E : Type} {G : Graph V E} [Fintype V] [Fintype E]

/-- The degree of the polynomials at a vertex. -/
def dg (c : V → Bool) (p q : ℕ) (v : V) : ℕ := if c v then q + 1 else p + 1

theorem at_vertex {c : V → Bool} {p q : ℕ} {g : (Fun 𝕜)} (hg : g ∈ Gr 𝕜 true (p + 1) (q + 1)) (v : V) (s : 𝕜) :
    (fun u => g (mk (c v) s u)) ∈ Pol 𝕜 (dg c p q v) := by
  unfold dg
  cases c v with
  | true => exact other_mem hg s
  | false =>
    have : g ∈ Gr 𝕜 false (q + 1) (p + 1) := by rw [← Gr_not false]; exact hg
    exact other_mem this s

variable (G) in
/-- The matrix of the moment conditions. -/
def moment (c : V → Bool) (t : V → 𝕜) (p q : ℕ) : Matrix (Σ v, Fin (dg c p q v + 1)) E 𝕜 :=
  fun vk f => endpointSign 𝕜 G vk.1 f * t (other G vk.1 f) ^ (vk.2 : ℕ)

variable (G) in
/-- The chains that satisfy the moment conditions. -/
def adm (c : V → Bool) (t : V → 𝕜) (p q : ℕ) : Submodule 𝕜 (E → 𝕜) := LinearMap.ker (moment G c t p q).mulVecLin

theorem boundary_of_adm {c : V → Bool} (hc : ∀ e, c (G.src e) ≠ c (G.dst e)) {t : V → 𝕜} {p q : ℕ} {z : E → 𝕜}
    (hz : z ∈ adm G c t p q) {g : (Fun 𝕜)} (hg : g ∈ Gr 𝕜 true (p + 1) (q + 1)) (v : V) :
    boundary G (fun f => g (pt G c t f) * z f) v = 0 := by
  obtain ⟨P, hP, hPe'⟩ := at_vertex (c := c) hg v (t v)
  have hPe : ∀ u, g (mk (c v) (t v) u) = P.eval u := hPe'
  have h1 : ∀ k : Fin (dg c p q v + 1), ∑ f, endpointSign 𝕜 G v f * t (other G v f) ^ (k : ℕ) * z f = 0 :=
    fun k => congrFun (LinearMap.mem_ker.mp hz) ⟨v, k⟩
  have h2 : ∀ f, endpointSign 𝕜 G v f * (g (pt G c t f) * z f) =
      ∑ k : Fin (dg c p q v + 1), P.coeff k * (endpointSign 𝕜 G v f * t (other G v f) ^ (k : ℕ) * z f) := by
    intro f
    by_cases hf : At G v f
    · rw [pt_at hc t hf, hPe, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hP),
        ← Fin.sum_univ_eq_sum_range (fun k => P.coeff k * t (other G v f) ^ k) (dg c p q v + 1), sum_mul, mul_sum]
      apply sum_congr rfl; intro k _
      ring
    · rw [endpointSign_eq_zero G v f hf]; simp
  rw [boundary_eq, neg_eq_zero]
  simp_rw [h2]
  rw [sum_comm]
  apply sum_eq_zero; intro k _
  rw [← mul_sum, h1, mul_zero]

variable (G) in
/-- The motions: polynomials at the vertices that agree on the edges. -/
def mot (c : V → Bool) (t : V → 𝕜) (p q : ℕ) : Submodule 𝕜 (V → 𝕜 → 𝕜) where
  carrier := {X | (∀ v, X v ∈ Pol 𝕜 (dg c p q v)) ∧ ∀ f, X (G.src f) (t (G.dst f)) = X (G.dst f) (t (G.src f))}
  zero_mem' := ⟨fun _ => Submodule.zero_mem _, fun _ => rfl⟩
  add_mem' := by
    rintro X Y ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨fun v => Submodule.add_mem _ (h1 v) (h3 v), fun f => by simp only [Pi.add_apply]; rw [h2, h4]⟩
  smul_mem' := by
    rintro a X ⟨h1, h2⟩
    exact ⟨fun v => Submodule.smul_mem _ _ (h1 v), fun f => by simp only [Pi.smul_apply]; rw [h2]⟩

variable (𝕜) in
/-- The polynomials at the vertices with given coefficients. -/
def coeffs (c : V → Bool) (p q : ℕ) : ((Σ v, Fin (dg c p q v + 1)) → 𝕜) →ₗ[𝕜] (V → 𝕜 → 𝕜) where
  toFun Y v u := ∑ k : Fin (dg c p q v + 1), Y ⟨v, k⟩ * u ^ (k : ℕ)
  map_add' Y Z := by funext v u; simp only [Pi.add_apply, add_mul, sum_add_distrib]
  map_smul' a Y := by funext v u; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum, mul_assoc]

theorem mot_le (c : V → Bool) (t : V → 𝕜) (p q : ℕ) :
    mot G c t p q ≤ (LinearMap.ker (moment G c t p q).transpose.mulVecLin).map (coeffs 𝕜 c p q) := by
  rintro X ⟨h1, h2⟩
  choose P hP hPe using h1
  let Y : (Σ v, Fin (dg c p q v + 1)) → 𝕜 := fun vk => (P vk.1).coeff vk.2
  have hY : coeffs 𝕜 c p q Y = X := by
    funext v u
    change ∑ k : Fin (dg c p q v + 1), (P v).coeff k * u ^ (k : ℕ) = X v u
    rw [hPe, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (hP v)),
      Fin.sum_univ_eq_sum_range (fun k => (P v).coeff k * u ^ k) (dg c p q v + 1)]
  refine ⟨Y, ?_, hY⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  funext f
  change ∑ vk : (Σ v, Fin (dg c p q v + 1)),
    endpointSign 𝕜 G vk.1 f * t (other G vk.1 f) ^ (vk.2 : ℕ) * Y vk = 0
  rw [Fintype.sum_sigma]
  have h3 : ∀ v, ∑ k : Fin (dg c p q v + 1), endpointSign 𝕜 G v f * t (other G v f) ^ (k : ℕ) * Y ⟨v, k⟩ =
      endpointSign 𝕜 G v f * X v (t (other G v f)) := by
    intro v
    rw [← hY]
    change _ = endpointSign 𝕜 G v f * ∑ k : Fin (dg c p q v + 1), Y ⟨v, k⟩ * t (other G v f) ^ (k : ℕ)
    rw [mul_sum]
    apply sum_congr rfl; intro k _; ring
  simp_rw [h3]
  rw [sum_endpointSign (G := G) f (fun v => X v (t (other G v f))), other_src, other_dst, h2, sub_self]

instance finite_mot (c : V → Bool) (t : V → 𝕜) (p q : ℕ) : Module.Finite 𝕜 (mot G c t p q) :=
  Submodule.finiteDimensional_of_le (mot_le c t p q)

/-- The dimension of the space of admissible chains. -/
theorem finrank_adm (c : V → Bool) (t : V → 𝕜) (p q : ℕ) :
    Fintype.card E + finrank 𝕜 (mot G c t p q) ≤ finrank 𝕜 (adm G c t p q) + ∑ v, (dg c p q v + 1) := by
  have h1 := (moment G c t p q).mulVecLin.finrank_range_add_finrank_ker
  have h2 := (moment G c t p q).transpose.mulVecLin.finrank_range_add_finrank_ker
  have h3 : finrank 𝕜 (LinearMap.range (moment G c t p q).transpose.mulVecLin) =
      finrank 𝕜 (LinearMap.range (moment G c t p q).mulVecLin) := by
    rw [Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin, Matrix.rank_transpose]
  have h4 := (Submodule.finrank_mono (mot_le (G := G) c t p q)).trans (Submodule.finrank_map_le _ _)
  rw [finrank_pi] at h1 h2
  rw [Fintype.card_sigma] at h2
  simp only [Fintype.card_fin] at h2
  have h5 : finrank 𝕜 (adm G c t p q) = finrank 𝕜 (LinearMap.ker (moment G c t p q).mulVecLin) := rfl
  rw [h5]
  omega

/-- The restriction of a function of two variables to the lines of the vertices. -/
def atVertices (c : V → Bool) (t : V → 𝕜) : (Fun 𝕜) →ₗ[𝕜] (V → 𝕜 → 𝕜) where
  toFun H v u := H (mk (c v) (t v) u)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The trivial motions. -/
def triv (c : V → Bool) (t : V → 𝕜) (p q : ℕ) : Submodule 𝕜 (V → 𝕜 → 𝕜) :=
  (Gr 𝕜 true (p + 1) (q + 1)).map (atVertices c t)

theorem triv_le {c : V → Bool} (hc : ∀ e, c (G.src e) ≠ c (G.dst e)) (t : V → 𝕜) (p q : ℕ) :
    triv c t p q ≤ mot G c t p q := by
  rintro _ ⟨H, hH, rfl⟩
  refine ⟨fun v => at_vertex hH v _, fun f => ?_⟩
  change H (mk _ _ _) = H (mk _ _ _)
  have h2 : c (G.src f) = !(c (G.dst f)) := Bool.eq_not_of_ne (hc f)
  rw [h2, mk_not]

theorem finrank_triv {c : V → Bool} {t : V → 𝕜} (ht : Function.Injective t) {p q : ℕ}
    (hp : p + 1 < (univ.filter fun v => c v = true).card) :
    finrank 𝕜 (triv c t p q) = finrank 𝕜 (Gr 𝕜 true (p + 1) (q + 1)) := by
  let g := (atVertices c t).domRestrict (Gr 𝕜 true (p + 1) (q + 1))
  have hinj : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro H hH
    apply Subtype.ext
    funext P
    rw [← mk_eta true P]
    have h1 := Pol_zero (self_mem H.property (P (!true))) ((univ.filter fun v => c v = true).image t)
      (by rw [card_image_of_injective _ ht]; exact hp) (by
        intro s hs
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hs
        have h2 := congrFun (congrFun hH v) (P (!true))
        change H.val (mk (c v) (t v) (P (!true))) = 0 at h2
        rwa [(mem_filter.mp hv).2] at h2)
    exact congrFun h1 (P true)
  have h1 : triv c t p q = LinearMap.range g := by rw [LinearMap.range_domRestrict]; rfl
  rw [h1]
  exact LinearMap.finrank_range_of_inj hinj

/-! The families and their values at the crossings. -/

/-- The family of functions that belongs to `N` admissible chains. -/
def family (G : Graph V E) (c : V → Bool) (t : V → 𝕜) (p q : ℕ) {N : ℕ} (b : Fin N → (Fun 𝕜)) :
    (Fin N → adm G c t p q) →ₗ[𝕜] (E → (Fun 𝕜)) where
  toFun P f := ∑ j, (P j).val f • b j
  map_add' P Q := by
    funext f; simp only [Pi.add_apply, Submodule.coe_add, add_smul, sum_add_distrib]
  map_smul' a P := by
    funext f; simp only [Pi.smul_apply, Submodule.coe_smul, smul_eq_mul, mul_smul, smul_sum, RingHom.id_apply]

theorem family_apply (c : V → Bool) (t : V → 𝕜) (p q : ℕ) {N : ℕ} (b : Fin N → (Fun 𝕜)) (P : Fin N → adm G c t p q)
    (f : E) (Q : Bool → 𝕜) : family G c t p q b P f Q = ∑ j, (P j).val f * b j Q := by
  change (∑ j, (P j).val f • b j) Q = _
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem family_mem {c : V → Bool} {t : V → 𝕜} {p q N : ℕ} {b : Fin N → (Fun 𝕜)} (hb : ∀ j, b j ∈ Gr 𝕜 true p q)
    (P : Fin N → adm G c t p q) (f : E) : family G c t p q b P f ∈ Gr 𝕜 true p q := by
  change (∑ j, (P j).val f • b j) ∈ Gr 𝕜 true p q
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hb j)

theorem family_boundary {c : V → Bool} (hc : ∀ e, c (G.src e) ≠ c (G.dst e)) {t : V → 𝕜} {p q N : ℕ}
    (b : Fin N → (Fun 𝕜)) (P : Fin N → adm G c t p q) {g : (Fun 𝕜)} (hg : g ∈ Gr 𝕜 true (p + 1) (q + 1)) (Q : Bool → 𝕜)
    (v : V) : boundary G (chain G c t (family G c t p q b P) g Q) v = 0 := by
  have h1 : ∀ f, chain G c t (family G c t p q b P) g Q f = ∑ j, b j Q * (g (pt G c t f) * (P j).val f) := by
    intro f
    simp only [chain, family_apply, mul_sum]
    apply sum_congr rfl; intro j _; ring
  have h2 : boundary G (chain G c t (family G c t p q b P) g Q) v =
      ∑ j, b j Q * boundary G (fun f => g (pt G c t f) * (P j).val f) v := by
    unfold boundary
    simp_rw [h1, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro j _
    apply sum_congr rfl; intro f _
    ring
  rw [h2]
  exact sum_eq_zero fun j _ => by rw [boundary_of_adm hc (P j).property hg, mul_zero]

/-- The chains of a family are cycles. -/
theorem family_cycle {c : V → Bool} (hc : ∀ e, c (G.src e) ≠ c (G.dst e)) {t : V → 𝕜} {p q N : ℕ} (b : Fin N → (Fun 𝕜)) (P : Fin N → adm G c t p q)
    {g : (Fun 𝕜)} (hg : g ∈ Gr 𝕜 true (p + 1) (q + 1)) (Q : Bool → 𝕜) : chain G c t (family G c t p q b P) g Q ∈ cycles 𝕜 G :=
  mem_cycles.mpr (family_boundary hc b P hg Q)

/-- The factor that vanishes exactly for edges with a common endpoint. -/
def coll (G : Graph V E) (c : V → Bool) (t : V → 𝕜) (e f : E) : 𝕜 :=
  (ell true (pt G c t e true) * ell false (pt G c t e false)) (pt G c t f)

theorem coll_eq (c : V → Bool) (t : V → 𝕜) (e f : E) :
    coll G c t e f = ∑ k, facA 𝕜 true k (pt G c t e) * facB 𝕜 true k (pt G c t f) :=
  ell_mul_ell_apply true _ _

theorem coll_apply (c : V → Bool) (t : V → 𝕜) (e f : E) : coll G c t e f =
    (pt G c t e true - pt G c t f true) * (pt G c t e false - pt G c t f false) := rfl

theorem coll_common {c : V → Bool} (hc : ∀ e, c (G.src e) ≠ c (G.dst e)) {t : V → 𝕜} {e f : E} {v : V}
    (he : At G v e) (hf : At G v f) : coll G c t e f = 0 := by
  have h1 : pt G c t e (c v) - pt G c t f (c v) = 0 := by
    rw [pt_at hc t he, pt_at hc t hf, mk_self, mk_self, sub_self]
  rw [coll_apply]
  cases hv : c v <;> rw [hv] at h1 <;> rw [h1] <;> simp

theorem coll_ne {c : V → Bool} (hc : ∀ e, c (G.src e) ≠ c (G.dst e)) {t : V → 𝕜} (ht : Function.Injective t)
    {e f : E} (h : ∀ v, At G v e → ¬At G v f) : coll G c t e f ≠ 0 := by
  rw [coll_apply]
  have h1 : ∀ σ, pt G c t e σ - pt G c t f σ ≠ 0 := by
    intro σ h2
    rw [pt_ea hc, pt_ea hc] at h2
    have h3 := ht (sub_eq_zero.mp h2)
    exact h _ (ea_at c e σ) (h3 ▸ ea_at c f σ)
  exact mul_ne_zero (h1 true) (h1 false)

theorem J_coll (F : Cross 𝕜 G) {c : V → Bool} (hc : ∀ e, c (G.src e) ≠ c (G.dst e)) (t : V → 𝕜) (e f : E) :
    F.J e f * coll G c t e f = F.I e f * coll G c t e f := by
  by_cases h : ∃ v, At G v e ∧ At G v f
  · obtain ⟨v, he, hf⟩ := h
    rw [coll_common hc he hf, mul_zero, mul_zero]
  · push Not at h
    rw [F.apart e f h]

/-- **The pairing of two families is zero.** -/
theorem isotropic (F : Cross 𝕜 G) (hP : ∀ z ∈ cycles 𝕜 G, ∀ z' ∈ cycles 𝕜 G, ∑ e, ∑ f, F.J e f * z e * z' f = 0) {c : V → Bool}
    (hc : ∀ e, c (G.src e) ≠ c (G.dst e)) {t : V → 𝕜} {p q N : ℕ} {b : Fin N → (Fun 𝕜)} (hb : ∀ j, b j ∈ Gr 𝕜 true p q) (P P' : Fin N → adm G c t p q) :
    ∑ e, ∑ f, F.I e f * coll G c t e f * (family G c t p q b P f (pt G c t e) * family G c t p q b P' e (pt G c t f)) = 0 := by
  have hm : ∀ g ∈ Gr 𝕜 true 1 1, ∀ h ∈ Gr 𝕜 true p q, g * h ∈ Gr 𝕜 true (p + 1) (q + 1) := by
    intro g hg h hh
    have := mul_mem true hg hh
    rwa [add_comm 1 p, add_comm 1 q] at this
  have h1 : ∀ k i j, ∑ e, ∑ f, F.J e f * ((facA 𝕜 true k * b i) (pt G c t e) * (P' j).val e) *
      ((facB 𝕜 true k * b j) (pt G c t f) * (P i).val f) = 0 := fun k i j =>
    hP _ (mem_cycles.mpr fun v => boundary_of_adm hc (P' j).property (hm _ (facA_mem true k) _ (hb i)) v)
      _ (mem_cycles.mpr fun v => boundary_of_adm hc (P i).property (hm _ (facB_mem true k) _ (hb j)) v)
  have h2 : ∀ e f, F.I e f * coll G c t e f *
      (family G c t p q b P f (pt G c t e) * family G c t p q b P' e (pt G c t f)) =
      ∑ k, ∑ i, ∑ j, F.J e f * ((facA 𝕜 true k * b i) (pt G c t e) * (P' j).val e) *
        ((facB 𝕜 true k * b j) (pt G c t f) * (P i).val f) := by
    intro e f
    rw [← J_coll F hc, coll_eq, family_apply, family_apply, sum_mul_sum, mul_assoc, sum_mul, mul_sum]
    apply sum_congr rfl; intro k _
    rw [mul_sum, mul_sum]
    apply sum_congr rfl; intro i _
    rw [mul_sum, mul_sum]
    apply sum_congr rfl; intro j _
    simp only [Pi.mul_apply]
    ring
  simp_rw [h2]
  calc ∑ e, ∑ f, ∑ k, ∑ i, ∑ j, F.J e f * ((facA 𝕜 true k * b i) (pt G c t e) * (P' j).val e) *
        ((facB 𝕜 true k * b j) (pt G c t f) * (P i).val f)
      = ∑ k, ∑ i, ∑ j, ∑ e, ∑ f, F.J e f * ((facA 𝕜 true k * b i) (pt G c t e) * (P' j).val e) *
        ((facB 𝕜 true k * b j) (pt G c t f) * (P i).val f) := by
        simp_rw [sum_comm (s := (univ : Finset E)) (t := (univ : Finset (Fin 4))),
          sum_comm (s := (univ : Finset E)) (t := (univ : Finset (Fin N)))]
    _ = 0 := sum_eq_zero fun k _ => sum_eq_zero fun i _ => sum_eq_zero fun j _ => h1 k i j

/-- The values of a family at the pairs of edges with a nonzero intersection number. -/
def eval (F : Cross 𝕜 G) (c : V → Bool) (t : V → 𝕜) (p q : ℕ) {N : ℕ} (b : Fin N → (Fun 𝕜)) :
    (Fin N → adm G c t p q) →ₗ[𝕜] ({ef : E × E // F.I ef.1 ef.2 ≠ 0} → 𝕜) where
  toFun P ef := family G c t p q b P ef.val.2 (pt G c t ef.val.1)
  map_add' P Q := by funext ef; simp only [map_add, Pi.add_apply]
  map_smul' a P := by funext ef; simp only [map_smul, Pi.smul_apply, RingHom.id_apply]

/-- **The dimension of the space of the values.** -/
theorem finrank_values (F : Cross 𝕜 G) (hP : ∀ z ∈ cycles 𝕜 G, ∀ z' ∈ cycles 𝕜 G, ∑ e, ∑ f, F.J e f * z e * z' f = 0) {c : V → Bool}
    (hc : ∀ e, c (G.src e) ≠ c (G.dst e)) {t : V → 𝕜} (ht : Function.Injective t) {p q N : ℕ} {b : Fin N → (Fun 𝕜)} (hb : ∀ j, b j ∈ Gr 𝕜 true p q) :
    2 * finrank 𝕜 (LinearMap.range (eval F c t p q b)) ≤ Fintype.card {ef : E × E // F.I ef.1 ef.2 ≠ 0} := by
  refine finrank_values_le (T := {ef : E × E // F.I ef.1 ef.2 ≠ 0})
    (fun ef => ⟨(ef.val.2, ef.val.1), F.swap _ _ ef.property⟩) (fun _ => rfl)
    (c := fun ef => F.I ef.val.1 ef.val.2 * coll G c t ef.val.1 ef.val.2)
    (fun ef => mul_ne_zero ef.property (coll_ne hc ht (F.indep _ _ ef.property)))
    _ fun P P' => ?_
  refine Eq.trans ?_ (isotropic F hP hc hb P P')
  rw [← Fintype.sum_prod_type (f := fun ef : E × E => F.I ef.1 ef.2 * coll G c t ef.1 ef.2 *
    (family G c t p q b P ef.2 (pt G c t ef.1) * family G c t p q b P' ef.1 (pt G c t ef.2)))]
  refine Eq.trans (Finset.sum_subtype (univ.filter fun ef : E × E => F.I ef.1 ef.2 ≠ 0) (by simp)
    (fun ef : E × E => F.I ef.1 ef.2 * coll G c t ef.1 ef.2 *
      (family G c t p q b P ef.2 (pt G c t ef.1) * family G c t p q b P' ef.1 (pt G c t ef.2)))).symm ?_
  rw [sum_filter]
  refine sum_congr rfl fun ef _ => ?_
  split_ifs with h
  · rfl
  · push Not at h; rw [h]; ring

/-- The motions that belong to a family. -/
def motion (ω : V → ((E → 𝕜) →ₗ[𝕜] 𝕜)) (c : V → Bool) (t : V → 𝕜) (p q : ℕ) {N : ℕ} (b : Fin N → (Fun 𝕜)) (h : (Fun 𝕜)) :
    (Fin N → adm G c t p q) →ₗ[𝕜] (V → 𝕜 → 𝕜) where
  toFun P v u := ω v (chain G c t (family G c t p q b P)
    (ell true (mk (c v) (t v) u true) * (ell false (mk (c v) (t v) u false) * h)) (mk (c v) (t v) u))
  map_add' P Q := by
    funext v u
    simp only [Pi.add_apply, ← map_add]
    congr 1
    funext f; simp only [chain, map_add, Pi.add_apply]; ring
  map_smul' a P := by
    funext v u
    simp only [Pi.smul_apply, RingHom.id_apply, ← map_smul]
    congr 1
    funext f; simp only [chain, map_smul, Pi.smul_apply, smul_eq_mul]; ring

theorem motion_apply (ω : V → ((E → 𝕜) →ₗ[𝕜] 𝕜)) (c : V → Bool) (t : V → 𝕜) (p q : ℕ) {N : ℕ} (b : Fin N → (Fun 𝕜))
    (h : (Fun 𝕜)) (P : Fin N → adm G c t p q) (v : V) (u : 𝕜) :
    motion ω c t p q b h P v u = ω v (chain G c t (family G c t p q b P)
      (ell (c v) (t v) * (ell (!(c v)) u * h)) (mk (c v) (t v) u)) := by
  have h1 := ell_pair (c v) (mk (c v) (t v) u) h
  rw [mk_self, mk_other] at h1
  rw [h1]; rfl

/-- The motion that belongs to a family with zeros at the crossings is a motion. -/
theorem motion_mem (F : Cross 𝕜 G) {ω : V → ((E → 𝕜) →ₗ[𝕜] 𝕜)}
    (hω : ∀ e, ∀ z ∈ cycles 𝕜 G, ∑ f, F.J e f * z f = ω (G.dst e) z - ω (G.src e) z)
    {c : V → Bool} (hc : ∀ e, c (G.src e) ≠ c (G.dst e)) {t : V → 𝕜} {p q N : ℕ} {b : Fin N → (Fun 𝕜)}
    (hb : ∀ j, b j ∈ Gr 𝕜 true p q) {h : (Fun 𝕜)} (hh : h ∈ Gr 𝕜 true p q) (P : Fin N → adm G c t p q)
    (hP : eval F c t p q b P = 0) : motion ω c t p q b h P ∈ mot G c t p q := by
  set φ := family G c t p q b P with hφ
  have h1 : ∀ f, φ f ∈ Gr 𝕜 true p q := family_mem hb P
  constructor
  · intro v
    have e1 : motion ω c t p q b h P v = fun u =>
        u * ω v (chain G c t φ (ell (c v) (t v) * h) (mk (c v) (t v) u)) +
          ω v (chain G c t φ (ell (c v) (t v) * (ell (!(c v)) 0 * h)) (mk (c v) (t v) u)) := by
      funext u
      have e2 : ell (c v) (t v) * (ell (!(c v)) u * h) =
          u • (ell (c v) (t v) * h) + ell (c v) (t v) * (ell (!(c v)) 0 * h) := by
        funext Q
        simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, ell]; ring
      rw [motion_apply, ← hφ, e2, ← chainL_apply, map_add, map_smul, map_add, map_smul, smul_eq_mul]
      rfl
    rw [e1]
    have hu : (fun u : 𝕜 => u) ∈ Pol 𝕜 1 := ⟨Polynomial.X, by simp, by simp⟩
    -- the degree in the other coordinate
    have hd : ∃ a b, dg c p q v = b + 1 ∧ ∀ f, φ f ∈ Gr 𝕜 (c v) a b := by
      unfold dg
      cases c v with
      | true => exact ⟨p, q, rfl, h1⟩
      | false => exact ⟨q, p, rfl, fun f => by rw [← Gr_not false]; exact h1 f⟩
    obtain ⟨a, b', hd, h1'⟩ := hd
    rw [hd]
    refine Submodule.add_mem _ ?_ (Pol_le (Nat.le_succ b') (functional_mem h1' _ _ _))
    have := Pol_mul hu (functional_mem (G := G) (c := c) (t := t) h1' (ω v) (ell (c v) (t v) * h) (t v))
    rw [add_comm] at this; exact this
  · intro e
    have hg : ell true (pt G c t e true) * (ell false (pt G c t e false) * h) ∈ Gr 𝕜 true (p + 1) (q + 1) :=
      ell_mul_self true _ (ell_mul_other true _ hh)
    have hz : ∀ v, At G v e → ∀ f, At G v f →
        chain G c t φ (ell true (pt G c t e true) * (ell false (pt G c t e false) * h)) (pt G c t e) f = 0 := by
      intro v hv f hf
      have h6 := ell_pair (c v) (pt G c t e) h
      have h7 : pt G c t e (c v) = t v := by rw [pt_at hc t hv, mk_self]
      rw [← h6, h7]
      exact chain_ell hc t φ _ hf _
    have h6 := F.step hω e (family_cycle hc b P hg (pt G c t e))
      (fun f hI => by
        have h6 : φ f (pt G c t e) = 0 := congrFun hP ⟨(e, f), hI⟩
        simp only [chain]; rw [← hφ, h6, mul_zero]) hz
    have h7 : mk (c (G.dst e)) (t (G.dst e)) (t (G.src e)) = pt G c t e := by
      have := pt_at hc t (show At G (G.dst e) e from Or.inr rfl)
      rw [other_dst] at this; exact this.symm
    change ω (G.src e) (chain G c t φ (ell true (pt G c t e true) * (ell false (pt G c t e false) * h)) (pt G c t e)) =
      ω (G.dst e) (chain G c t φ (ell true (mk (c (G.dst e)) (t (G.dst e)) (t (G.src e)) true) *
        (ell false (mk (c (G.dst e)) (t (G.dst e)) (t (G.src e)) false) * h))
        (mk (c (G.dst e)) (t (G.dst e)) (t (G.src e))))
    rw [h7]
    exact h6

/-- **The algebraic form of the crossing inequality for bipartite graphs,** if a family is zero whenever it vanishes at all crossings and has trivial motions. -/
theorem count_of_kernel (F : Cross 𝕜 G) {ω : V → ((E → 𝕜) →ₗ[𝕜] 𝕜)} (hω : ∀ e, ∀ z ∈ cycles 𝕜 G, ∑ f, F.J e f * z f = ω (G.dst e) z - ω (G.src e) z)
    {c : V → Bool} (hc : ∀ e, c (G.src e) ≠ c (G.dst e)) (p q : ℕ) (hn : p + 1 < (univ.filter fun v => c v = true).card) {t : V → 𝕜} (ht : Function.Injective t)
    (hker : ∀ φ : E → (Fun 𝕜), (∀ f, φ f ∈ Gr 𝕜 true p q) → (∀ g ∈ Gr 𝕜 true (p + 1) (q + 1), ∀ P, chain G c t φ g P ∈ cycles 𝕜 G) →
      (∀ e f, F.I e f ≠ 0 → φ f (pt G c t e) = 0) →
      (∃ H : (Fun 𝕜) →ₗ[𝕜] (Fun 𝕜), (∀ h ∈ Gr 𝕜 true p q, H h ∈ Gr 𝕜 true (p + 1) (q + 1)) ∧ ∀ v u, ∀ h ∈ Gr 𝕜 true p q,
        ω v (chain G c t φ (ell true (mk (c v) (t v) u true) * (ell false (mk (c v) (t v) u false) * h))
          (mk (c v) (t v) u)) = H h (mk (c v) (t v) u)) → ∀ f, φ f = 0) :
    2 * (((p + 1 : ℕ) * (q + 1 : ℕ) : ℤ) * ((Fintype.card E : ℤ) - (q + 2) * (univ.filter fun v => c v = true).card -
      (p + 2) * (univ.filter fun v => c v = false).card + (p + 2) * (q + 2))) ≤ Fintype.card F.Pairing := by
  classical
  set N := finrank 𝕜 (Gr 𝕜 true p q) with hN
  let B : Basis (Fin N) 𝕜 (Gr 𝕜 true p q) := finBasis 𝕜 (Gr 𝕜 true p q)
  let b : Fin N → (Fun 𝕜) := fun j => (B j).val
  have hb : ∀ j, b j ∈ Gr 𝕜 true p q := fun j => (B j).property
  let ε := eval F c t p q b
  let K := LinearMap.ker ε
  have hε : ∀ P : K, eval F c t p q b P.val = 0 := fun P => LinearMap.mem_ker.mp P.property
  let θ : Fin N → (K →ₗ[𝕜] mot G c t p q) := fun j =>
    ((motion ω c t p q b (b j)).comp K.subtype).codRestrict _
      (fun P => motion_mem F hω hc hb (hb j) P.val (hε P))
  let T : Submodule 𝕜 (mot G c t p q) := (triv c t p q).comap (mot G c t p q).subtype
  have hT : finrank 𝕜 T = finrank 𝕜 (Gr 𝕜 true (p + 1) (q + 1)) := by
    rw [← finrank_triv ht hn]
    exact (Submodule.comapSubtypeEquivOfLe (triv_le hc t p q)).finrank_eq
  have hK := finrank_le_of_quotient (K := ↥K) (M := ↥(mot G c t p q)) (N := N) θ T (by
    intro P hPT
    have h1 : ∀ j, ∃ H ∈ Gr 𝕜 true (p + 1) (q + 1), ∀ v u, motion ω c t p q b (b j) P.val v u =
        H (mk (c v) (t v) u) := by
      intro j
      obtain ⟨H, hH, hH'⟩ := hPT j
      exact ⟨H, hH, fun v u => (congrFun (congrFun hH' v) u).symm⟩
    choose H hH hHm using h1
    -- a linear map with these values
    obtain ⟨L, hL⟩ := LinearMap.exists_extend (B.constr 𝕜 H)
    have hL1 : ∀ h : Gr 𝕜 true p q, L h.val = B.constr 𝕜 H h := fun h => LinearMap.congr_fun hL h
    have hL2 : ∀ h : Gr 𝕜 true p q, L h.val = ∑ j, B.repr h j • H j := by
      intro h; rw [hL1, Basis.constr_apply_fintype]; rfl
    have hz := hker (family G c t p q b P.val) (family_mem hb P.val)
      (fun g hg Q => family_cycle hc b P.val hg Q)
      (fun e f hI => congrFun (hε P) ⟨(e, f), hI⟩)
      ⟨L, fun h hh => by
        rw [hL2 ⟨h, hh⟩]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hH j), by
        intro v u h hh
        have e1 : h = ∑ j, B.repr ⟨h, hh⟩ j • b j := by
          have := congrArg Subtype.val (B.sum_repr ⟨h, hh⟩)
          rw [Submodule.coe_sum] at this
          exact this.symm
        have e2 : ell true (mk (c v) (t v) u true) * (ell false (mk (c v) (t v) u false) * h) =
            ∑ j, B.repr ⟨h, hh⟩ j • (ell true (mk (c v) (t v) u true) * (ell false (mk (c v) (t v) u false) * b j)) := by
          conv_lhs => rw [e1]
          rw [mul_sum, mul_sum]
          apply sum_congr rfl; intro j _
          rw [mul_smul_comm, mul_smul_comm]
        rw [hL2 ⟨h, hh⟩, ← chainL_apply, e2, map_sum, map_sum, Finset.sum_apply]
        apply sum_congr rfl; intro j _
        rw [map_smul, map_smul, chainL_apply, Pi.smul_apply, ← hHm j v u]; rfl⟩
    -- the family determines the chains
    apply Subtype.ext
    funext j
    apply Subtype.ext
    funext f
    have h2 : ∑ j, (P.val j).val f • B j = 0 := by
      apply Subtype.ext
      rw [Submodule.coe_sum]
      exact hz f
    exact Fintype.linearIndependent_iff.mp B.linearIndependent _ h2 j)
  have h1 := finrank_values F (fun z hz z' hz' => F.pairs hω hz hz') hc ht hb
  have h2 := ε.finrank_range_add_finrank_ker
  rw [finrank_pi_fintype, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h2
  have h3 := finrank_adm (G := G) c t p q
  rw [hT] at hK
  rw [finrank_Gr] at hK
  have h6 : ∑ v, (dg c p q v + 1) = (q + 2) * (univ.filter fun v => c v = true).card +
      (p + 2) * (univ.filter fun v => c v = false).card := by
    have e1 : ∀ v, dg c p q v + 1 = (if c v = true then q + 2 else 0) + (if c v = false then p + 2 else 0) := by
      intro v; unfold dg; cases c v <;> simp
    simp_rw [e1]
    rw [sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
    ring
  rw [h6] at h3
  set nT := (univ.filter fun v => c v = true).card with hnT
  set nF := (univ.filter fun v => c v = false).card with hnF
  have h2' : (finrank 𝕜 (LinearMap.range ε) : ℤ) + finrank 𝕜 K = N * finrank 𝕜 (adm G c t p q) := by
    exact_mod_cast h2
  have h1' : 2 * (finrank 𝕜 (LinearMap.range ε) : ℤ) ≤ Fintype.card F.Pairing := by exact_mod_cast h1
  have h3' : (Fintype.card E : ℤ) + finrank 𝕜 (mot G c t p q) ≤
      finrank 𝕜 (adm G c t p q) + ((q + 2) * nT + (p + 2) * nF) := by exact_mod_cast h3
  have hK' : (finrank 𝕜 K : ℤ) + N * ((p + 1 + 1) * (q + 1 + 1)) ≤ N * finrank 𝕜 (mot G c t p q) := by exact_mod_cast hK
  have h8 : (N : ℤ) = (p + 1 : ℕ) * (q + 1 : ℕ) := by rw [hN, finrank_Gr]; push_cast; ring
  have hN0 : (0 : ℤ) ≤ N := Nat.cast_nonneg _
  have h7 := mul_le_mul_of_nonneg_left h3' hN0
  rw [← h8]
  linarith

end OddCrossing.Grid
