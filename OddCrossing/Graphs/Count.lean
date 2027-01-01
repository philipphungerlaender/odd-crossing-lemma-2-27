module

public import OddCrossing.Graphs.LinearAlgebra
public import OddCrossing.Graphs.Cross
public import OddCrossing.Graphs.Motions
public import OddCrossing.Graphs.Dimension

/-!
All graphs: the families of symmetric polynomials and their values at the crossings.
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

/-- The family of functions that belongs to `N` admissible chains. -/
def family (G : Graph V E) (t : V → 𝕜) (r : ℕ) {N : ℕ} (b : Fin N → (Fun 𝕜)) :
    (Fin N → adm G t r) →ₗ[𝕜] (E → (Fun 𝕜)) where
  toFun P f := ∑ j, (P j).val f • b j
  map_add' P Q := by
    funext f; simp only [Pi.add_apply, Submodule.coe_add, add_smul, sum_add_distrib]
  map_smul' c P := by
    funext f; simp only [Pi.smul_apply, Submodule.coe_smul, smul_eq_mul, mul_smul, smul_sum, RingHom.id_apply]

theorem family_apply (t : V → 𝕜) (r : ℕ) {N : ℕ} (b : Fin N → (Fun 𝕜)) (P : Fin N → adm G t r) (f : E) (x u : 𝕜) :
    family G t r b P f x u = ∑ j, (P j).val f * b j x u := by
  change (∑ j, (P j).val f • b j) x u = _
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem family_mem {t : V → 𝕜} {r m : ℕ} {N : ℕ} {b : Fin N → (Fun 𝕜)} (hb : ∀ j, b j ∈ Sy 𝕜 m)
    (P : Fin N → adm G t r) (f : E) : family G t r b P f ∈ Sy 𝕜 m := by
  change (∑ j, (P j).val f • b j) ∈ Sy 𝕜 m
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hb j)

theorem family_boundary {t : V → 𝕜} {r : ℕ} {N : ℕ} (b : Fin N → (Fun 𝕜)) (P : Fin N → adm G t r) {g : (Fun 𝕜)}
    (hg : g ∈ Sy 𝕜 r) (x u : 𝕜) (v : V) : boundary G (chain G t (family G t r b P) g x u) v = 0 := by
  have h1 : ∀ f, chain G t (family G t r b P) g x u f = ∑ j, b j x u * (ev G t g f * (P j).val f) := by
    intro f
    simp only [chain, family_apply, mul_sum]
    apply sum_congr rfl; intro j _; ring
  have h2 : boundary G (chain G t (family G t r b P) g x u) v =
      ∑ j, b j x u * boundary G (fun f => ev G t g f * (P j).val f) v := by
    unfold boundary
    simp_rw [h1, sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl; intro j _
    apply sum_congr rfl; intro f _
    ring
  rw [h2]
  exact sum_eq_zero fun j _ => by rw [boundary_of_adm (P j).property hg, mul_zero]

/-- The chains of a family are cycles. -/
theorem family_cycle {t : V → 𝕜} {r N : ℕ} (b : Fin N → (Fun 𝕜)) (P : Fin N → adm G t r) {g : (Fun 𝕜)} (hg : g ∈ Sy 𝕜 r) (x u : 𝕜) :
    chain G t (family G t r b P) g x u ∈ cycles 𝕜 G := mem_cycles.mpr (family_boundary b P hg x u)

/-- The factor that vanishes exactly for edges with a common endpoint. -/
def coll (G : Graph V E) (t : V → 𝕜) (e f : E) : 𝕜 := ev G t (ell (t (G.src e)) * ell (t (G.dst e))) f

theorem coll_eq (t : V → 𝕜) (e f : E) : coll G t e f = ∑ k, ev G t (facA 𝕜 k) e * ev G t (facB 𝕜 k) f :=
  ell_mul_ell_apply _ _ _ _

theorem coll_common {t : V → 𝕜} {e f : E} {v : V} (he : At G v e) (hf : At G v f) : coll G t e f = 0 := by
  unfold coll
  rcases he with h | h
  · rw [h]; exact ev_ell_mul hf _
  · rw [h, mul_comm]; exact ev_ell_mul hf _

theorem coll_ne {t : V → 𝕜} (ht : Function.Injective t) {e f : E} (h : ∀ v, At G v e → ¬At G v f) :
    coll G t e f ≠ 0 := by
  unfold coll ev
  simp only [Pi.mul_apply, ell]
  have h1 : ∀ a b, At G a e → At G b f → t a - t b ≠ 0 := by
    intro a b ha hb hab
    have : a = b := ht (sub_eq_zero.mp hab)
    subst this
    exact h a ha hb
  exact mul_ne_zero (mul_ne_zero (h1 _ _ (Or.inl rfl) (Or.inl rfl)) (h1 _ _ (Or.inl rfl) (Or.inr rfl)))
    (mul_ne_zero (h1 _ _ (Or.inr rfl) (Or.inl rfl)) (h1 _ _ (Or.inr rfl) (Or.inr rfl)))

theorem Cross.J_coll (F : Cross 𝕜 G) (t : V → 𝕜) (e f : E) : F.J e f * coll G t e f = F.I e f * coll G t e f := by
  by_cases h : ∃ v, At G v e ∧ At G v f
  · obtain ⟨v, he, hf⟩ := h
    rw [coll_common he hf, mul_zero, mul_zero]
  · push Not at h
    rw [F.apart e f h]

theorem ev_family (t : V → 𝕜) (r : ℕ) {N : ℕ} (b : Fin N → (Fun 𝕜)) (P : Fin N → adm G t r) (e f : E) :
    ev G t (family G t r b P f) e = ∑ j, (P j).val f * ev G t (b j) e := family_apply t r b P f _ _

/-- **The pairing of two families is zero.** -/
theorem Cross.isotropic (F : Cross 𝕜 G) (hP : ∀ z ∈ cycles 𝕜 G, ∀ z' ∈ cycles 𝕜 G, ∑ e, ∑ f, F.J e f * z e * z' f = 0) {t : V → 𝕜}
    {m N : ℕ} {b : Fin N → (Fun 𝕜)} (hb : ∀ j, b j ∈ Sy 𝕜 m) (P P' : Fin N → adm G t (m + 2)) :
    ∑ e, ∑ f, F.I e f * coll G t e f * (ev G t (family G t (m + 2) b P f) e * ev G t (family G t (m + 2) b P' e) f) = 0 := by
  have h1 : ∀ k i j, ∑ e, ∑ f, F.J e f * (ev G t (facA 𝕜 k * b i) e * (P' j).val e) * (ev G t (facB 𝕜 k * b j) f * (P i).val f) = 0 :=
    fun k i j => hP _ (mem_cycles.mpr fun v => boundary_of_adm (P' j).property (by rw [add_comm]; exact mul_mem (facA_mem k) (hb i)) v)
      _ (mem_cycles.mpr fun v => boundary_of_adm (P i).property (by rw [add_comm]; exact mul_mem (facB_mem k) (hb j)) v)
  have h2 : ∀ e f, F.I e f * coll G t e f *
      (ev G t (family G t (m + 2) b P f) e * ev G t (family G t (m + 2) b P' e) f) =
      ∑ k, ∑ i, ∑ j, F.J e f * (ev G t (facA 𝕜 k * b i) e * (P' j).val e) *
        (ev G t (facB 𝕜 k * b j) f * (P i).val f) := by
    intro e f
    rw [← F.J_coll, coll_eq, ev_family, ev_family, sum_mul_sum, mul_assoc, sum_mul, mul_sum]
    apply sum_congr rfl; intro k _
    rw [mul_sum, mul_sum]
    apply sum_congr rfl; intro i _
    rw [mul_sum, mul_sum]
    apply sum_congr rfl; intro j _
    simp only [ev, Pi.mul_apply]
    ring
  simp_rw [h2]
  calc ∑ e, ∑ f, ∑ k, ∑ i, ∑ j, F.J e f * (ev G t (facA 𝕜 k * b i) e * (P' j).val e) *
        (ev G t (facB 𝕜 k * b j) f * (P i).val f)
      = ∑ k, ∑ i, ∑ j, ∑ e, ∑ f, F.J e f * (ev G t (facA 𝕜 k * b i) e * (P' j).val e) *
        (ev G t (facB 𝕜 k * b j) f * (P i).val f) := by
        simp_rw [sum_comm (s := (univ : Finset E)) (t := (univ : Finset (Fin 6))),
          sum_comm (s := (univ : Finset E)) (t := (univ : Finset (Fin N)))]
    _ = 0 := sum_eq_zero fun k _ => sum_eq_zero fun i _ => sum_eq_zero fun j _ => h1 k i j

/-- The values of a family at these pairs. -/
def Cross.eval (F : Cross 𝕜 G) (t : V → 𝕜) (r : ℕ) {N : ℕ} (b : Fin N → (Fun 𝕜)) :
    (Fin N → adm G t r) →ₗ[𝕜] (F.Pairing → 𝕜) where
  toFun P ef := ev G t (family G t r b P ef.val.2) ef.val.1
  map_add' P Q := by funext ef; simp only [ev, map_add, Pi.add_apply]
  map_smul' c P := by funext ef; simp only [ev, map_smul, Pi.smul_apply, RingHom.id_apply]

/-- **The dimension of the space of the values.** -/
theorem Cross.finrank_values (F : Cross 𝕜 G) (hP : ∀ z ∈ cycles 𝕜 G, ∀ z' ∈ cycles 𝕜 G, ∑ e, ∑ f, F.J e f * z e * z' f = 0) {t : V → 𝕜}
    (ht : Function.Injective t) {m N : ℕ} {b : Fin N → (Fun 𝕜)} (hb : ∀ j, b j ∈ Sy 𝕜 m) :
    2 * finrank 𝕜 (LinearMap.range (F.eval t (m + 2) b)) ≤ Fintype.card F.Pairing := by
  refine finrank_values_le (T := F.Pairing) (fun ef => ⟨(ef.val.2, ef.val.1), F.swap _ _ ef.property⟩) (fun _ => rfl)
    (c := fun ef => F.I ef.val.1 ef.val.2 * coll G t ef.val.1 ef.val.2) (fun ef => mul_ne_zero ef.property (coll_ne ht (F.indep _ _ ef.property)))
    _ fun P P' => ?_
  refine Eq.trans ?_ (F.isotropic hP hb P P')
  rw [← Fintype.sum_prod_type (f := fun ef : E × E => F.I ef.1 ef.2 * coll G t ef.1 ef.2 *
    (ev G t (family G t (m + 2) b P ef.2) ef.1 * ev G t (family G t (m + 2) b P' ef.1) ef.2))]
  refine Eq.trans (Finset.sum_subtype (univ.filter fun ef : E × E => F.I ef.1 ef.2 ≠ 0) (by simp)
    (fun ef : E × E => F.I ef.1 ef.2 * coll G t ef.1 ef.2 *
      (ev G t (family G t (m + 2) b P ef.2) ef.1 * ev G t (family G t (m + 2) b P' ef.1) ef.2))).symm ?_
  rw [sum_filter]
  refine sum_congr rfl fun ef _ => ?_
  split_ifs with h
  · rfl
  · push Not at h; rw [h]; ring

/-- The motions that belong to a family. -/
def motion (ω : V → ((E → 𝕜) →ₗ[𝕜] 𝕜)) (t : V → 𝕜) (r : ℕ) {N : ℕ} (b : Fin N → (Fun 𝕜)) (h : (Fun 𝕜)) :
    (Fin N → adm G t r) →ₗ[𝕜] (V → 𝕜 → 𝕜) where
  toFun P v u := ω v (chain G t (family G t r b P) (ell (t v) * (ell u * h)) (t v) u)
  map_add' P Q := by
    funext v u
    simp only [Pi.add_apply, ← map_add]
    congr 1
    funext f; simp only [chain, map_add, Pi.add_apply]; ring
  map_smul' c P := by
    funext v u
    simp only [Pi.smul_apply, RingHom.id_apply, ← map_smul]
    congr 1
    funext f; simp only [chain, map_smul, Pi.smul_apply, smul_eq_mul]; ring

theorem motion_apply (ω : V → ((E → 𝕜) →ₗ[𝕜] 𝕜)) (t : V → 𝕜) (r : ℕ) {N : ℕ} (b : Fin N → (Fun 𝕜)) (h : (Fun 𝕜))
    (P : Fin N → adm G t r) (v : V) (u : 𝕜) :
    motion ω t r b h P v u = ω v (chain G t (family G t r b P) (ell (t v) * (ell u * h)) (t v) u) := rfl

/-- The motion that belongs to a family with zeros at the crossings is a motion. -/
theorem motion_mem (F : Cross 𝕜 G) {ω : V → ((E → 𝕜) →ₗ[𝕜] 𝕜)}
    (hω : ∀ e, ∀ z ∈ cycles 𝕜 G, ∑ f, F.J e f * z f = ω (G.dst e) z - ω (G.src e) z)
    {t : V → 𝕜} {m N : ℕ} {b : Fin N → (Fun 𝕜)} (hb : ∀ j, b j ∈ Sy 𝕜 m) {h : (Fun 𝕜)} (hh : h ∈ Sy 𝕜 m)
    (P : Fin N → adm G t (m + 2)) (hP : F.eval t (m + 2) b P = 0) :
    motion ω t (m + 2) b h P ∈ mot G t (m + 2) := by
  set φ := family G t (m + 2) b P with hφ
  have h1 : ∀ f, φ f ∈ Sy 𝕜 m := family_mem hb P
  constructor
  · intro v
    have e1 : motion ω t (m + 2) b h P v = fun u =>
        u ^ 2 * ω v (chain G t φ (ell (t v) * h) (t v) u) - u * ω v (chain G t φ (ell (t v) * ((sig 𝕜) * h)) (t v) u) +
          ω v (chain G t φ (ell (t v) * ((pr 𝕜) * h)) (t v) u) := by
      funext u
      have e2 : ell (t v) * (ell u * h) = (u ^ 2) • (ell (t v) * h) + (-u) • (ell (t v) * ((sig 𝕜) * h)) +
          ell (t v) * ((pr 𝕜) * h) := by
        funext y w
        simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul, ell, sig, pr]; ring
      rw [motion_apply, ← hφ, e2, chain_add, chain_add, chain_smul, chain_smul, map_add, map_add, map_smul,
        map_smul, smul_eq_mul, smul_eq_mul]
      ring
    rw [e1]
    have hu : (fun u : 𝕜 => u) ∈ Pol 𝕜 1 := ⟨Polynomial.X, by simp, by simp⟩
    have hu2 : (fun u : 𝕜 => u ^ 2) ∈ Pol 𝕜 2 := ⟨Polynomial.X ^ 2, by simp, by simp⟩
    refine Submodule.add_mem _ (Submodule.sub_mem _ ?_ ?_) (Pol_le (by omega) (functional_mem h1 _ _ _))
    · have := Pol_mul hu2 (functional_mem (G := G) (t := t) h1 (ω v) (ell (t v) * h) (t v))
      rw [add_comm] at this; exact this
    · have := Pol_mul hu (functional_mem (G := G) (t := t) h1 (ω v) (ell (t v) * ((sig 𝕜) * h)) (t v))
      exact Pol_le (by omega) this
  · intro e
    have hg : ell (t (G.src e)) * (ell (t (G.dst e)) * h) ∈ Sy 𝕜 (m + 2) := ell_mul_mem _ (ell_mul_mem _ hh)
    have h6 := F.step hω e (family_cycle b P hg (t (G.src e)) (t (G.dst e)))
      (fun f hI => by
        have h6 : φ f (t (G.src e)) (t (G.dst e)) = 0 := congrFun hP ⟨(e, f), hI⟩
        simp only [chain]; rw [← hφ, h6, mul_zero])
      (fun v hv f hf => by
        simp only [chain]
        rcases hv with h7 | h7
        · rw [h7, ev_ell_mul hf, zero_mul]
        · rw [h7, mul_left_comm, ev_ell_mul hf, zero_mul])
    rw [motion_apply, motion_apply, ← hφ, h6]
    congr 1
    funext f
    simp only [chain]
    rw [symm_of_mem (h1 f), mul_left_comm]

/-- **The algebraic form of the crossing inequality,** if a family is zero whenever it vanishes at all crossings and has trivial motions. -/
theorem Cross.count (F : Cross 𝕜 G) {ω : V → ((E → 𝕜) →ₗ[𝕜] 𝕜)} (hω : ∀ e, ∀ z ∈ cycles 𝕜 G, ∑ f, F.J e f * z f = ω (G.dst e) z - ω (G.src e) z)
    (m : ℕ) (hn : m + 2 < Fintype.card V) {t : V → 𝕜} (ht : Function.Injective t)
    (hker : ∀ φ : E → (Fun 𝕜), (∀ f, φ f ∈ Sy 𝕜 m) → (∀ g ∈ Sy 𝕜 (m + 2), ∀ x u, chain G t φ g x u ∈ cycles 𝕜 G) →
      (∀ e f, F.I e f ≠ 0 → φ f (t (G.src e)) (t (G.dst e)) = 0) →
      (∃ H : (Fun 𝕜) →ₗ[𝕜] (Fun 𝕜), (∀ h ∈ Sy 𝕜 m, H h ∈ Sy 𝕜 (m + 2)) ∧ ∀ v u, ∀ h ∈ Sy 𝕜 m,
        ω v (chain G t φ (ell (t v) * (ell u * h)) (t v) u) = H h (t v) u) → ∀ f, φ f = 0) :
    2 * (((m + 2).choose 2 : ℕ) * ((Fintype.card E : ℤ) - (m + 3) * Fintype.card V + ((m + 4).choose 2 : ℕ))) ≤ Fintype.card F.Pairing := by
  classical
  set N := finrank 𝕜 (Sy 𝕜 m) with hN
  let B : Basis (Fin N) 𝕜 (Sy 𝕜 m) := finBasis 𝕜 (Sy 𝕜 m)
  let b : Fin N → (Fun 𝕜) := fun j => (B j).val
  have hb : ∀ j, b j ∈ Sy 𝕜 m := fun j => (B j).property
  let ε := F.eval t (m + 2) b
  let K := LinearMap.ker ε
  have hε : ∀ P : K, F.eval t (m + 2) b P.val = 0 := fun P => LinearMap.mem_ker.mp P.property
  let θ : Fin N → (K →ₗ[𝕜] mot G t (m + 2)) := fun j =>
    ((motion ω t (m + 2) b (b j)).comp K.subtype).codRestrict _
      (fun P => motion_mem F hω hb (hb j) P.val (hε P))
  let T : Submodule 𝕜 (mot G t (m + 2)) := (triv t (m + 2)).comap (mot G t (m + 2)).subtype
  have hT : finrank 𝕜 T = finrank 𝕜 (Sy 𝕜 (m + 2)) := by
    rw [← finrank_triv ht hn]
    exact (Submodule.comapSubtypeEquivOfLe (triv_le t (m + 2))).finrank_eq
  have hK := finrank_le_of_quotient (K := ↥K) (M := ↥(mot G t (m + 2))) (N := N) θ T (by
    intro P hPT
    have h1 : ∀ j, ∃ H ∈ Sy 𝕜 (m + 2), ∀ v u, motion ω t (m + 2) b (b j) P.val v u = H (t v) u := by
      intro j
      obtain ⟨H, hH, hH'⟩ := hPT j
      exact ⟨H, hH, fun v u => (congrFun (congrFun hH' v) u).symm⟩
    choose H hH hHm using h1
    -- a linear map with these values
    obtain ⟨L, hL⟩ := LinearMap.exists_extend (B.constr 𝕜 H)
    have hL1 : ∀ h : Sy 𝕜 m, L h.val = B.constr 𝕜 H h := fun h => LinearMap.congr_fun hL h
    have hL2 : ∀ h : Sy 𝕜 m, L h.val = ∑ j, B.repr h j • H j := by
      intro h; rw [hL1, Basis.constr_apply_fintype]; rfl
    have hz := hker (family G t (m + 2) b P.val) (family_mem hb P.val)
      (fun g hg x u => family_cycle b P.val hg x u)
      (fun e f hI => congrFun (hε P) ⟨(e, f), hI⟩)
      ⟨L, fun h hh => by
        rw [hL2 ⟨h, hh⟩]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hH j), by
        intro v u h hh
        have e1 : h = ∑ j, B.repr ⟨h, hh⟩ j • b j := by
          have := congrArg Subtype.val (B.sum_repr ⟨h, hh⟩)
          rw [Submodule.coe_sum] at this
          exact this.symm
        have e2 : ell (t v) * (ell u * h) = ∑ j, B.repr ⟨h, hh⟩ j • (ell (t v) * (ell u * b j)) := by
          conv_lhs => rw [e1]
          rw [mul_sum, mul_sum]
          apply sum_congr rfl; intro j _
          rw [mul_smul_comm, mul_smul_comm]
        rw [hL2 ⟨h, hh⟩, ← chainL_apply, e2, map_sum, map_sum, Finset.sum_apply, Finset.sum_apply]
        apply sum_congr rfl; intro j _
        rw [map_smul, map_smul, chainL_apply, Pi.smul_apply, Pi.smul_apply, ← hHm j v u, motion_apply]⟩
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
  have h1 := F.finrank_values (fun z hz z' hz' => F.pairs hω hz hz') ht hb
  have h2 := ε.finrank_range_add_finrank_ker
  rw [finrank_pi_fintype, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h2
  have h3 := finrank_adm (G := G) t (m + 2)
  rw [hT] at hK
  rw [finrank_Sy] at hK
  have h2' : (finrank 𝕜 (LinearMap.range ε) : ℤ) + finrank 𝕜 K = N * finrank 𝕜 (adm G t (m + 2)) := by exact_mod_cast h2
  have h1' : 2 * (finrank 𝕜 (LinearMap.range ε) : ℤ) ≤ Fintype.card F.Pairing := by exact_mod_cast h1
  have h3' : (Fintype.card E : ℤ) + finrank 𝕜 (mot G t (m + 2)) ≤
      finrank 𝕜 (adm G t (m + 2)) + (m + 2 + 1) * Fintype.card V := by exact_mod_cast h3
  have hK' : (finrank 𝕜 K : ℤ) + N * ((m + 2 + 2).choose 2 : ℕ) ≤ N * finrank 𝕜 (mot G t (m + 2)) := by exact_mod_cast hK
  have hN0 : (0 : ℤ) ≤ N := Nat.cast_nonneg _
  have h7 := mul_le_mul_of_nonneg_left h3' hN0
  have h8 : (N : ℤ) = ((m + 2).choose 2 : ℕ) := by rw [hN, finrank_Sy]
  rw [← h8, show m + 4 = m + 2 + 2 from rfl]
  generalize (((m + 2 + 2).choose 2 : ℕ) : ℤ) = C at *
  linarith

end OddCrossing
