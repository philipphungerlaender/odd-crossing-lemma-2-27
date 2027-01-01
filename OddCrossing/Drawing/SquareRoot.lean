module

public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.Algebra.Field

/-! Continuous square roots of functions without zeros, and their change of sign along paths and around rectangles.
This replaces winding numbers modulo two. -/

@[expose] public section

noncomputable section
open Set
open scoped Classical

namespace OddCrossing

/-- A function without zeros on a retract of a simply connected space has a continuous square root. -/
theorem exists_root_of_retract {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X] [SimplyConnectedSpace X]
    {S : Set X} (r : X → X) (hr : Continuous r) (hrS : ∀ x, r x ∈ S) (hid : ∀ x ∈ S, r x = x) {φ : X → ℂ}
    (hφ : ContinuousOn φ S) (h0 : ∀ x ∈ S, φ x ≠ 0) : ∃ σ : X → ℂ, Continuous σ ∧ ∀ x ∈ S, σ x ^ 2 = φ x := by
  obtain ⟨σ, hσ, h2⟩ := Complex.exists_continuousOn_pow_eq (U := (univ : Set X)) (g := φ ∘ r) (n := 2)
    ((Homeomorph.Set.univ X).toHomotopyEquiv.simplyConnectedSpace_iff.mpr inferInstance) isOpen_univ
    (hφ.comp hr.continuousOn fun x _ => hrS x) (by
      rintro ⟨x, -, hx⟩
      exact h0 _ (hrS x) hx) two_ne_zero
  exact ⟨σ, continuousOn_univ.mp hσ, fun x hx => by rw [h2, Function.comp_apply, hid x hx]⟩

/-- The projection to an interval. -/
def clamp (m M t : ℝ) : ℝ := max m (min t M)

theorem continuous_clamp (m M : ℝ) : Continuous (clamp m M) := by unfold clamp; fun_prop

theorem clamp_mem {m M : ℝ} (h : m ≤ M) (t : ℝ) : clamp m M t ∈ Icc m M :=
  ⟨le_max_left _ _, max_le h (min_le_right _ _)⟩

theorem clamp_of_mem {m M t : ℝ} (h : t ∈ Icc m M) : clamp m M t = t := by
  unfold clamp; rw [min_eq_left h.2, max_eq_right h.1]

theorem exists_root {φ : ℝ → ℂ} {m M : ℝ} (h : m ≤ M) (hφ : ContinuousOn φ (Icc m M))
    (h0 : ∀ t ∈ Icc m M, φ t ≠ 0) : ∃ σ : ℝ → ℂ, Continuous σ ∧ ∀ t ∈ Icc m M, σ t ^ 2 = φ t :=
  exists_root_of_retract (clamp m M) (continuous_clamp m M) (clamp_mem h) (fun _ => clamp_of_mem) hφ h0

theorem exists_root_rect {F : ℝ × ℝ → ℂ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hF : ContinuousOn F (Icc a b ×ˢ Icc c d)) (h0 : ∀ x ∈ Icc a b ×ˢ Icc c d, F x ≠ 0) :
    ∃ σ : ℝ × ℝ → ℂ, Continuous σ ∧ ∀ x ∈ Icc a b ×ˢ Icc c d, σ x ^ 2 = F x :=
  exists_root_of_retract (fun x => (clamp a b x.1, clamp c d x.2))
    (((continuous_clamp a b).comp continuous_fst).prodMk ((continuous_clamp c d).comp continuous_snd))
    (fun x => Set.mk_mem_prod (clamp_mem hab x.1) (clamp_mem hcd x.2))
    (fun _ hx => Prod.ext (clamp_of_mem hx.1) (clamp_of_mem hx.2)) hF h0

/-- The quotient of the values at `b` and `a` of a continuous square root of `φ` along the way from `a` to `b`. -/
def ratio (φ : ℝ → ℂ) (a b : ℝ) : ℂ :=
  if h : ∃ σ : ℝ → ℂ, ContinuousOn σ (uIcc a b) ∧ ∀ t ∈ uIcc a b, σ t ^ 2 = φ t then h.choose b / h.choose a else 1

theorem ratio_eq {φ σ : ℝ → ℂ} {a b : ℝ} (hσ : ContinuousOn σ (uIcc a b)) (h2 : ∀ t ∈ uIcc a b, σ t ^ 2 = φ t)
    (h0 : ∀ t ∈ uIcc a b, φ t ≠ 0) : ratio φ a b = σ b / σ a := by
  have h : ∃ σ : ℝ → ℂ, ContinuousOn σ (uIcc a b) ∧ ∀ t ∈ uIcc a b, σ t ^ 2 = φ t := ⟨σ, hσ, h2⟩
  unfold ratio
  rw [dite_eq_left h]
  obtain ⟨h3, h4⟩ := h.choose_spec
  have h5 : ∀ {t}, t ∈ uIcc a b → σ t ≠ 0 := by
    intro t ht h6
    apply h0 t ht
    rw [← h2 t ht, h6]; simp
  rcases isPreconnected_uIcc.eq_or_eq_neg_of_sq_eq h3 hσ
    (fun t ht => by simp only [Pi.pow_apply]; rw [h4 t ht, h2 t ht]) h5 with h6 | h6
  · rw [h6 left_mem_uIcc, h6 right_mem_uIcc]
  · rw [h6 left_mem_uIcc, h6 right_mem_uIcc]
    simp only [Pi.neg_apply, neg_div_neg_eq]

/-- `φ` is continuous and has no zeros on the interval from `a` to `b`. -/
structure Good (φ : ℝ → ℂ) (a b : ℝ) : Prop where
  cont : ContinuousOn φ (uIcc a b)
  ne : ∀ t ∈ uIcc a b, φ t ≠ 0

theorem Good.symm {φ : ℝ → ℂ} {a b : ℝ} (h : Good φ a b) : Good φ b a :=
  ⟨by rw [uIcc_comm]; exact h.cont, by rw [uIcc_comm]; exact h.ne⟩

theorem Good.exists_root {φ : ℝ → ℂ} {a b : ℝ} (h : Good φ a b) :
    ∃ σ : ℝ → ℂ, Continuous σ ∧ ∀ t ∈ uIcc a b, σ t ^ 2 = φ t :=
  OddCrossing.exists_root inf_le_sup h.cont h.ne

theorem Good.root_ne {φ σ : ℝ → ℂ} {a b : ℝ} (h : Good φ a b) (h2 : ∀ t ∈ uIcc a b, σ t ^ 2 = φ t) {t : ℝ}
    (ht : t ∈ uIcc a b) : σ t ≠ 0 := by
  intro h6
  apply h.ne t ht
  rw [← h2 t ht, h6]; simp

theorem ratio_sq {φ : ℝ → ℂ} {a b : ℝ} (h : Good φ a b) : ratio φ a b ^ 2 = φ b / φ a := by
  obtain ⟨σ, h1, h2⟩ := h.exists_root
  rw [ratio_eq h1.continuousOn h2 h.ne, div_pow, h2 _ right_mem_uIcc, h2 _ left_mem_uIcc]

theorem ratio_ne_zero {φ : ℝ → ℂ} {a b : ℝ} (h : Good φ a b) : ratio φ a b ≠ 0 := by
  intro h1
  have h2 := ratio_sq h
  rw [h1] at h2
  exact div_ne_zero (h.ne _ right_mem_uIcc) (h.ne _ left_mem_uIcc) (by rw [← h2]; simp)

theorem ratio_symm {φ : ℝ → ℂ} {a b : ℝ} (h : Good φ a b) : ratio φ b a = (ratio φ a b)⁻¹ := by
  obtain ⟨σ, h1, h2⟩ := h.exists_root
  rw [ratio_eq h1.continuousOn h2 h.ne, ratio_eq h1.continuousOn (by rw [uIcc_comm]; exact h2) h.symm.ne, inv_div]

/-- Composition of two ways inside an interval. -/
theorem ratio_mul {φ : ℝ → ℂ} {m M a b c : ℝ} (h : Good φ m M) (ha : a ∈ uIcc m M) (hb : b ∈ uIcc m M)
    (hc : c ∈ uIcc m M) : ratio φ a b * ratio φ b c = ratio φ a c := by
  obtain ⟨σ, h1, h2⟩ := h.exists_root
  have key : ∀ {x y}, x ∈ uIcc m M → y ∈ uIcc m M → ratio φ x y = σ y / σ x := by
    intro x y hx hy
    have h3 := uIcc_subset_uIcc hx hy
    exact ratio_eq h1.continuousOn (fun t ht => h2 t (h3 ht)) (fun t ht => h.ne t (h3 ht))
  rw [key ha hb, key hb hc, key ha hc]
  have := h.root_ne h2 hb
  have := h.root_ne h2 ha
  field_simp

theorem ratio_congr {φ ψ : ℝ → ℂ} {a b : ℝ} (h : Good φ a b) (hψ : ∀ t ∈ uIcc a b, ψ t = φ t) :
    ratio ψ a b = ratio φ a b := by
  obtain ⟨σ, h1, h2⟩ := h.exists_root
  rw [ratio_eq h1.continuousOn h2 h.ne, ratio_eq h1.continuousOn (fun t ht => by rw [h2 t ht, hψ t ht])
    (fun t ht => by rw [hψ t ht]; exact h.ne t ht)]

theorem Good.const_mul {φ : ℝ → ℂ} {a b : ℝ} (h : Good φ a b) {c : ℂ} (hc : c ≠ 0) : Good (fun t => c * φ t) a b :=
  ⟨continuousOn_const.mul h.cont, fun t ht => mul_ne_zero hc (h.ne t ht)⟩

theorem ratio_const_mul {φ : ℝ → ℂ} {a b : ℝ} (h : Good φ a b) {c : ℂ} (hc : c ≠ 0) :
    ratio (fun t => c * φ t) a b = ratio φ a b := by
  obtain ⟨σ, h1, h2⟩ := h.exists_root
  obtain ⟨s, hs⟩ : ∃ s : ℂ, s ^ 2 = c := ⟨_, Complex.cpow_nat_inv_pow c two_ne_zero⟩
  have hs0 : s ≠ 0 := by rintro rfl; exact hc (by rw [← hs]; simp)
  rw [ratio_eq h1.continuousOn h2 h.ne, ratio_eq (σ := fun t => s * σ t) (by fun_prop)
    (fun t ht => by rw [mul_pow, h2 t ht, hs]) (h.const_mul hc).ne, mul_div_mul_left _ _ hs0]

theorem ratio_neg {φ : ℝ → ℂ} {a b : ℝ} (h : Good φ a b) : ratio (fun t => -φ t) a b = ratio φ a b := by
  have := ratio_const_mul h (c := -1) (by norm_num)
  simpa using this

/-- Change of the parameter. -/
theorem ratio_comp {φ : ℝ → ℂ} {u : ℝ → ℝ} {a b m M : ℝ} (h : Good φ m M) (hu : ContinuousOn u (uIcc a b))
    (hm : ∀ t ∈ uIcc a b, u t ∈ uIcc m M) : ratio (fun t => φ (u t)) a b = ratio φ (u a) (u b) := by
  obtain ⟨σ, h1, h2⟩ := h.exists_root
  have h3 := uIcc_subset_uIcc (hm a left_mem_uIcc) (hm b right_mem_uIcc)
  rw [ratio_eq (σ := σ) h1.continuousOn (fun t ht => h2 t (h3 ht)) (fun t ht => h.ne t (h3 ht)),
    ratio_eq (σ := fun t => σ (u t)) (h1.comp_continuousOn hu) (fun t ht => h2 _ (hm t ht))
      (fun t ht => h.ne _ (hm t ht))]

/-- A function without zeros on a rectangle. -/
structure GoodRect (F : ℝ → ℝ → ℂ) (a b c d : ℝ) : Prop where
  cont : ContinuousOn (fun x : ℝ × ℝ => F x.1 x.2) (uIcc a b ×ˢ uIcc c d)
  ne : ∀ s ∈ uIcc a b, ∀ t ∈ uIcc c d, F s t ≠ 0

theorem GoodRect.row {F : ℝ → ℝ → ℂ} {a b c d : ℝ} (h : GoodRect F a b c d) {t : ℝ} (ht : t ∈ uIcc c d) :
    Good (fun s => F s t) a b :=
  ⟨h.cont.comp (f := fun s => (s, t)) (by fun_prop) fun _ hs => ⟨hs, ht⟩, fun s hs => h.ne s hs t ht⟩

theorem GoodRect.col {F : ℝ → ℝ → ℂ} {a b c d : ℝ} (h : GoodRect F a b c d) {s : ℝ} (hs : s ∈ uIcc a b) :
    Good (F s) c d :=
  ⟨h.cont.comp (f := fun t => (s, t)) (by fun_prop) fun _ ht => ⟨hs, ht⟩, fun t ht => h.ne s hs t ht⟩

/-- Around a rectangle without zeros the square root does not change its sign. -/
theorem ratio_rect {F : ℝ → ℝ → ℂ} {a b c d : ℝ} (h : GoodRect F a b c d) :
    ratio (fun s => F s c) a b * ratio (F b) c d = ratio (F a) c d * ratio (fun s => F s d) a b := by
  obtain ⟨σ, h1, h2⟩ := exists_root_rect (F := fun x => F x.1 x.2) (inf_le_sup (a := a) (b := b))
    (inf_le_sup (a := c) (b := d)) h.cont (fun x hx => h.ne _ hx.1 _ hx.2)
  have hr : ∀ t ∈ uIcc c d, ratio (fun s => F s t) a b = σ (b, t) / σ (a, t) := fun t ht =>
    ratio_eq (σ := fun s => σ (s, t)) (by fun_prop) (fun s hs => h2 (s, t) ⟨hs, ht⟩) (h.row ht).ne
  have hc : ∀ s ∈ uIcc a b, ratio (F s) c d = σ (s, d) / σ (s, c) := fun s hs =>
    ratio_eq (σ := fun t => σ (s, t)) (by fun_prop) (fun t ht => h2 (s, t) ⟨hs, ht⟩) (h.col hs).ne
  have h0 : ∀ s ∈ uIcc a b, ∀ t ∈ uIcc c d, σ (s, t) ≠ 0 := by
    intro s hs t ht h3
    apply h.ne s hs t ht
    have := h2 (s, t) ⟨hs, ht⟩
    rw [h3] at this
    simpa using this.symm
  rw [hr c left_mem_uIcc, hr d right_mem_uIcc, hc a left_mem_uIcc, hc b right_mem_uIcc]
  have := h0 a left_mem_uIcc c left_mem_uIcc
  have := h0 a left_mem_uIcc d right_mem_uIcc
  have := h0 b right_mem_uIcc c left_mem_uIcc
  field_simp

end OddCrossing
