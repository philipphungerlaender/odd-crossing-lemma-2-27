module

public import OddCrossing.Drawing.Turn
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.MonotoneContinuity

/-! Two arcs `f` and `g` that cross at a point: the turn of `f s - g t` around a narrow strip is `-1`. -/

@[expose] public section

noncomputable section
open Set
open scoped Classical

namespace OddCrossing

/-- A path inside an arc can be written as a change of the parameter. -/
theorem exists_param {f : ℝ → ℂ} (hf : ContinuousOn f (Icc 0 1)) (hi : InjOn f (Icc 0 1)) {φ : ℝ → ℂ} {r : ℝ}
    (hφ : ContinuousOn φ (Icc (-r) r)) (hφi : InjOn φ (Icc (-r) r)) (h : ∀ s ∈ Icc (-r) r, φ s ∈ f '' Ioo 0 1) :
    ∃ u : ℝ → ℝ, ContinuousOn u (Icc (-r) r) ∧ InjOn u (Icc (-r) r) ∧
      ∀ s ∈ Icc (-r) r, u s ∈ Ioo (0 : ℝ) 1 ∧ f (u s) = φ s := by
  choose! u hu1 hu2 using h
  refine ⟨u, ?_, ?_, fun s hs => ⟨hu1 s hs, hu2 s hs⟩⟩
  · have hF : Continuous ((Icc (0 : ℝ) 1).domRestrict f) := continuousOn_iff_continuous_domRestrict.mp hf
    have hE := hF.isClosedEmbedding (injOn_iff_injective.mp hi)
    let v : Icc (-r) r → Icc (0 : ℝ) 1 := fun s => ⟨u s.val, Ioo_subset_Icc_self (hu1 s.val s.property)⟩
    have hv : Continuous v := by
      rw [hE.isInducing.continuous_iff]
      have h1 : (Icc (0 : ℝ) 1).domRestrict f ∘ v = (Icc (-r) r).domRestrict φ := by
        funext s; exact hu2 s.val s.property
      rw [h1]
      exact continuousOn_iff_continuous_domRestrict.mp hφ
    rw [continuousOn_iff_continuous_domRestrict]
    exact continuous_subtypeVal.comp hv
  · intro s hs t ht hst
    apply hφi hs ht
    rw [← hu2 s hs, ← hu2 t ht, hst]

/-- Change of both parameters. -/
theorem turn_param {F F' : ℝ → ℝ → ℂ} {u v : ℝ → ℝ} {r : ℝ} (hu : ContinuousOn u (uIcc (-r) r))
    (hv : ContinuousOn v (uIcc (-r) r)) (hum : ∀ s ∈ uIcc (-r) r, u s ∈ uIcc (u (-r)) (u r))
    (hvm : ∀ s ∈ uIcc (-r) r, v s ∈ uIcc (v (-r)) (v r))
    (hF : ∀ s ∈ uIcc (-r) r, ∀ t ∈ uIcc (-r) r, F (u s) (v t) = F' s t)
    (h1 : ∀ t, t = -r ∨ t = r → Good (fun s => F s (v t)) (u (-r)) (u r))
    (h2 : ∀ s, s = -r ∨ s = r → Good (F (u s)) (v (-r)) (v r)) :
    turn F (u (-r)) (u r) (v (-r)) (v r) = turn F' (-r) r (-r) r := by
  have e1 : ∀ t, t = -r ∨ t = r → ratio (fun s => F s (v t)) (u (-r)) (u r) = ratio (fun s => F' s t) (-r) r := by
    intro t ht
    have ht' : t ∈ uIcc (-r) r := by rcases ht with rfl | rfl <;> simp
    rw [← ratio_comp (h1 t ht) hu hum]
    symm
    apply ratio_congr
    · exact ⟨(h1 t ht).cont.comp hu hum, fun s hs => (h1 t ht).ne _ (hum s hs)⟩
    · exact fun s hs => (hF s hs t ht').symm
  have e2 : ∀ s, s = -r ∨ s = r → ratio (F (u s)) (v (-r)) (v r) = ratio (F' s) (-r) r := by
    intro s hs
    have hs' : s ∈ uIcc (-r) r := by rcases hs with rfl | rfl <;> simp
    rw [← ratio_comp (h2 s hs) hv hvm]
    symm
    apply ratio_congr
    · exact ⟨(h2 s hs).cont.comp hv hvm, fun t ht => (h2 s hs).ne _ (hvm t ht)⟩
    · exact fun t ht => (hF s hs' t ht).symm
  unfold turn
  rw [e1 _ (Or.inl rfl), e1 _ (Or.inr rfl), e2 _ (Or.inl rfl), e2 _ (Or.inr rfl)]

variable {f g : ℝ → ℂ}

theorem good_row (hf : ContinuousOn f (Icc 0 1)) {a b t : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (h : ∀ s ∈ uIcc a b, f s ≠ g t) : Good (fun s => f s - g t) a b := by
  have h1 : uIcc a b ⊆ Icc 0 1 := by
    rw [← uIcc_of_le (zero_le_one (α := ℝ))] at *; exact uIcc_subset_uIcc ha hb
  exact ⟨(hf.mono h1).sub continuousOn_const, fun s hs => sub_ne_zero.mpr (h s hs)⟩

theorem good_col (hg : ContinuousOn g (Icc 0 1)) {c d s : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) (hd : d ∈ Icc (0 : ℝ) 1)
    (h : ∀ t ∈ uIcc c d, f s ≠ g t) : Good (fun t => f s - g t) c d := by
  have h1 : uIcc c d ⊆ Icc 0 1 := by
    rw [← uIcc_of_le (zero_le_one (α := ℝ))] at *; exact uIcc_subset_uIcc hc hd
  exact ⟨continuousOn_const.sub (hg.mono h1), fun t ht => sub_ne_zero.mpr (h t ht)⟩

theorem good_rect (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) {a b c d : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) (hd : d ∈ Icc (0 : ℝ) 1)
    (h : ∀ s ∈ uIcc a b, ∀ t ∈ uIcc c d, f s ≠ g t) : GoodRect (fun s t => f s - g t) a b c d := by
  have h1 : uIcc a b ⊆ Icc 0 1 := by
    rw [← uIcc_of_le (zero_le_one (α := ℝ))] at *; exact uIcc_subset_uIcc ha hb
  have h2 : uIcc c d ⊆ Icc 0 1 := by
    rw [← uIcc_of_le (zero_le_one (α := ℝ))] at *; exact uIcc_subset_uIcc hc hd
  exact ⟨((hf.mono h1).comp continuousOn_fst fun x (hx : x ∈ uIcc a b ×ˢ uIcc c d) => hx.1).sub
    ((hg.mono h2).comp continuousOn_snd fun x (hx : x ∈ uIcc a b ×ˢ uIcc c d) => hx.2), fun s hs t ht => sub_ne_zero.mpr (h s hs t ht)⟩

/-- A crossing, with increasing parameters. -/
theorem turn_strip_mono (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) (hgi : InjOn g (Icc 0 1))
    {ψ : ℝ × ℝ → ℂ} {r : ℝ} (hr : 0 < r) (hψ : ContinuousOn ψ (Icc (-r) r ×ˢ Icc (-r) r))
    (hi : InjOn ψ (Icc (-r) r ×ˢ Icc (-r) r)) {u v : ℝ → ℝ} (hu : ContinuousOn u (Icc (-r) r))
    (hv : ContinuousOn v (Icc (-r) r)) (hum : StrictMonoOn u (Icc (-r) r)) (hvm : StrictMonoOn v (Icc (-r) r))
    (hu1 : ∀ s ∈ Icc (-r) r, u s ∈ Ioo (0 : ℝ) 1 ∧ f (u s) = ψ (s, 0))
    (hv1 : ∀ s ∈ Icc (-r) r, v s ∈ Ioo (0 : ℝ) 1 ∧ g (v s) = ψ (0, s))
    (hsep : ∀ s ∈ Icc (-r) r, ψ (s, 0) ∈ g '' Icc 0 1 → s = 0) :
    turn (fun s t => f s - g t) (u (-r)) (u r) 0 1 = -1 := by
  have hl : -r ∈ Icc (-r) r := ⟨le_rfl, by linarith⟩
  have hr' : r ∈ Icc (-r) r := ⟨by linarith, le_rfl⟩
  have h0 : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
  have hR : uIcc (-r) r = Icc (-r) r := uIcc_of_le (by linarith)
  have hult : u (-r) < u r := hum hl hr' (by linarith)
  have hvlt : v (-r) < v r := hvm hl hr' (by linarith)
  -- the only common point in the strip
  have key : ∀ s ∈ uIcc (u (-r)) (u r), ∀ t ∈ Icc (0 : ℝ) 1, f s = g t → s = u 0 ∧ t = v 0 := by
    intro s hs t ht hst
    rw [uIcc_of_le hult.le] at hs
    obtain ⟨s', hs', rfl⟩ := intermediate_value_Icc (by linarith : -r ≤ r) hu hs
    rw [(hu1 s' hs').2] at hst
    have h1 := hsep s' hs' ⟨t, ht, hst.symm⟩
    subst h1
    refine ⟨rfl, hgi ht (Ioo_subset_Icc_self (hv1 0 h0).1) ?_⟩
    rw [(hv1 0 h0).2, hst]
  have hus : ∀ s ∈ Icc (-r) r, u s ∈ uIcc (u (-r)) (u r) := fun s hs => by
    rw [uIcc_of_le hult.le]
    exact ⟨hum.monotoneOn hl hs hs.1, hum.monotoneOn hs hr' hs.2⟩
  have hvs : ∀ s ∈ Icc (-r) r, v s ∈ uIcc (v (-r)) (v r) := fun s hs => by
    rw [uIcc_of_le hvlt.le]
    exact ⟨hvm.monotoneOn hl hs hs.1, hvm.monotoneOn hs hr' hs.2⟩
  have hu01 : ∀ s ∈ Icc (-r) r, u s ∈ Icc (0 : ℝ) 1 := fun s hs => Ioo_subset_Icc_self (hu1 s hs).1
  have hv01 : ∀ s ∈ Icc (-r) r, v s ∈ Icc (0 : ℝ) 1 := fun s hs => Ioo_subset_Icc_self (hv1 s hs).1
  have z01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have o01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hne : ∀ s, s = -r ∨ s = r → s ∈ Icc (-r) r ∧ s ≠ 0 := by
    rintro s (rfl | rfl)
    · exact ⟨hl, neg_ne_zero.mpr hr.ne'⟩
    · exact ⟨hr', hr.ne'⟩
  -- the sides of the strip
  have hcol : ∀ s, s = -r ∨ s = r → Good (fun t => f (u s) - g t) 0 1 := by
    intro s hs
    obtain ⟨h1, h2⟩ := hne s hs
    apply good_col hg z01 o01
    intro t ht h3
    rw [uIcc_of_le zero_le_one] at ht
    exact h2 (hum.injOn h1 h0 (key _ (hus s h1) t ht h3).1)
  have hrow : ∀ t, t = -r ∨ t = r → Good (fun s => f s - g (v t)) (u (-r)) (u r) := by
    intro t ht
    obtain ⟨h1, h2⟩ := hne t ht
    apply good_row hf (hu01 _ hl) (hu01 _ hr')
    intro s hs h3
    exact h2 (hvm.injOn h1 h0 (key s hs _ (hv01 t h1) h3).2)
  have hsub : ∀ {c d : ℝ}, c ∈ Icc (0 : ℝ) 1 → d ∈ Icc (0 : ℝ) 1 → uIcc c d ⊆ uIcc 0 1 := by
    intro c d hc hd
    rw [← uIcc_of_le (zero_le_one (α := ℝ))] at hc hd
    exact uIcc_subset_uIcc hc hd
  have hcol' : ∀ s, s = -r ∨ s = r → ∀ {c d : ℝ}, c ∈ Icc (0 : ℝ) 1 → d ∈ Icc (0 : ℝ) 1 →
      Good (fun t => f (u s) - g t) c d := fun s hs c d hc hd =>
    ⟨(hcol s hs).cont.mono (hsub hc hd), fun t ht => (hcol s hs).ne t (hsub hc hd ht)⟩
  -- the middle part
  have h1 : turn (fun s t => f s - g t) (u (-r)) (u r) (v (-r)) (v r) = -1 := by
    rw [turn_param (F := fun s t => f s - g t) (F' := fun s t => ψ (s, 0) - ψ (0, t)) (by rw [hR]; exact hu)
      (by rw [hR]; exact hv) (by rw [hR]; exact hus) (by rw [hR]; exact hvs)
      (by rw [hR]; intro s hs t ht; rw [(hu1 s hs).2, (hv1 t ht).2]) hrow
      (fun s hs => hcol' s hs (hv01 _ hl) (hv01 _ hr'))]
    exact turn_embedded hr hψ hi
  -- the lower and the upper part
  have hv0 : v (-r) < v 0 := hvm hl h0 (by linarith)
  have hv2 : v 0 < v r := hvm h0 hr' hr
  have h2 : turn (fun s t => f s - g t) (u (-r)) (u r) 0 (v (-r)) = 1 := by
    apply turn_good
    apply good_rect hf hg (hu01 _ hl) (hu01 _ hr') z01 (hv01 _ hl)
    intro s hs t ht h3
    rw [uIcc_of_le (hv01 _ hl).1] at ht
    have := (key s hs t ⟨ht.1, ht.2.trans (hv01 _ hl).2⟩ h3).2
    linarith [ht.2]
  have h3 : turn (fun s t => f s - g t) (u (-r)) (u r) (v r) 1 = 1 := by
    apply turn_good
    apply good_rect hf hg (hu01 _ hl) (hu01 _ hr') (hv01 _ hr') o01
    intro s hs t ht h3
    rw [uIcc_of_le (hv01 _ hr').2] at ht
    have := (key s hs t ⟨(hv01 _ hr').1.trans ht.1, ht.2⟩ h3).2
    linarith [ht.1]
  have h4 := turn_mul' (F := fun s t => f s - g t) (a := u (-r)) (b := u r) (c := 0) (d := v (-r)) (e := v r)
    (hcol' _ (Or.inl rfl) z01 (hv01 _ hr')) (hcol' _ (Or.inr rfl) z01 (hv01 _ hr'))
    (by rw [uIcc_of_le (hv01 _ hr').1]; exact ⟨(hv01 _ hl).1, hvlt.le⟩) (hrow _ (Or.inl rfl))
  have h5 := turn_mul' (F := fun s t => f s - g t) (a := u (-r)) (b := u r) (c := 0) (d := v r) (e := 1)
    (hcol _ (Or.inl rfl)) (hcol _ (Or.inr rfl)) (by rw [uIcc_of_le zero_le_one]; exact hv01 _ hr')
    (hrow _ (Or.inr rfl))
  rw [← h5, ← h4, h1, h2, h3]
  norm_num

/-- An injective continuous function on a symmetric interval is increasing up to a change of the direction. -/
theorem exists_sign {u : ℝ → ℝ} {r : ℝ} (hr : 0 < r) (hu : ContinuousOn u (Icc (-r) r)) (hi : InjOn u (Icc (-r) r)) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ StrictMonoOn (fun s => u (σ * s)) (Icc (-r) r) := by
  rcases hu.strictMonoOn_of_injOn_Icc' (by linarith) hi with h | h
  · exact ⟨1, Or.inl rfl, by simpa using h⟩
  · refine ⟨-1, Or.inr rfl, fun s hs t ht hst => ?_⟩
    have h1 : ∀ x ∈ Icc (-r) r, -1 * x ∈ Icc (-r) r := fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩
    exact h (h1 t ht) (h1 s hs) (by linarith)

/-- A crossing: the turn around a narrow strip is `-1`. -/
theorem turn_strip (hf : ContinuousOn f (Icc 0 1)) (hfi : InjOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1))
    (hgi : InjOn g (Icc 0 1)) {ψ : ℝ × ℝ → ℂ} {r : ℝ} (hr : 0 < r)
    (hψ : ContinuousOn ψ (Icc (-r) r ×ˢ Icc (-r) r)) (hi : InjOn ψ (Icc (-r) r ×ˢ Icc (-r) r))
    (hψf : ∀ s ∈ Icc (-r) r, ψ (s, 0) ∈ f '' Ioo 0 1) (hψg : ∀ t ∈ Icc (-r) r, ψ (0, t) ∈ g '' Ioo 0 1)
    (hsep : ∀ s ∈ Icc (-r) r, ψ (s, 0) ∈ g '' Icc 0 1 → s = 0) {s₀ : ℝ} (hs₀ : s₀ ∈ Icc (0 : ℝ) 1)
    (h0 : f s₀ = ψ (0, 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b, a ∈ Ioo (s₀ - ε) s₀ ∧ b ∈ Ioo s₀ (s₀ + ε) ∧ a ∈ Icc (0 : ℝ) 1 ∧ b ∈ Icc (0 : ℝ) 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, f a ≠ g t) ∧ (∀ t ∈ Icc (0 : ℝ) 1, f b ≠ g t) ∧
      turn (fun s t => f s - g t) a b 0 1 = -1 := by
  have h00 : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
  obtain ⟨u, huc, hui, hu⟩ := exists_param hf hfi (φ := fun s => ψ (s, 0)) (r := r)
    (hψ.comp (by fun_prop) fun s hs => ⟨hs, h00⟩)
    (fun s hs t ht hst => congrArg Prod.fst (hi (x₁ := (s, 0)) ⟨hs, h00⟩ (x₂ := (t, 0)) ⟨ht, h00⟩ hst)) hψf
  obtain ⟨v, hvc, hvi, hv⟩ := exists_param hg hgi (φ := fun s => ψ (0, s)) (r := r)
    (hψ.comp (by fun_prop) fun s hs => ⟨h00, hs⟩)
    (fun s hs t ht hst => congrArg Prod.snd (hi (x₁ := (0, s)) ⟨h00, hs⟩ (x₂ := (0, t)) ⟨h00, ht⟩ hst)) hψg
  have hu0 : u 0 = s₀ := hfi (Ioo_subset_Icc_self (hu 0 h00).1) hs₀ (by rw [(hu 0 h00).2, h0])
  obtain ⟨σ, hσ, hum⟩ := exists_sign hr huc hui
  obtain ⟨τ, hτ, hvm⟩ := exists_sign hr hvc hvi
  -- a smaller square
  obtain ⟨δ, hδ, hδu⟩ := Metric.continuousOn_iff.mp huc 0 h00 ε hε
  set r' := min r (δ / 2) with hr'
  have hr0 : 0 < r' := lt_min hr (by linarith)
  have hr1 : r' ≤ r := min_le_left _ _
  have hr2 : r' < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hsub : Icc (-r') r' ⊆ Icc (-r) r := Icc_subset_Icc (by linarith) hr1
  have hsign : ∀ κ : ℝ, κ = 1 ∨ κ = -1 → ∀ x ∈ Icc (-r') r', κ * x ∈ Icc (-r) r := by
    rintro κ (rfl | rfl) x hx
    · rw [one_mul]; exact hsub hx
    · exact hsub ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hinj : ∀ κ : ℝ, κ = 1 ∨ κ = -1 → ∀ x y : ℝ, κ * x = κ * y → x = y := by
    rintro κ (rfl | rfl) x y h <;> linarith
  have hl' : -r' ∈ Icc (-r') r' := ⟨le_rfl, by linarith⟩
  have hrr' : r' ∈ Icc (-r') r' := ⟨by linarith, le_rfl⟩
  have h00' : (0 : ℝ) ∈ Icc (-r') r' := ⟨by linarith, hr0.le⟩
  have hum' := hum.mono hsub
  have hvm' := hvm.mono hsub
  have hu1 : ∀ s ∈ Icc (-r') r', u (σ * s) ∈ Ioo (0 : ℝ) 1 ∧ f (u (σ * s)) = ψ (σ * s, 0) :=
    fun s hs => hu _ (hsign σ hσ s hs)
  have hdist : ∀ s ∈ Icc (-r') r', |u (σ * s) - s₀| < ε := by
    intro s hs
    have h1 := hδu (σ * s) (hsign σ hσ s hs) (by
      rw [Real.dist_eq, sub_zero]
      have : |σ * s| = |s| := by rcases hσ with rfl | rfl <;> simp
      rw [this]
      exact lt_of_le_of_lt (abs_le.mpr hs) hr2)
    rwa [Real.dist_eq, hu0] at h1
  have key := turn_strip_mono hf hg hgi hr0 (ψ := fun x => ψ (σ * x.1, τ * x.2)) (u := fun s => u (σ * s))
    (v := fun s => v (τ * s)) (hψ.comp (by fun_prop) fun x hx => ⟨hsign σ hσ _ hx.1, hsign τ hτ _ hx.2⟩)
    (by
      intro x hx y hy hxy
      have h1 := hi ⟨hsign σ hσ _ hx.1, hsign τ hτ _ hx.2⟩ ⟨hsign σ hσ _ hy.1, hsign τ hτ _ hy.2⟩ hxy
      exact Prod.ext (hinj σ hσ _ _ (congrArg Prod.fst h1)) (hinj τ hτ _ _ (congrArg Prod.snd h1)))
    (huc.comp (by fun_prop) (hsign σ hσ)) (hvc.comp (by fun_prop) (hsign τ hτ)) hum' hvm'
    (fun s hs => by simpa using hu1 s hs) (fun s hs => by simpa using hv _ (hsign τ hτ s hs))
    (fun s hs h1 => by
      have h2 := hsep _ (hsign σ hσ s hs) (by simpa using h1)
      exact hinj σ hσ _ _ (by rw [h2, mul_zero]))
  have hu0' : u (σ * 0) = s₀ := by rw [mul_zero, hu0]
  have hend : ∀ s ∈ Icc (-r') r', s ≠ 0 → ∀ t ∈ Icc (0 : ℝ) 1, f (u (σ * s)) ≠ g t := by
    intro s hs hs0 t ht h1
    rw [(hu1 s hs).2] at h1
    have h2 := hsep _ (hsign σ hσ s hs) ⟨t, ht, h1.symm⟩
    exact hs0 (hinj σ hσ _ _ (by rw [h2, mul_zero]))
  refine ⟨u (σ * -r'), u (σ * r'), ⟨?_, ?_⟩, ⟨?_, ?_⟩, Ioo_subset_Icc_self (hu1 _ hl').1,
    Ioo_subset_Icc_self (hu1 _ hrr').1, hend _ hl' (neg_ne_zero.mpr hr0.ne'), hend _ hrr' hr0.ne', key⟩
  · have := (abs_lt.mp (hdist _ hl')).1; linarith
  · rw [← hu0']; exact hum' hl' h00' (by linarith)
  · rw [← hu0']; exact hum' h00' hrr' hr0
  · have := (abs_lt.mp (hdist _ hrr')).2; linarith

end OddCrossing
