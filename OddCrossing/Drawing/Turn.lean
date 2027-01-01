module

public import OddCrossing.Drawing.SquareRoot

/-! The change of sign of a square root around a rectangle, and the change of sign around a crossing. -/

@[expose] public section

noncomputable section
open Set
open scoped Classical

namespace OddCrossing

/-- The change of a continuous square root of `F` around the rectangle with the corners `(a, c)` and `(b, d)`. -/
def turn (F : ℝ → ℝ → ℂ) (a b c d : ℝ) : ℂ :=
  ratio (fun s => F s c) a b * ratio (F b) c d * (ratio (fun s => F s d) a b)⁻¹ * (ratio (F a) c d)⁻¹

theorem turn_good {F : ℝ → ℝ → ℂ} {a b c d : ℝ} (h : GoodRect F a b c d) : turn F a b c d = 1 := by
  unfold turn
  rw [ratio_rect h]
  have := ratio_ne_zero (h.col (left_mem_uIcc (a := a) (b := b)))
  have := ratio_ne_zero (h.row (right_mem_uIcc (a := c) (b := d)))
  field_simp

theorem turn_mul {F : ℝ → ℝ → ℂ} {a b e c d : ℝ} (hc : Good (fun s => F s c) a e) (hd : Good (fun s => F s d) a e)
    (hb : b ∈ uIcc a e) (h : Good (F b) c d) : turn F a b c d * turn F b e c d = turn F a e c d := by
  unfold turn
  rw [← ratio_mul hc left_mem_uIcc hb right_mem_uIcc, ← ratio_mul hd left_mem_uIcc hb right_mem_uIcc, mul_inv]
  have := ratio_ne_zero h
  field_simp

theorem turn_mul' {F : ℝ → ℝ → ℂ} {a b c d e : ℝ} (ha : Good (F a) c e) (hb : Good (F b) c e)
    (hd : d ∈ uIcc c e) (h : Good (fun s => F s d) a b) : turn F a b c d * turn F a b d e = turn F a b c e := by
  unfold turn
  rw [← ratio_mul ha left_mem_uIcc hd right_mem_uIcc, ← ratio_mul hb left_mem_uIcc hd right_mem_uIcc, mul_inv]
  have := ratio_ne_zero h
  field_simp

/-- Around a square an odd function without zeros on the boundary changes the sign of its square root. -/
theorem turn_odd {G : ℝ → ℝ → ℂ} {r : ℝ} (h1 : ∀ t, t = r ∨ t = -r → Good (fun s => G s t) (-r) r)
    (h2 : ∀ s, s = r ∨ s = -r → Good (G s) (-r) r) (h : ∀ s t, G (-s) (-t) = -G s t) :
    turn G (-r) r (-r) r = -1 := by
  have e1 : ratio (fun s => G s r) (-r) r = (ratio (fun s => G s (-r)) (-r) r)⁻¹ := by
    have h3 := ratio_comp (φ := fun s => G s (-r)) (u := fun s => -s) (a := -r) (b := r) (h1 _ (Or.inr rfl))
      (by fun_prop) (by intro t ht; rw [mem_uIcc] at ht ⊢; rcases ht with ht | ht <;> [left; right] <;> constructor <;> linarith [ht.1, ht.2])
    simp only [neg_neg] at h3
    rw [← ratio_symm (h1 _ (Or.inr rfl)), ← h3, ← ratio_neg (h1 r (Or.inl rfl))]
    congr 1; funext s; rw [h]
  have e2 : ratio (G (-r)) (-r) r = (ratio (G r) (-r) r)⁻¹ := by
    have h3 := ratio_comp (φ := G r) (u := fun s => -s) (a := -r) (b := r) (h2 _ (Or.inl rfl))
      (by fun_prop) (by intro t ht; rw [mem_uIcc] at ht ⊢; rcases ht with ht | ht <;> [left; right] <;> constructor <;> linarith [ht.1, ht.2])
    simp only [neg_neg] at h3
    rw [← ratio_symm (h2 _ (Or.inl rfl)), ← h3, ← ratio_neg (h2 (-r) (Or.inr rfl))]
    congr 1; funext s
    rw [← h, neg_neg]
  have h3 := ratio_sq (h1 (-r) (Or.inr rfl))
  have h4 := ratio_sq (h2 r (Or.inl rfl))
  unfold turn
  rw [e1, e2, inv_inv, inv_inv]
  have h5 : G r (-r) ≠ 0 := (h2 r (Or.inl rfl)).ne _ left_mem_uIcc
  have h6 : G (-r) (-r) ≠ 0 := (h2 (-r) (Or.inr rfl)).ne _ left_mem_uIcc
  have h7 : G r r = -G (-r) (-r) := by rw [h, neg_neg]
  calc _ = ratio (fun s => G s (-r)) (-r) r ^ 2 * ratio (G r) (-r) r ^ 2 := by ring
    _ = -1 := by rw [h3, h4, h7]; field_simp

/-- A homotopy without zeros on the boundary of the rectangle does not change the turn. -/
theorem turn_homotopy {H : ℝ → ℝ → ℝ → ℂ} {a b c d : ℝ}
    (hc : GoodRect (fun l s => H l s c) 0 1 a b) (hd : GoodRect (fun l s => H l s d) 0 1 a b)
    (ha : GoodRect (fun l t => H l a t) 0 1 c d) (hb : GoodRect (fun l t => H l b t) 0 1 c d) :
    turn (H 0) a b c d = turn (H 1) a b c d := by
  have e1 := ratio_rect hc
  have e2 := ratio_rect hd
  have e3 := ratio_rect ha
  have e4 := ratio_rect hb
  have n1 := ratio_ne_zero (hc.col (left_mem_uIcc (a := (0 : ℝ)) (b := 1)))
  have n2 := ratio_ne_zero (hc.col (right_mem_uIcc (a := (0 : ℝ)) (b := 1)))
  have n3 := ratio_ne_zero (hd.col (left_mem_uIcc (a := (0 : ℝ)) (b := 1)))
  have n4 := ratio_ne_zero (hd.col (right_mem_uIcc (a := (0 : ℝ)) (b := 1)))
  have n5 := ratio_ne_zero (ha.col (left_mem_uIcc (a := (0 : ℝ)) (b := 1)))
  have n6 := ratio_ne_zero (ha.col (right_mem_uIcc (a := (0 : ℝ)) (b := 1)))
  have n7 := ratio_ne_zero (hb.col (left_mem_uIcc (a := (0 : ℝ)) (b := 1)))
  have n8 := ratio_ne_zero (hb.col (right_mem_uIcc (a := (0 : ℝ)) (b := 1)))
  have m1 := ratio_ne_zero (hc.row (left_mem_uIcc (a := a) (b := b)))
  have m2 := ratio_ne_zero (hc.row (right_mem_uIcc (a := a) (b := b)))
  have m3 := ratio_ne_zero (hd.row (left_mem_uIcc (a := a) (b := b)))
  have m4 := ratio_ne_zero (hd.row (right_mem_uIcc (a := a) (b := b)))
  unfold turn
  have f1 : ratio (fun s => H 0 s c) a b = ratio (fun l => H l a c) 0 1 * ratio (fun s => H 1 s c) a b *
      (ratio (fun l => H l b c) 0 1)⁻¹ := by rw [e1]; field_simp
  have f2 : ratio (fun s => H 0 s d) a b = ratio (fun l => H l a d) 0 1 * ratio (fun s => H 1 s d) a b *
      (ratio (fun l => H l b d) 0 1)⁻¹ := by rw [e2]; field_simp
  have f3 : ratio (H 0 a) c d = ratio (fun l => H l a c) 0 1 * ratio (H 1 a) c d *
      (ratio (fun l => H l a d) 0 1)⁻¹ := by
    have : ratio (fun l => H l a c) 0 1 * ratio (H 1 a) c d = ratio (H 0 a) c d * ratio (fun l => H l a d) 0 1 := e3
    rw [this]; field_simp
  have f4 : ratio (H 0 b) c d = ratio (fun l => H l b c) 0 1 * ratio (H 1 b) c d *
      (ratio (fun l => H l b d) 0 1)⁻¹ := by
    have : ratio (fun l => H l b c) 0 1 * ratio (H 1 b) c d = ratio (H 0 b) c d * ratio (fun l => H l b d) 0 1 := e4
    rw [this]; field_simp
  rw [f1, f2, f3, f4]
  field_simp

/-- The homotopy for `turn_embedded`. The two arguments of `ψ` always have the difference `(s, -t)`. -/
def pull (ψ : ℝ × ℝ → ℂ) (l s t : ℝ) : ℂ :=
  ψ ((1 - l / 2) * s, -(l / 2) * t) - ψ (-(l / 2) * s, (1 - l / 2) * t)

theorem pull_mem {r l s t : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (-r) r) (ht : t ∈ Icc (-r) r) :
    ((1 - l / 2) * s, -(l / 2) * t) ∈ Icc (-r) r ×ˢ Icc (-r) r ∧
      (-(l / 2) * s, (1 - l / 2) * t) ∈ Icc (-r) r ×ˢ Icc (-r) r := by
  have h1 : ∀ c x : ℝ, |c| ≤ 1 → x ∈ Icc (-r) r → c * x ∈ Icc (-r) r := by
    intro c x hc hx
    rw [mem_Icc, ← abs_le, abs_mul]
    have hx' : |x| ≤ r := abs_le.mpr hx
    calc |c| * |x| ≤ 1 * |x| := mul_le_mul_of_nonneg_right hc (abs_nonneg x)
      _ ≤ r := by rw [one_mul]; exact hx'
  have h2 : |1 - l / 2| ≤ 1 := abs_le.mpr ⟨by linarith [hl.2], by linarith [hl.1]⟩
  have h3 : |-(l / 2)| ≤ 1 := abs_le.mpr ⟨by linarith [hl.2], by linarith [hl.1]⟩
  exact ⟨⟨h1 _ _ h2 hs, h1 _ _ h3 ht⟩, ⟨h1 _ _ h3 hs, h1 _ _ h2 ht⟩⟩

/-- The images of the two axes under an embedding of a square: the turn around the square is `-1`. -/
theorem turn_embedded {ψ : ℝ × ℝ → ℂ} {r : ℝ} (hr : 0 < r) (hψ : ContinuousOn ψ (Icc (-r) r ×ˢ Icc (-r) r))
    (hi : InjOn ψ (Icc (-r) r ×ˢ Icc (-r) r)) :
    turn (fun s t => ψ (s, 0) - ψ (0, t)) (-r) r (-r) r = -1 := by
  have hu : uIcc (-r) r = Icc (-r) r := uIcc_of_le (by linarith)
  have hu1 : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have hr1 : ∀ c, c = r ∨ c = -r → c ∈ Icc (-r) r ∧ c ≠ 0 := by
    rintro c (rfl | rfl)
    · exact ⟨⟨by linarith, le_rfl⟩, hr.ne'⟩
    · exact ⟨⟨le_rfl, by linarith⟩, neg_ne_zero.mpr hr.ne'⟩
  have hne : ∀ l ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-r) r, ∀ t ∈ Icc (-r) r, s ≠ 0 ∨ t ≠ 0 → pull ψ l s t ≠ 0 := by
    intro l hl s hs t ht h h0
    obtain ⟨h1, h2⟩ := pull_mem hl hs ht
    have h3 := hi h1 h2 (sub_eq_zero.mp h0)
    have h4 : (1 - l / 2) * s = -(l / 2) * s := congrArg Prod.fst h3
    have h5 : -(l / 2) * t = (1 - l / 2) * t := congrArg Prod.snd h3
    rcases h with h | h
    · exact h (by linarith)
    · exact h (by linarith)
  have hrow : ∀ c, c = r ∨ c = -r → GoodRect (fun l s => pull ψ l s c) 0 1 (-r) r := by
    intro c hc
    obtain ⟨hc1, hc2⟩ := hr1 c hc
    refine ⟨?_, fun l hl s hs => hne l (hu1 ▸ hl) s (hu ▸ hs) c hc1 (Or.inr hc2)⟩
    rw [hu, hu1]
    unfold pull
    refine ContinuousOn.sub (hψ.comp (by fun_prop) ?_) (hψ.comp (by fun_prop) ?_)
    · rintro ⟨l, s⟩ ⟨hl, hs⟩; exact (pull_mem hl hs hc1).1
    · rintro ⟨l, s⟩ ⟨hl, hs⟩; exact (pull_mem hl hs hc1).2
  have hcol : ∀ c, c = r ∨ c = -r → GoodRect (fun l t => pull ψ l c t) 0 1 (-r) r := by
    intro c hc
    obtain ⟨hc1, hc2⟩ := hr1 c hc
    refine ⟨?_, fun l hl t ht => hne l (hu1 ▸ hl) c hc1 t (hu ▸ ht) (Or.inl hc2)⟩
    rw [hu, hu1]
    unfold pull
    refine ContinuousOn.sub (hψ.comp (by fun_prop) ?_) (hψ.comp (by fun_prop) ?_)
    · rintro ⟨l, t⟩ ⟨hl, ht⟩; exact (pull_mem hl hc1 ht).1
    · rintro ⟨l, t⟩ ⟨hl, ht⟩; exact (pull_mem hl hc1 ht).2
  have h0 : pull ψ 0 = fun s t => ψ (s, 0) - ψ (0, t) := by
    funext s t; simp [pull]
  rw [← h0, turn_homotopy (hrow _ (Or.inr rfl)) (hrow _ (Or.inl rfl)) (hcol _ (Or.inr rfl)) (hcol _ (Or.inl rfl))]
  apply turn_odd
  · exact fun t ht => (hrow t ht).col right_mem_uIcc
  · exact fun s hs => (hcol s hs).col right_mem_uIcc
  · intro s t
    simp only [pull, neg_sub]
    congr 2 <;> congr 1 <;> ring

end OddCrossing
