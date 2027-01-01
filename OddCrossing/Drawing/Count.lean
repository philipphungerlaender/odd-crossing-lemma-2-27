module

public import OddCrossing.Drawing.Strip

/-! The turn around the rectangle `[m, 1] × [0, 1]` of the parameters is `(-1) ^ n`, where `n` is the number of crossings. -/

@[expose] public section

noncomputable section
open Set
open scoped Classical

namespace OddCrossing

variable {f g : ℝ → ℂ}

/-- The number of crossings of two arcs determines the turn. The first arc may start at a parameter `m` that is not zero. -/
theorem turn_count {m : ℝ} (hm : m ∈ Icc (0 : ℝ) 1) (hf : ContinuousOn f (Icc 0 1)) (hg : ContinuousOn g (Icc 0 1)) (T : Finset ℝ)
    (hT : ∀ s ∈ Icc m 1, ∀ t ∈ Icc (0 : ℝ) 1, f s = g t → s ∈ T) (hT1 : ∀ s ∈ T, s ∈ Ioo m 1)
    (h0 : ∀ s ∈ Icc m 1, f s ≠ g 0) (h1 : ∀ s ∈ Icc m 1, f s ≠ g 1)
    (hX : ∀ s₀ ∈ T, ∀ ε > 0, ∃ a b, a ∈ Ioo (s₀ - ε) s₀ ∧ b ∈ Ioo s₀ (s₀ + ε) ∧ a ∈ Icc (0 : ℝ) 1 ∧
      b ∈ Icc (0 : ℝ) 1 ∧ (∀ t ∈ Icc (0 : ℝ) 1, f a ≠ g t) ∧ (∀ t ∈ Icc (0 : ℝ) 1, f b ≠ g t) ∧
      turn (fun s t => f s - g t) a b 0 1 = -1) :
    turn (fun s t => f s - g t) m 1 0 1 = (-1) ^ T.card := by
  have z01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have o01 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have mm : m ∈ Icc m 1 := ⟨le_rfl, hm.2⟩
  have om : (1 : ℝ) ∈ Icc m 1 := ⟨hm.2, le_rfl⟩
  have hu1 : uIcc (0 : ℝ) 1 = Icc 0 1 := uIcc_of_le zero_le_one
  have h01 : ∀ {a : ℝ}, a ∈ Icc m 1 → a ∈ Icc (0 : ℝ) 1 := fun ha => ⟨hm.1.trans ha.1, ha.2⟩
  have hsub : ∀ {a b : ℝ}, a ∈ Icc m 1 → b ∈ Icc m 1 → uIcc a b ⊆ Icc m 1 := by
    intro a b ha hb
    rw [← uIcc_of_le hm.2] at *; exact uIcc_subset_uIcc ha hb
  -- strips without crossings
  have hnone : ∀ {a b : ℝ}, a ∈ Icc m 1 → b ∈ Icc m 1 → (∀ s ∈ uIcc a b, s ∉ T) → turn (fun s t => f s - g t) a b 0 1 = 1 := by
    intro a b ha hb h
    apply turn_good
    apply good_rect hf hg (h01 ha) (h01 hb) z01 o01
    intro s hs t ht hst
    rw [hu1] at ht
    exact h s hs (hT s (hsub ha hb hs) t ht hst)
  have hrow0 : ∀ {a b : ℝ}, a ∈ Icc m 1 → b ∈ Icc m 1 → Good (fun s => f s - g 0) a b :=
    fun ha hb => good_row hf (h01 ha) (h01 hb) fun s hs => h0 s (hsub ha hb hs)
  have hrow1 : ∀ {a b : ℝ}, a ∈ Icc m 1 → b ∈ Icc m 1 → Good (fun s => f s - g 1) a b :=
    fun ha hb => good_row hf (h01 ha) (h01 hb) fun s hs => h1 s (hsub ha hb hs)
  have hcol : ∀ {a : ℝ}, (∀ t ∈ Icc (0 : ℝ) 1, f a ≠ g t) → Good (fun t => f a - g t) 0 1 :=
    fun h => good_col hg z01 o01 fun t ht => h t (hu1 ▸ ht)
  have key : ∀ n : ℕ, ∀ b ∈ Icc m 1, b ∉ T → (T.filter fun x => x < b).card = n → turn (fun s t => f s - g t) m b 0 1 = (-1) ^ n := by
    intro n
    induction n with
    | zero =>
      intro b hb hbT hn
      rw [pow_zero]
      apply hnone mm hb
      intro s hs hsT
      rw [uIcc_of_le hb.1] at hs
      have h2 : s < b := lt_of_le_of_ne hs.2 fun h => hbT (h ▸ hsT)
      have h3 : s ∈ T.filter fun x => x < b := Finset.mem_filter.mpr ⟨hsT, h2⟩
      rw [Finset.card_eq_zero.mp hn] at h3
      exact Finset.notMem_empty _ h3
    | succ n ih =>
      intro b hb hbT hn
      have hne : (T.filter fun x => x < b).Nonempty := Finset.card_pos.mp (by omega)
      set l := (T.filter fun x => x < b).max' hne with hl
      have hmem := Finset.mem_filter.mp ((T.filter fun x => x < b).max'_mem hne)
      rw [← hl] at hmem
      have hmax : ∀ x ∈ T, x < b → x ≤ l := fun x hx hxb => Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hx, hxb⟩)
      have hopen : IsOpen (Ioo m b ∩ ((T.erase l : Finset ℝ) : Set ℝ)ᶜ) :=
        isOpen_Ioo.inter (Finset.finite_toSet _).isClosed.isOpen_compl
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen l ⟨⟨(hT1 l hmem.1).1, hmem.2⟩, by simp⟩
      rw [Real.ball_eq_Ioo] at hball
      obtain ⟨a, b', ha, hb', -, -, ha2, hb2, h3⟩ := hX l hmem.1 ε hε
      have ha3 := hball (show a ∈ Ioo (l - ε) (l + ε) from ⟨ha.1, ha.2.trans (by linarith)⟩)
      have hb3 := hball (show b' ∈ Ioo (l - ε) (l + ε) from ⟨(by linarith : l - ε < l).trans hb'.1, hb'.2⟩)
      have ha1 : a ∈ Icc m 1 := ⟨ha3.1.1.le, ha3.1.2.le.trans hb.2⟩
      have hb1 : b' ∈ Icc m 1 := ⟨hb3.1.1.le, hb3.1.2.le.trans hb.2⟩
      have haT : a ∉ T := fun h => ha3.2 (by rw [Finset.mem_coe, Finset.mem_erase]; exact ⟨ha.2.ne, h⟩)
      have hcard : (T.filter fun x => x < a).card = n := by
        have h4 : (T.filter fun x => x < a) = (T.filter fun x => x < b).erase l := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_erase]
          constructor
          · rintro ⟨h5, h6⟩
            exact ⟨(h6.trans ha.2).ne, h5, h6.trans ha3.1.2⟩
          · rintro ⟨h5, h6, h7⟩
            refine ⟨h6, ?_⟩
            have h8 := lt_of_le_of_ne (hmax x h6 h7) h5
            by_contra h9
            rw [not_lt] at h9
            have h10 := hball (show x ∈ Ioo (l - ε) (l + ε) from ⟨lt_of_lt_of_le ha.1 h9, h8.trans (by linarith)⟩)
            exact h10.2 (by rw [Finset.mem_coe, Finset.mem_erase]; exact ⟨h5, h6⟩)
        rw [h4, Finset.card_erase_of_mem (Finset.mem_filter.mpr hmem), hn, Nat.add_sub_cancel]
      have h5 : turn (fun s t => f s - g t) b' b 0 1 = 1 := by
        apply hnone hb1 hb
        intro s hs hsT
        rw [uIcc_of_le hb3.1.2.le] at hs
        have h6 : s < b := lt_of_le_of_ne hs.2 fun h => hbT (h ▸ hsT)
        linarith [hmax s hsT h6, hs.1, hb'.1]
      have h6 := turn_mul (F := fun s t => f s - g t) (a := m) (b := a) (e := b') (hrow0 mm hb1) (hrow1 mm hb1)
        (by rw [uIcc_of_le hb1.1]; exact ⟨ha1.1, (ha.2.trans hb'.1).le⟩) (hcol ha2)
      have h7 := turn_mul (F := fun s t => f s - g t) (a := m) (b := b') (e := b) (hrow0 mm hb) (hrow1 mm hb)
        (by rw [uIcc_of_le hb.1]; exact ⟨hb1.1, hb3.1.2.le⟩) (hcol hb2)
      rw [← h7, ← h6, h3, h5, ih a ha1 haT hcard, pow_succ, mul_one]
  have h2 := key _ 1 om (fun h => (hT1 1 h).2.ne rfl) rfl
  rw [h2]
  congr 2
  exact Finset.filter_true_of_mem fun x hx => (hT1 x hx).2

end OddCrossing
