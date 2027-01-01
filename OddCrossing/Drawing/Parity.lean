module

public import OddCrossing.Drawing.Arcs
public import Mathlib.Tactic.LinearCombination

/-! Every drawing of a graph gives a matrix over the field with two elements that tells the parity of the crossings of
independent edges. It is a sum of terms that depend only on one endpoint of one of the two edges. -/

@[expose] public section

noncomputable section
open Set OAI.Paper170
open scoped Classical

namespace OddCrossing

/-- The sign that belongs to an element of the field with two elements. -/
def sg (x : ZMod 2) : ℂ := if x = 0 then 1 else -1

theorem sg_add (x y : ZMod 2) : sg (x + y) = sg x * sg y := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  rcases h x with rfl | rfl <;> rcases h y with rfl | rfl <;> simp [sg]
  exact fun h => absurd h (by decide)

theorem sg_injective : Function.Injective sg := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h1 : (1 : ℂ) ≠ -1 := by norm_num
  intro x y hxy
  rcases h x with rfl | rfl <;> rcases h y with rfl | rfl <;> simp_all [sg]

theorem sg_ne_zero (x : ZMod 2) : sg x ≠ 0 := by unfold sg; split_ifs <;> norm_num

theorem sg_inv (x : ZMod 2) : (sg x)⁻¹ = sg x := by unfold sg; split_ifs <;> norm_num

theorem sg_one : sg 1 = -1 := by simp [sg]

/-- Two numbers with the same square differ by a sign. -/
theorem exists_sg {a b : ℂ} (h : a ^ 2 = b ^ 2) : ∃ x : ZMod 2, a = sg x * b := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
  · exact ⟨0, by simp [sg, h]⟩
  · exact ⟨1, by simp [sg, h]⟩

theorem sg_eq_iff (x : ZMod 2) (n : ℕ) : (-1 : ℂ) ^ n = sg x ↔ (x = 1 ↔ Odd n) := by
  have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h1 : (1 : ℂ) ≠ -1 := by norm_num
  rcases Nat.even_or_odd n with hn | hn
  · rw [hn.neg_one_pow]
    have h2 : ¬Odd n := Nat.not_odd_iff_even.mpr hn
    rcases h x with rfl | rfl <;> simp [sg, h2, h1]
  · rw [hn.neg_one_pow]
    rcases h x with rfl | rfl <;> simp [sg, hn, h1.symm]

variable {V E : Type}

/-- The matrix that belongs to values `ρ` for pairs of a vertex and an edge, and `ε` for pairs of vertices. -/
def parityForm (G : Graph V E) (ρ : V → E → ZMod 2) (ε : V → V → ZMod 2) (e f : E) : ZMod 2 :=
  ρ (G.src f) e + ρ (G.dst f) e + ρ (G.src e) f + ρ (G.dst e) f +
    (ε (G.src f) (G.src e) + ε (G.src f) (G.dst e) + ε (G.dst f) (G.src e) + ε (G.dst f) (G.dst e))

variable {G : Graph V E}

/-- The parities of the crossings in a drawing have this form. -/
theorem exists_parityForm (D : AdmissibleDrawing G) : ∃ (ρ : V → E → ZMod 2) (ε : V → V → ZMod 2),
    (∀ x y, x ≠ y → ε x y + ε y x = 1) ∧
      ∀ e f, Independent G e f → (parityForm G ρ ε e f = 1 ↔ Odd (crossings D e f)) := by
  let P : V → ℂ := fun v => toC (D.vertex v)
  have hP : ∀ x y, x ≠ y → P y - P x ≠ 0 := fun x y h h0 =>
    h (D.vertex_injective (toC_injective (sub_eq_zero.mp h0))).symm
  -- square roots of the differences
  have hr : ∀ x y, ∃ r : ℂ, r ^ 2 = P y - P x := fun x y => ⟨_, Complex.cpow_nat_inv_pow _ two_ne_zero⟩
  choose r hr using hr
  have hr0 : ∀ x y, x ≠ y → r x y ≠ 0 := by
    intro x y h h0
    apply hP x y h
    rw [← hr, h0]; simp
  -- the sign for two vertices
  have hε : ∀ x y, ∃ ε : ZMod 2, x ≠ y → r x y = sg ε * Complex.I * r y x := by
    intro x y
    by_cases h : x = y
    · exact ⟨0, fun h' => absurd h h'⟩
    · obtain ⟨ε, h1⟩ := exists_sg (a := r x y) (b := Complex.I * r y x) (by
        rw [mul_pow, hr, hr, Complex.I_sq]; ring)
      exact ⟨ε, fun _ => by rw [h1, mul_assoc]⟩
  choose ε hε using hε
  -- the sign for a vertex and an edge
  let α : V → E → ℂ := fun v e => ratio (fun s => arc D.toContinuousDrawing e s - P v) 0 1
  have hgood : ∀ v e, G.src e ≠ v → G.dst e ≠ v → Good (fun s => arc D.toContinuousDrawing e s - P v) 0 1 := by
    intro v e h1 h2
    refine ⟨(continuous_arc _ e).continuousOn.sub continuousOn_const, fun s hs => ?_⟩
    rw [uIcc_of_le zero_le_one] at hs
    exact sub_ne_zero.mpr (arc_ne_of_ne _ e h1 h2 hs)
  have hρ : ∀ v e, ∃ ρ : ZMod 2, G.src e ≠ v → G.dst e ≠ v → α v e = sg ρ * (r v (G.dst e) / r v (G.src e)) := by
    intro v e
    by_cases h : G.src e ≠ v ∧ G.dst e ≠ v
    · obtain ⟨ρ, h1⟩ := exists_sg (a := α v e) (b := r v (G.dst e) / r v (G.src e)) (by
        rw [ratio_sq (hgood v e h.1 h.2), arc_one, arc_zero, div_pow, hr, hr])
      exact ⟨ρ, fun _ _ => h1⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose ρ hρ using hρ
  have hsymm : ∀ x y, x ≠ y → ε x y + ε y x = 1 := by
    intro x y h
    apply sg_injective
    rw [sg_add, sg_one]
    have h1 := hε x y h
    rw [hε y x h.symm] at h1
    have h2 := hr0 x y h
    have h3 : (sg (ε x y) * sg (ε y x) + 1) * r x y = 0 := by
      linear_combination h1 + sg (ε x y) * sg (ε y x) * r x y * Complex.I_sq
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h3).resolve_right h2)
  refine ⟨ρ, ε, hsymm, fun e f h => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [← sg_eq_iff, ← turn_crossings D ⟨h1, h2, h3, h4⟩]
  -- the four sides
  have hneg : ∀ v, G.src f ≠ v → G.dst f ≠ v →
      ratio (fun t => P v - arc D.toContinuousDrawing f t) 0 1 = α v f := by
    intro v h5 h6
    have h7 : (fun t => P v - arc D.toContinuousDrawing f t) = fun t => -(arc D.toContinuousDrawing f t - P v) := by
      funext t; ring
    rw [h7]; exact ratio_neg (hgood v f h5 h6)
  change ratio (fun s => arc D.toContinuousDrawing e s - arc D.toContinuousDrawing f 0) 0 1 *
    ratio (fun t => arc D.toContinuousDrawing e 1 - arc D.toContinuousDrawing f t) 0 1 *
    (ratio (fun s => arc D.toContinuousDrawing e s - arc D.toContinuousDrawing f 1) 0 1)⁻¹ *
    (ratio (fun t => arc D.toContinuousDrawing e 0 - arc D.toContinuousDrawing f t) 0 1)⁻¹ = _
  have e1 : ratio (fun t => arc D.toContinuousDrawing e 1 - arc D.toContinuousDrawing f t) 0 1 = α (G.dst e) f := by
    rw [arc_one]; exact hneg _ h3.symm h4.symm
  have e2 : ratio (fun t => arc D.toContinuousDrawing e 0 - arc D.toContinuousDrawing f t) 0 1 = α (G.src e) f := by
    rw [arc_zero]; exact hneg _ h1.symm h2.symm
  rw [e1, e2, arc_zero, arc_one]
  change α (G.src f) e * α (G.dst e) f * (α (G.dst f) e)⁻¹ * (α (G.src e) f)⁻¹ = _
  rw [hρ _ _ h1 h3, hρ _ _ h3.symm h4.symm, hρ _ _ h2 h4, hρ _ _ h1.symm h2.symm]
  -- the signs of the four pairs of vertices
  have f1 := hε (G.src f) (G.dst e) h3.symm
  have f2 := hε (G.dst f) (G.dst e) h4.symm
  have f3 := hε (G.dst f) (G.src e) h2.symm
  have f4 := hε (G.src f) (G.src e) h1.symm
  rw [f1, f2, f3, f4]
  have n1 := hr0 _ _ h1
  have n2 := hr0 _ _ h2
  have n3 := hr0 _ _ h3
  have n4 := hr0 _ _ h4
  have m1 := sg_ne_zero (ε (G.src f) (G.dst e))
  have m2 := sg_ne_zero (ε (G.dst f) (G.dst e))
  have m3 := sg_ne_zero (ε (G.dst f) (G.src e))
  have m4 := sg_ne_zero (ε (G.src f) (G.src e))
  have m5 := sg_ne_zero (ρ (G.src f) e)
  have m6 := sg_ne_zero (ρ (G.dst f) e)
  have m7 := sg_ne_zero (ρ (G.src e) f)
  have m8 := sg_ne_zero (ρ (G.dst e) f)
  have hI := Complex.I_ne_zero
  unfold parityForm
  simp only [sg_add]
  have s1 := sg_inv (ε (G.dst f) (G.dst e))
  have s2 := sg_inv (ε (G.src f) (G.src e))
  have s3 := sg_inv (ρ (G.dst f) e)
  have s4 := sg_inv (ρ (G.src e) f)
  calc _ = sg (ρ (G.src f) e) * sg (ρ (G.dst e) f) * (sg (ρ (G.dst f) e))⁻¹ * (sg (ρ (G.src e) f))⁻¹ *
        (sg (ε (G.src f) (G.dst e)) * (sg (ε (G.dst f) (G.dst e)))⁻¹ * sg (ε (G.dst f) (G.src e)) *
          (sg (ε (G.src f) (G.src e)))⁻¹) := by field_simp
    _ = _ := by rw [s1, s2, s3, s4]; ring

/-- For two different edges with a common endpoint exactly one of the two entries is one. -/
theorem parityForm_adjacent {ρ : V → E → ZMod 2} {ε : V → V → ZMod 2} (hε : ∀ x y, x ≠ y → ε x y + ε y x = 1)
    {e f : E} (hef : e ≠ f) (h : ¬Independent G e f) : parityForm G ρ ε e f + parityForm G ρ ε f e = 1 := by
  have h1 := G.loopless e
  have h2 := G.loopless f
  have h3 := G.simple e f
  -- the pairs of different vertices contribute one, a common vertex contributes zero
  have hδ : ∀ x y, ε x y + ε y x = if x = y then 0 else 1 := by
    intro x y
    split_ifs with h4
    · rw [h4]; exact zmod2_add_self _
    · exact hε x y h4
  have key : ∀ a b c d a' b' c' d' x y z w : ZMod 2,
      x + y + z + w + (a + b + c + d) + (z + w + x + y + (a' + c' + b' + d')) =
        (a + a') + (b + b') + (c + c') + (d + d') := by
    intro a b c d a' b' c' d' x y z w
    linear_combination zmod2_add_self x + zmod2_add_self y + zmod2_add_self z + zmod2_add_self w
  unfold parityForm
  rw [key, hδ, hδ, hδ, hδ]
  unfold Independent at h
  by_cases c1 : G.src f = G.src e
  · have c2 : G.src f ≠ G.dst e := fun h' => h1 (c1.symm.trans h')
    have c3 : G.dst f ≠ G.src e := fun h' => h2 (c1.trans h'.symm)
    have c4 : G.dst f ≠ G.dst e := fun h' => hef (h3 (Or.inl ⟨c1.symm, h'.symm⟩))
    rw [ite_eq_left c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4]; decide
  by_cases c2 : G.src f = G.dst e
  · have c3 : G.dst f ≠ G.src e := fun h' => hef (h3 (Or.inr ⟨h'.symm, c2.symm⟩))
    have c4 : G.dst f ≠ G.dst e := fun h' => h2 (c2.trans h'.symm)
    rw [ite_eq_right c1, ite_eq_left c2, ite_eq_right c3, ite_eq_right c4]; decide
  by_cases c3 : G.dst f = G.src e
  · have c4 : G.dst f ≠ G.dst e := fun h' => h1 (c3.symm.trans h')
    rw [ite_eq_right c1, ite_eq_right c2, ite_eq_left c3, ite_eq_right c4]; decide
  by_cases c4 : G.dst f = G.dst e
  · rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_left c4]; decide
  exact absurd ⟨fun h' => c1 h'.symm, fun h' => c3 h'.symm, fun h' => c2 h'.symm, fun h' => c4 h'.symm⟩ h

end OddCrossing
