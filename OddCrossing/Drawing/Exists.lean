module

public import OddCrossing.Drawing.Basic
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-! **Every finite graph has a drawing.** We place the vertices on the parabola `y = x ^ 2` and draw the edges as straight segments. If the vertices are in
general position, then no point belongs to the interiors of three edges. -/

@[expose] public section

noncomputable section
open Set OAI OAI.Paper170
open scoped Classical

namespace OddCrossing

/-! ### Points in general position -/

/-- If the three lines through the points of the parabola with the parameters `a, b`, with `c, d` and with `e, f` have a common point, then this number
is `0`. -/
def concurrence {R : Type*} [CommRing R] (a b c d e f : R) : R :=
  (a + b) * (e * f - c * d) - (c + d) * (e * f) + c * d * (e + f) + a * b * (c + d - (e + f))

theorem concurrence_eq_zero {a b c d e f x y : ℝ} (h1 : y = (a + b) * x - a * b) (h2 : y = (c + d) * x - c * d) (h3 : y = (e + f) * x - e * f) :
    concurrence a b c d e f = 0 := by
  unfold concurrence
  linear_combination (c + d - (e + f)) * h1 + (e + f - (a + b)) * h2 + (a + b - (c + d)) * h3

/-- There are different real numbers for all vertices for which no three lines with six different vertices have a common point. -/
theorem exists_generic (V : Type) [Finite V] : ∃ t : V → ℝ, Function.Injective t ∧ ∀ q : Fin 6 → V, Function.Injective q →
    concurrence (t (q 0)) (t (q 1)) (t (q 2)) (t (q 3)) (t (q 4)) (t (q 5)) ≠ 0 := by
  have := Fintype.ofFinite V
  -- we look for a point at which a product of polynomials is not zero
  let A : V × V → MvPolynomial V ℝ := fun p => if p.1 = p.2 then 1 else .X p.1 - .X p.2
  let B : (Fin 6 ↪ V) → MvPolynomial V ℝ := fun q => concurrence (.X (q 0)) (.X (q 1)) (.X (q 2)) (.X (q 3)) (.X (q 4)) (.X (q 5))
  have hA : ∀ p, A p ≠ 0 := by
    intro p
    dsimp only [A]
    split_ifs with h
    · exact one_ne_zero
    · exact sub_ne_zero.mpr ((MvPolynomial.X_injective).ne h)
  have hB : ∀ q, B q ≠ 0 := by
    intro q h
    have h1 := congrArg (MvPolynomial.eval (Function.extend q ![0, 1, 2, 3, 4, 6] 0)) h
    simp only [B, concurrence, map_add, map_sub, map_mul, MvPolynomial.eval_X, map_zero, q.injective.extend_apply] at h1
    norm_num at h1
  have hP : (∏ p, A p) * ∏ q, B q ≠ 0 :=
    mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun p _ => hA p) (Finset.prod_ne_zero_iff.mpr fun q _ => hB q)
  obtain ⟨t, ht⟩ : ∃ t : V → ℝ, MvPolynomial.eval t ((∏ p, A p) * ∏ q, B q) ≠ 0 := by
    by_contra! h
    exact hP (MvPolynomial.funext fun t => by rw [h t, map_zero])
  rw [map_mul, map_prod, map_prod, mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.prod_ne_zero_iff] at ht
  refine ⟨t, fun u v h => ?_, fun q hq => ?_⟩
  · by_contra h1
    apply ht.1 (u, v) (Finset.mem_univ _)
    simp [A, h1, h]
  · have h1 := ht.2 ⟨q, hq⟩ (Finset.mem_univ _)
    simpa [B, concurrence] using h1

theorem injective_of_ne {V : Type} {a b c d e f : V} (h1 : a ≠ b) (h2 : c ≠ d) (h3 : e ≠ f) (h4 : a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d)
    (h5 : a ≠ e ∧ a ≠ f ∧ b ≠ e ∧ b ≠ f) (h6 : c ≠ e ∧ c ≠ f ∧ d ≠ e ∧ d ≠ f) : Function.Injective ![a, b, c, d, e, f] := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

/-! ### Chords of the parabola -/

/-- The point of the parabola with the parameter `t`. -/
def parabola (t : ℝ) : Plane := (t, t ^ 2)

/-- The segment between the points with the parameters `p` and `q`. -/
def chord (p q : ℝ) : Path (parabola p) (parabola q) where
  toFun t := ((1 - (t : ℝ)) * p + t * q, (1 - (t : ℝ)) * p ^ 2 + t * q ^ 2)
  continuous_toFun := by fun_prop
  source' := by simp [parabola]
  target' := by simp [parabola]

theorem chord_apply (p q : ℝ) (t : unitInterval) : chord p q t = ((1 - (t : ℝ)) * p + t * q, (1 - (t : ℝ)) * p ^ 2 + t * q ^ 2) := rfl

/-- The points of the open chord. -/
theorem mem_chord {p q : ℝ} (h : p ≠ q) (z : Plane) : z ∈ chord p q '' Ioo (0 : unitInterval) 1 ↔
    z.2 = (p + q) * z.1 - p * q ∧ (z.1 - p) / (q - p) ∈ Ioo (0 : ℝ) 1 := by
  have h0 : q - p ≠ 0 := sub_ne_zero.mpr h.symm
  constructor
  · rintro ⟨t, ht, rfl⟩
    have h1 : ((chord p q t).1 - p) / (q - p) = t := by
      rw [chord_apply, div_eq_iff h0]; ring
    refine ⟨?_, by rw [h1]; exact ht⟩
    rw [chord_apply]; ring
  · rintro ⟨h1, h2⟩
    refine ⟨⟨(z.1 - p) / (q - p), h2.1.le, h2.2.le⟩, h2, ?_⟩
    have h3 : (z.1 - p) / (q - p) * (q - p) = z.1 - p := div_mul_cancel₀ _ h0
    rw [chord_apply]
    apply Prod.ext <;> dsimp only
    · linear_combination h3
    · linear_combination (p + q) * h3 - h1

/-- The open chord is above the parabola. -/
theorem above_of_mem_chord {p q : ℝ} (h : p ≠ q) {z : Plane} (hz : z ∈ chord p q '' Ioo (0 : unitInterval) 1) : z.1 ^ 2 < z.2 := by
  obtain ⟨h1, h2, h3⟩ := (mem_chord h z).mp hz
  have h0 : q - p ≠ 0 := sub_ne_zero.mpr h.symm
  have h4 : (z.1 - p) / (q - p) * (q - p) = z.1 - p := div_mul_cancel₀ _ h0
  have h5 : 0 < (z.1 - p) / (q - p) * (1 - (z.1 - p) / (q - p)) * (q - p) ^ 2 := by
    have := sub_pos.mpr h3
    positivity
  have h6 : (z.1 - p) / (q - p) * (1 - (z.1 - p) / (q - p)) * (q - p) ^ 2 = (z.1 - p) * (q - z.1) := by
    linear_combination (q - p - (z.1 - p) / (q - p) * (q - p) - (z.1 - p)) * h4
  rw [h6] at h5
  rw [h1]
  linarith

/-! ### Two lines that cross -/

/-- Coordinates in which two lines are the axes. -/
def axes {m m' : ℝ} (h : m ≠ m') (k k' : ℝ) : Plane ≃ₜ Plane where
  toFun z := (z.2 - m' * z.1 + k', z.2 - m * z.1 + k)
  invFun w := ((w.1 - w.2 + k - k') / (m - m'), w.2 + m * ((w.1 - w.2 + k - k') / (m - m')) - k)
  left_inv z := by
    have h0 := sub_ne_zero.mpr h
    have h1 : (z.2 - m' * z.1 + k' - (z.2 - m * z.1 + k) + k - k') / (m - m') = z.1 := by rw [div_eq_iff h0]; ring
    apply Prod.ext
    · exact h1
    · dsimp only; rw [h1]; ring
  right_inv w := by
    have h0 := sub_ne_zero.mpr h
    have h1 : (w.1 - w.2 + k - k') / (m - m') * (m - m') = w.1 - w.2 + k - k' := div_mul_cancel₀ _ h0
    apply Prod.ext
    · dsimp only; linear_combination h1
    · dsimp only; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Two sets that are different lines in a neighbourhood of a common point cross there. -/
theorem properCrossing_of_lines {A B O : Set Plane} {m m' k k' : ℝ} (h : m ≠ m') (hO : IsOpen O) (hA : ∀ z ∈ O, z ∈ A ↔ z.2 = m * z.1 - k)
    (hB : ∀ z ∈ O, z ∈ B ↔ z.2 = m' * z.1 - k') {x : Plane} (hx : x ∈ O) (h1 : x ∈ A) (h2 : x ∈ B) : ProperCrossing A B x := by
  let c := (axes h k k').toOpenPartialHomeomorphOfImageEq O hO _ rfl
  have hc : ∀ z, c z = (z.2 - m' * z.1 + k', z.2 - m * z.1 + k) := fun z => rfl
  refine ⟨⟨c, hx, ?_, ?_, ?_⟩⟩
  · rw [hc, (hA x hx).mp h1]
    have h3 := (hA x hx).mp h1
    have h4 := (hB x hx).mp h2
    apply Prod.ext <;> dsimp only <;> linarith
  · ext w
    constructor
    · rintro ⟨z, ⟨hz, hzA⟩, rfl⟩
      refine ⟨c.map_source hz, ?_⟩
      have h3 := (hA z hz).mp hzA
      change (c z).2 = 0
      rw [hc]; dsimp only; linarith
    · rintro ⟨hw, h0⟩
      have hz := c.map_target hw
      have h3 : c (c.symm w) = w := c.right_inv hw
      refine ⟨c.symm w, ⟨hz, (hA _ hz).mpr ?_⟩, h3⟩
      have h4 : (c (c.symm w)).2 = 0 := by rw [h3]; exact h0
      rw [hc] at h4; dsimp only at h4; linarith
  · ext w
    constructor
    · rintro ⟨z, ⟨hz, hzB⟩, rfl⟩
      refine ⟨c.map_source hz, ?_⟩
      have h3 := (hB z hz).mp hzB
      change (c z).1 = 0
      rw [hc]; dsimp only; linarith
    · rintro ⟨hw, h0⟩
      have hz := c.map_target hw
      have h3 : c (c.symm w) = w := c.right_inv hw
      refine ⟨c.symm w, ⟨hz, (hB _ hz).mpr ?_⟩, h3⟩
      have h4 : (c (c.symm w)).1 = 0 := by rw [h3]; exact h0
      rw [hc] at h4; dsimp only at h4; linarith

/-! ### The drawing -/

/-- **Every finite graph has a drawing.** -/
theorem exists_drawing {V E : Type} [Finite V] [Finite E] (G : Graph V E) : Nonempty (AdmissibleDrawing G) := by
  obtain ⟨t, ht, hq⟩ := exists_generic V
  have h0 : ∀ e, t (G.src e) ≠ t (G.dst e) := fun e => ht.ne (G.loopless e)
  let D : ContinuousDrawing G :=
    { vertex := fun v => parabola (t v)
      vertex_injective := fun u v h => ht (congrArg Prod.fst h)
      edge := fun e => chord (t (G.src e)) (t (G.dst e))
      edge_injective := fun e s s' h => by
        have h1 := congrArg Prod.fst h
        rw [chord_apply, chord_apply] at h1
        dsimp only at h1
        have h2 : ((s : ℝ) - s') * (t (G.dst e) - t (G.src e)) = 0 := by linear_combination h1
        exact Subtype.ext (sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right (sub_ne_zero.mpr (h0 e).symm)))
      interior_avoids_vertices := fun e s hs v h => by
        have h1 := above_of_mem_chord (h0 e) ⟨s, hs, rfl⟩
        rw [h] at h1
        exact lt_irrefl _ h1 }
  have hD : ∀ e z, z ∈ edgeInterior D e ↔ z.2 = (t (G.src e) + t (G.dst e)) * z.1 - t (G.src e) * t (G.dst e) ∧
      (z.1 - t (G.src e)) / (t (G.dst e) - t (G.src e)) ∈ Ioo (0 : ℝ) 1 := fun e z => mem_chord (h0 e) z
  have hz : ∀ e z, z ∈ edgeInterior D e → z.1 ^ 2 < z.2 := fun e z h => above_of_mem_chord (h0 e) h
  -- edges with a common point have no common endpoint
  have hdis : ∀ e f z, e ≠ f → z ∈ edgeInterior D e → z ∈ edgeInterior D f →
      G.src e ≠ G.src f ∧ G.src e ≠ G.dst f ∧ G.dst e ≠ G.src f ∧ G.dst e ≠ G.dst f := by
    intro e f z hef he hf
    have h1 := ((hD e z).mp he).1
    have h2 := ((hD f z).mp hf).1
    have h3 := hz e z he
    -- two lines through a point of the parabola have no other common point
    have key : ∀ a b c : ℝ, b ≠ c → z.2 = (a + b) * z.1 - a * b → z.2 = (a + c) * z.1 - a * c → False := by
      intro a b c hbc h4 h5
      have h6 : (b - c) * (z.1 - a) = 0 := by linear_combination h5 - h4
      have h7 : z.1 = a := sub_eq_zero.mp ((mul_eq_zero.mp h6).resolve_left (sub_ne_zero.mpr hbc))
      rw [h4, h7] at h3
      linarith
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · by_cases h4 : G.dst e = G.dst f
      · exact hef (G.simple e f (Or.inl ⟨h, h4⟩))
      · exact key (t (G.src e)) _ _ (ht.ne h4) h1 (by rw [h]; exact h2)
    · by_cases h4 : G.dst e = G.src f
      · exact hef (G.simple e f (Or.inr ⟨h, h4⟩))
      · exact key (t (G.src e)) _ _ (ht.ne h4) h1 (by rw [h]; linear_combination h2)
    · by_cases h4 : G.src e = G.dst f
      · exact hef (G.simple e f (Or.inr ⟨h4, h⟩))
      · exact key (t (G.dst e)) _ _ (ht.ne h4) (by linear_combination h1) (by rw [h]; exact h2)
    · by_cases h4 : G.src e = G.src f
      · exact hef (G.simple e f (Or.inl ⟨h4, h⟩))
      · exact key (t (G.dst e)) _ _ (ht.ne h4) (by linear_combination h1) (by rw [h]; linear_combination h2)
  -- the lines of two edges with a common point are not parallel
  have hm : ∀ e f z, e ≠ f → z ∈ edgeInterior D e → z ∈ edgeInterior D f → t (G.src e) + t (G.dst e) ≠ t (G.src f) + t (G.dst f) := by
    intro e f z hef he hf h
    have h1 := ((hD e z).mp he).1
    have h2 := ((hD f z).mp hf).1
    obtain ⟨h3, h4, -, -⟩ := hdis e f z hef he hf
    have h5 : (t (G.src e) - t (G.src f)) * (t (G.src e) - t (G.dst f)) = 0 := by linear_combination h2 - h1 + (t (G.src e) - z.1) * h
    rcases mul_eq_zero.mp h5 with h6 | h6
    · exact h3 (ht (sub_eq_zero.mp h6))
    · exact h4 (ht (sub_eq_zero.mp h6))
  refine ⟨{ D with crossings_finite := ?_, crossings_proper := ?_, no_triples := ?_ }⟩
  · have h1 : ∀ e f, e ≠ f → (edgeInterior D e ∩ edgeInterior D f).Subsingleton := by
      rintro e f hef z ⟨hze, hzf⟩ w ⟨hwe, hwf⟩
      have h2 := ((hD e z).mp hze).1
      have h3 := ((hD f z).mp hzf).1
      have h4 := ((hD e w).mp hwe).1
      have h5 := ((hD f w).mp hwf).1
      have h6 : (t (G.src e) + t (G.dst e) - (t (G.src f) + t (G.dst f))) * (z.1 - w.1) = 0 := by linear_combination h3 - h2 + h4 - h5
      have h7 : z.1 = w.1 := sub_eq_zero.mp ((mul_eq_zero.mp h6).resolve_left (sub_ne_zero.mpr (hm e f z hef hze hzf)))
      exact Prod.ext h7 (by rw [h2, h4, h7])
    refine (finite_iUnion fun e => finite_iUnion fun f => finite_iUnion fun h : e ≠ f => (h1 e f h).finite).subset ?_
    rintro z ⟨e, f, hef, h2, h3⟩
    exact mem_iUnion.mpr ⟨e, mem_iUnion.mpr ⟨f, mem_iUnion.mpr ⟨hef, h2, h3⟩⟩⟩
  · intro e f hef z he hf
    refine properCrossing_of_lines (O := {w | (w.1 - t (G.src e)) / (t (G.dst e) - t (G.src e)) ∈ Ioo (0 : ℝ) 1 ∧
      (w.1 - t (G.src f)) / (t (G.dst f) - t (G.src f)) ∈ Ioo (0 : ℝ) 1}) (hm e f z hef he hf) ?_
      (fun w hw => ⟨fun h => ((hD e w).mp h).1, fun h => (hD e w).mpr ⟨h, hw.1⟩⟩) (fun w hw => ⟨fun h => ((hD f w).mp h).1, fun h => (hD f w).mpr ⟨h, hw.2⟩⟩)
      ⟨((hD e z).mp he).2, ((hD f z).mp hf).2⟩ he hf
    exact (isOpen_Ioo.preimage (by fun_prop)).inter (isOpen_Ioo.preimage (by fun_prop))
  · intro e f g hef heg hfg
    refine eq_empty_of_forall_notMem ?_
    rintro z ⟨⟨he, hf⟩, hg⟩
    exact hq _ (injective_of_ne (G.loopless e) (G.loopless f) (G.loopless g) (hdis e f z hef he hf) (hdis e g z heg he hg) (hdis f g z hfg hf hg))
      (concurrence_eq_zero ((hD e z).mp he).1 ((hD f z).mp hf).1 ((hD g z).mp hg).1)

end OddCrossing
