import OddCrossing.Pairs.CommonPoints
import OddCrossing.Pairs.CrossingMatrix

/-! **The inequality for bipartite graphs with a matrix for the pairs of edges.** Every edge has copies in two groups. In the first group there are
two kinds of copies. For two edges with the same head exactly one of the two kinds gives the entry one if the edges belong to the same set of the
division at the head, and none of them otherwise. The ranks of the forms for the single tails are almost as large as possible, and so there are many pairs
of edges with the entry one. -/

set_option linter.unusedSectionVars false

noncomputable section
open Finset Module
open scoped Classical BigOperators

namespace OddCrossing

section Entry

variable {A B E : Type} {a : E → A} {b : E → B} {J : E → E → ZMod 2} {c : E → ZMod 2} {I : E → Prop}

/-- The entry for a copy of `f` of the kind `ε` in the first group and a copy of `g` in the second group. -/
def copyEntry (b : E → B) (J : E → E → ZMod 2) (c : E → ZMod 2) (I : E → Prop) (f : E) (ε : Bool) (g : E) : ZMod 2 :=
  J f g + if b f = b g then headTerm c I (ε = true) f g else 0

/-- The kinds of the copies of `f` are numbered such that the entry for `f` itself is one for the second kind. -/
def kind (J : E → E → ZMod 2) (I : E → Prop) (f : E) (ε : Bool) : Bool := if J f f + (if I f then 1 else 0) = 1 then !ε else ε

theorem kind_injective (f : E) : Function.Injective (kind J I f) := by
  intro ε ε' h
  unfold kind at h
  by_cases h1 : J f f + (if I f then 1 else 0) = 1
  · rw [ite_eq_left h1, ite_eq_left h1] at h
    exact Bool.not_inj h
  · rwa [ite_eq_right h1, ite_eq_right h1] at h

/-- The number of kinds with the entry one. -/
theorem sum_copyEntry (h : HeadSplit b J c I) (f g : E) :
    (∑ ε : Bool, if copyEntry b J c I f (kind J I f ε) g ≠ 0 then (1 : ℝ) else 0) =
      if b f = b g then (if I f ↔ I g then 1 else 0) else if J f g = 1 then 2 else 0 := by
  have e1 : (1 : ZMod 2) + 1 = 0 := by decide
  have e2 : (∑ ε : Bool, if copyEntry b J c I f (kind J I f ε) g ≠ 0 then (1 : ℝ) else 0) =
      ∑ ε : Bool, if copyEntry b J c I f ε g ≠ 0 then (1 : ℝ) else 0 :=
    (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (kind_injective (J := J) (I := I) f))).sum_comp
      fun ε => if copyEntry b J c I f ε g ≠ 0 then (1 : ℝ) else 0
  rw [e2, Fintype.sum_bool]
  unfold copyEntry
  by_cases hb : b f = b g
  · simp only [hb, ite_true]
    by_cases hI : I f ↔ I g
    · rw [headTerm_same hI, headTerm_same hI]
      simp only [hI, iff_self, ite_true, Bool.false_eq_true, ite_false, add_zero]
      rw [← add_assoc (J f g) _ 1]
      rcases zmod2_eq (J f g + (c f + c g + if I g then 1 else 0)) with h1 | h1 <;> simp [h1, e1]
    · rw [h.add_headTerm _ hb hI, h.add_headTerm _ hb hI]
      simp [hI]
  · simp only [hb, ite_false, add_zero]
    rcases zmod2_eq (J f g) with h1 | h1
    · simp [h1]
    · simp only [h1, ne_eq, one_ne_zero, not_false_eq_true, ite_true]; norm_num

/-- For two edges with the same tail the entry for the copies is the entry for the row of the first edge. -/
theorem copyEntry_star (hinj : ∀ f g, a f = a g → b f = b g → f = g) {v : A} (f g : {f // a f = v}) (ε : Bool) :
    copyEntry b J c I f.val (kind J I f.val ε) g.val = if twinArc (fun f g : {f // a f = v} => J f.val g.val = 1) (f, ε) g then 1 else 0 := by
  unfold copyEntry twinArc
  by_cases h : f = g
  · subst h
    simp only [ite_true]
    unfold headTerm kind
    generalize c f.val = x
    generalize J f.val f.val = z
    by_cases h2 : I f.val <;> simp only [h2] <;> cases ε <;> revert x z <;> decide
  · have h1 : b f.val ≠ b g.val := fun h' => h (Subtype.ext (hinj _ _ (f.property.trans g.property.symm) h'))
    rw [ite_eq_right h1, add_zero, ite_eq_right (show ¬(f, ε).1 = g from h)]
    rcases zmod2_eq (J f.val g.val) with h2 | h2 <;> simp [h2]

end Entry

section Count

variable {A B E : Type} [Fintype A] [Fintype B] [Fintype E] {a : E → A} {b : E → B}

theorem sum_fin_prod {X : Type} [Fintype X] (s : ℕ) (F : X → ℝ) : ∑ p : Fin s × X, F p.2 = s * ∑ x, F x := by
  rw [Fintype.sum_prod_type]
  change ∑ _i : Fin s, ∑ x, F x = _
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **The number of the pairs of copies with different tails and the entry one.** -/
theorem sum_card_copies {J : E → E → ZMod 2} {c : E → ZMod 2} {I : E → Prop} (h : HeadSplit b J c I) (s n : ℕ) :
    ∑ v, ∑ v' ∈ univ.erase v, (#{p : (Fin s × ({f // a f = v} × Bool)) × (Fin n × {g // a g = v'}) |
      copyEntry b J c I p.1.2.1.val (kind J I p.1.2.1.val p.1.2.2) p.2.2.val ≠ 0} : ℝ) = s * n * (2 * oddCard a b J + headCard a b I) := by
  let F : E → Bool → E → ZMod 2 := fun f ε g => copyEntry b J c I f (kind J I f ε) g
  let D : E → E → ℝ := fun f g => ∑ ε : Bool, if F f ε g ≠ 0 then (1 : ℝ) else 0
  have hD : ∀ f g, D f g = if b f = b g then (if I f ↔ I g then 1 else 0) else if J f g = 1 then 2 else 0 := sum_copyEntry h
  have h1 : ∀ v v', (#{p : (Fin s × ({f // a f = v} × Bool)) × (Fin n × {g // a g = v'}) | F p.1.2.1.val p.1.2.2 p.2.2.val ≠ 0} : ℝ) =
      s * n * ∑ f : {f // a f = v}, ∑ g : {g // a g = v'}, D f.val g.val := by
    intro v v'
    rw [card_filter, Nat.cast_sum, Fintype.sum_prod_type]
    calc _ = ∑ p : Fin s × ({f // a f = v} × Bool), ∑ q : Fin n × {g // a g = v'}, if F p.2.1.val p.2.2 q.2.val ≠ 0 then (1 : ℝ) else 0 :=
          sum_congr rfl fun p _ => sum_congr rfl fun q _ => by push_cast; rfl
      _ = ∑ p : Fin s × ({f // a f = v} × Bool), n * ∑ g : {g // a g = v'}, if F p.2.1.val p.2.2 g.val ≠ 0 then (1 : ℝ) else 0 :=
          sum_congr rfl fun p _ => sum_fin_prod n fun g : {g // a g = v'} => if F p.2.1.val p.2.2 g.val ≠ 0 then (1 : ℝ) else 0
      _ = s * ∑ p : {f // a f = v} × Bool, n * ∑ g : {g // a g = v'}, if F p.1.val p.2 g.val ≠ 0 then (1 : ℝ) else 0 :=
          sum_fin_prod s fun p : {f // a f = v} × Bool => n * ∑ g : {g // a g = v'}, if F p.1.val p.2 g.val ≠ 0 then (1 : ℝ) else 0
      _ = _ := by
          rw [← mul_sum, ← mul_assoc, Fintype.sum_prod_type]
          refine congrArg _ (sum_congr rfl fun f _ => ?_)
          rw [sum_comm]
  have h2 : ∀ v, ∑ v' ∈ univ.erase v, ∑ f : {f // a f = v}, ∑ g : {g // a g = v'}, D f.val g.val =
      ∑ f : {f // a f = v}, ∑ g, if a f.val ≠ a g then D f.val g else 0 := by
    intro v
    rw [sum_comm]
    refine sum_congr rfl fun f _ => ?_
    rw [← Fintype.sum_fiberwise a fun g => if a f.val ≠ a g then D f.val g else 0]
    rw [← sum_subset (subset_univ (univ.erase v)) fun v' _ hv' => ?_]
    · refine sum_congr rfl fun v' hv' => sum_congr rfl fun g _ => ?_
      rw [ite_eq_left]
      rw [f.property, g.property]
      exact (ne_of_mem_erase hv').symm
    · have hv'' : v' = v := by
        by_contra h3
        exact hv' (mem_erase.mpr ⟨h3, mem_univ _⟩)
      refine sum_eq_zero fun g _ => ite_eq_right ?_
      rw [f.property, g.property, hv'', not_not]
  rw [sum_congr rfl fun v _ => sum_congr rfl fun v' _ => h1 v v', sum_congr rfl fun v _ => (mul_sum _ _ _).symm, ← mul_sum]
  refine congrArg _ ?_
  rw [sum_congr rfl fun v _ => h2 v, Fintype.sum_fiberwise a fun f => ∑ g, if a f ≠ a g then D f g else 0]
  have h3 : (oddCard a b J : ℝ) = ∑ f, ∑ g, if a f ≠ a g ∧ b f ≠ b g ∧ J f g = 1 then (1 : ℝ) else 0 := by
    unfold oddCard
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, Nat.cast_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun f _ => sum_congr rfl fun g _ => by push_cast; rfl
  have h4 : (headCard a b I : ℝ) = ∑ f, ∑ g, if a f ≠ a g ∧ b f = b g ∧ (I f ↔ I g) then (1 : ℝ) else 0 := by
    unfold headCard
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, Nat.cast_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun f _ => sum_congr rfl fun g _ => by push_cast; rfl
  rw [h3, h4, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun f _ => ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun g _ => ?_
  rw [hD]
  by_cases h5 : a f = a g <;> by_cases h6 : b f = b g <;> by_cases h7 : J f g = 1 <;> by_cases h8 : I f ↔ I g <;> simp [h5, h6, h7, h8]

end Count

section Main

variable {A B E : Type} [Fintype A] [Fintype B] [Fintype E] {a : E → A} {b : E → B}

/-- The inequality with a small error. -/
theorem integer_bound_approx {γ : ℕ} (hinj : ∀ f g, a f = a g → b f = b g → f = g) {J : E → E → ZMod 2}
    (hJ : BipartiteCrossingMatrix γ a b J) {c : E → ZMod 2} {I : E → Prop} (hI : HeadSplit b J c I) {r : ℕ} (hr : 1 ≤ r)
    (hrB : r ≤ Fintype.card B) {α β θ : ℝ} (hα : RankFactors α β) (hθ : 0 < θ) :
    α * (2 * r * (Fintype.card E - r * Fintype.card A) - 2 * θ * Fintype.card A) - 4 * β * r * (Fintype.card B - (1 - γ / 2) * r) ≤
      2 * oddCard a b J + headCard a b I := by
  have hBne : Nonempty B := Fintype.card_pos_iff.mp (by omega)
  -- the field
  let K : Type := FractionRing (MvPolynomial (Fin 1) (ZMod 2))
  have hinf : Infinite K :=
    Infinite.of_injective _ (IsFractionRing.injective (MvPolynomial (Fin 1) (ZMod 2)) (FractionRing (MvPolynomial (Fin 1) (ZMod 2))))
  let φ : ZMod 2 →+* K := algebraMap (ZMod 2) K
  have h2 : (2 : K) = 0 := by
    have h3 := congrArg φ (show (2 : ZMod 2) = 0 from rfl)
    rwa [map_ofNat, map_zero] at h3
  -- the tournaments at the tails
  let V : A → Type := fun v => {f // a f = v}
  let g : ∀ v, V v → B := fun v f => b f.val
  have hg : ∀ v, Function.Injective (g v) := fun v f f' h => Subtype.ext (hinj _ _ (f.property.trans f'.property.symm) h)
  let T : ∀ v, V v → V v → Prop := fun v f f' => J f.val f'.val = 1
  have hT : ∀ v, IsTournament (T v) := by
    intro v f f' hff
    have h3 := hJ.adj f.val f'.val (fun h => hff (Subtype.ext h)) (f.property.trans f'.property.symm)
    change J f.val f'.val = 1 ↔ ¬J f'.val f.val = 1
    rcases zmod2_eq (J f.val f'.val) with h4 | h4 <;> rcases zmod2_eq (J f'.val f.val) with h5 | h5 <;> rw [h4, h5] at h3 ⊢ <;>
      revert h3 <;> decide
  -- the points
  obtain ⟨n, x, hn, hx, hS⟩ := exists_common_points h2 hg hT hr hθ
  let G : ∀ v, V v × Bool → B × Bool := fun v p => (g v p.1, kind J I p.1.val p.2)
  have hG : ∀ v, Function.Injective (G v) := fun v p p' h => by
    have h3 := hg v (Prod.mk.inj h).1
    have h4 := (Prod.mk.inj h).2
    rw [h3] at h4
    exact Prod.ext h3 (kind_injective _ h4)
  obtain ⟨s, t, hs, htinj, hgood⟩ := exists_common_points' (r := r) hg hG T x hθ
  let y : ∀ v, Fin n × V v → K := fun v i => x (i.1, g v i.2)
  have hy : ∀ v, Function.Injective (y v) := fun v i j h => Prod.ext (Prod.mk.inj (hx h)).1 (hg v (Prod.mk.inj (hx h)).2)
  choose l hl0 hl using fun v => exists_weights (hy v)
  obtain ⟨wA, wB, eA, eB, yJ, zJ, hform⟩ := hJ.form
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hE : ∑ v, (Fintype.card (V v) : ℝ) = Fintype.card E := by
    have h3 := Fintype.sum_fiberwise a fun _ => (1 : ℝ)
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at h3
    exact h3
  -- the bound for the pairs
  have key := pair_bound (K := K) (I := fun v => Fin s × (V v × Bool)) (I' := fun v => Fin n × V v) htinj hx (fun v f => (f.1, G v f.2))
    (fun v i => (i.1, g v i.2)) l (fun v => n * (Fintype.card (V v) - r)) (Qa := s * (2 * r)) (Qb := n * r)
    (by rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]; exact Nat.mul_le_mul_left _ (by omega))
    (by rw [Fintype.card_prod, Fintype.card_fin]; exact Nat.mul_le_mul_left _ hrB)
    (fun v v' f i => φ (copyEntry b J c I f.2.1.val (kind J I f.2.1.val f.2.2) i.2.val))
    (fun v' h i => φ (wB h.2.1 i.2.val + if h.2.1 = b i.2.val then
      c i.2.val + (if I i.2.val then 1 else 0) + (if h.2.2 = true ∧ I i.2.val then 1 else 0) else 0))
    (fun v f h => φ (eB f.2.1.val h.2 + if b f.2.1.val = h.2 then
      c f.2.1.val + (if kind J I f.2.1.val f.2.2 = true ∧ ¬I f.2.1.val then 1 else 0) else 0)) (fun v v' i => φ (wA v i.2.val)) (fun v v' f => φ (eA f.2.1.val v'))
    (fun v i f => φ (yJ i f.2.1.val)) (fun v' i g => φ (zJ i g.2.val)) (fun v' c hc d hd => ?_) (fun v v' f i => ?_) hα
    (u := 2 * r * s * n * (Fintype.card E - r * Fintype.card A) - s * (θ * n + θ) * Fintype.card A) ?_
  · -- the numbers
    replace key := key.trans (le_of_eq (Eq.trans (sum_congr rfl fun v _ => sum_congr rfl fun v' _ => congrArg _ (congrArg card (by
      ext p; simp only [mem_filter, mem_univ, true_and, ne_eq, map_eq_zero]))) (sum_card_copies (a := a) hI s n)))
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool] at key
    push_cast at key
    have h4 : (0 : ℝ) < s * n := by positivity
    have h5 : (s : ℝ) * (θ * n + θ) * Fintype.card A ≤ s * n * (2 * θ * Fintype.card A) := by
      have h6 : θ * n + θ ≤ 2 * θ * n := by nlinarith
      have h7 : (0 : ℝ) ≤ Fintype.card A := Nat.cast_nonneg _
      calc _ ≤ s * (2 * θ * n) * Fintype.card A := by gcongr
        _ = _ := by ring
    have h6 := mul_le_mul_of_nonneg_left h5 hα.nonneg
    refine le_of_mul_le_mul_left ?_ h4
    linarith
  · -- the moments of the weights
    have h3 := hl v' (c + d) (by
      rw [Fintype.card_prod, Fintype.card_fin]
      rcases Nat.le_total (Fintype.card (V v')) r with h4 | h4
      · rw [Nat.sub_eq_zero_of_le h4, Nat.mul_zero] at hc
        omega
      · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le h4
        rw [hm, Nat.add_sub_cancel_left] at hc
        rw [hm, Nat.mul_add]
        omega)
    exact h3
  · -- the matrix is a sum of terms with one end
    have h3 : copyEntry b J c I f.2.1.val (kind J I f.2.1.val f.2.2) i.2.val = (wB (b f.2.1.val) i.2.val +
        if b f.2.1.val = b i.2.val then c i.2.val + (if I i.2.val then 1 else 0) +
          (if kind J I f.2.1.val f.2.2 = true ∧ I i.2.val then 1 else 0) else 0) +
        (eB f.2.1.val (b i.2.val) + if b f.2.1.val = b i.2.val then
          c f.2.1.val + (if kind J I f.2.1.val f.2.2 = true ∧ ¬I f.2.1.val then 1 else 0) else 0) + wA v i.2.val + eA f.2.1.val v' +
          ∑ j, yJ j f.2.1.val * zJ j i.2.val := by
      unfold copyEntry
      rw [hform f.2.1.val i.2.val, f.2.1.property, i.2.property, headTerm_eq]
      by_cases h4 : b f.2.1.val = b i.2.val
      · simp only [ite_eq_left h4]; ring_nf
      · simp only [ite_eq_right h4]; ring
    rw [h3, map_add, map_add, map_add, map_add, map_sum]
    simp only [map_mul]
    rfl
  · -- the ranks for the single tails
    have h3 : ∀ v, 2 * r * s * n * ((Fintype.card (V v) : ℝ) - r) - s * (θ * n + θ) ≤ (finrank K ((momSol (fun f : Fin s × (V v × Bool) =>
        t (f.1, G v f.2)) (fun _ => ⊤) (fun _ => ⊥) (s * (2 * r))).map (pairForm (fun f : Fin s × (V v × Bool) => t (f.1, G v f.2))
          (y v) (l v) (fun f i => φ (copyEntry b J c I f.2.1.val (kind J I f.2.1.val f.2.2) i.2.val)) (s * (2 * r)) (n * r) (n * (Fintype.card (V v) - r)))) : ℝ) := by
      intro v
      have h0 : (0 : ℝ) ≤ s * (θ * n + θ) := by positivity
      rcases Nat.lt_or_ge r (Fintype.card (V v)) with h4 | h4
      · have h5 := star_rank (by omega : Fintype.card (V v) = (Fintype.card (V v) - r) + r) (T v) (hy v) (hl0 v) (hl v) (hS v h4) (hgood v h4)
        have h6 : (fun (f : Fin s × (V v × Bool)) (i : Fin n × V v) => φ (copyEntry b J c I f.2.1.val (kind J I f.2.1.val f.2.2) i.2.val)) =
            fun f i => if twinArc (T v) f.2 i.2 then 1 else 0 := by
          funext f i
          rw [copyEntry_star hinj f.2.1 i.2 f.2.2]
          by_cases h7 : twinArc (T v) f.2 i.2
          · rw [ite_eq_left h7, ite_eq_left h7, map_one]
          · rw [ite_eq_right h7, ite_eq_right h7, map_zero]
        rw [h6]
        refine le_trans (le_of_eq ?_) h5
        rw [Nat.cast_sub h4.le]
      · have h5 : (Fintype.card (V v) : ℝ) ≤ r := by exact_mod_cast h4
        have h6 : 2 * r * s * n * ((Fintype.card (V v) : ℝ) - r) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
        exact le_trans (by linarith) (Nat.cast_nonneg _)
    refine le_trans (le_of_eq ?_) (sum_le_sum fun v _ => h3 v)
    rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib, hE, sum_const, sum_const, card_univ, nsmul_eq_mul, nsmul_eq_mul]
    ring

/-- **The inequality for bipartite graphs, for integers `r`.** Let `J` be a crossing matrix of genus `γ`. Then the number of the ordered pairs of edges without a
common endpoint and with the entry one, plus half of the number of the ordered pairs of edges with the same head and different tails that belong to the
same set of a division at the head, is at least `α * r * (e - r * m₁) - 2 * β * r * (m₂ - (1 - γ / 2) * r)` for all integers `r` with `1 ≤ r ≤ m₂`. We can
take `α = 2 * t - 1` and `β = t ^ 2` for every real number `t ≥ 1 / 2`, and also `α = β = 2`. -/
theorem integer_bound {γ : ℕ} (hinj : ∀ f g, a f = a g → b f = b g → f = g) {J : E → E → ZMod 2}
    (hJ : BipartiteCrossingMatrix γ a b J) {c : E → ZMod 2} {I : E → Prop} (hI : HeadSplit b J c I) {r : ℕ} (hr : 1 ≤ r)
    (hrB : r ≤ Fintype.card B) {α β : ℝ} (hα : RankFactors α β) :
    2 * α * r * (Fintype.card E - r * Fintype.card A) - 4 * β * r * (Fintype.card B - (1 - γ / 2) * r) ≤
      2 * oddCard a b J + headCard a b I := by
  have hA : (0 : ℝ) ≤ Fintype.card A := Nat.cast_nonneg _
  have hα0 := hα.nonneg
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  obtain ⟨C, hC⟩ : ∃ C, C = α * (2 * Fintype.card A) + 1 := ⟨_, rfl⟩
  have hC0 : 0 < C := by rw [hC]; positivity
  have h1 := integer_bound_approx hinj hJ hI hr hrB hα (θ := δ / C) (by positivity)
  have h2 : α * (2 * (δ / C) * Fintype.card A) ≤ δ := by
    calc _ = α * (2 * Fintype.card A) * (δ / C) := by ring
      _ ≤ C * (δ / C) := mul_le_mul_of_nonneg_right (by rw [hC]; linarith) (by positivity)
      _ = δ := by field_simp
  linarith

end Main

end OddCrossing
