module

public import Mathlib.Data.Nat.Choose.Cast
public import OddCrossing.Drawing.Matrix
public import OddCrossing.Graphs.AllGraphs

/-!
**Graphs with large chromatic number** (Albertson's conjecture for chromatic numbers that are at least 18).

Let `S` be a smallest set of vertices that cannot be colored with `c - 1` colors, and let `c + s` be its number of vertices. Every vertex has at least `c - 1` neighbours in `S`,
and at most `2 * s ^ 2` edges are missing. The bound for all graphs, for the subgraph that is induced by `S`, gives the theorem with the first estimate if `s` is large and with
the second estimate if `s` is small.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
open Finset OAI.Paper170
open scoped BigOperators Classical

namespace OddCrossing

variable {V E : Type} [Fintype V] [Fintype E]

/-- The bound for all graphs, applied to the subgraph that is induced by a set `S` of vertices. -/
theorem induced_bound (G : Graph V E) (S : Finset V) (r : ℕ) (h : r < S.card) :
    ((r.choose 2 : ℕ) : ℤ) * ((Fintype.card (Inside G S) : ℤ) - (r + 1) * S.card + ((r + 2).choose 2 : ℕ)) ≤
      independentOddCrossingNumber G := by
  obtain ⟨J, hJ, hw⟩ := exists_best_matrix G
  have h2 : (oddEntries G J : ℤ) = 2 * independentOddCrossingNumber G := by
    have h3 : (oddEntries G J : ℝ) = 2 * independentOddCrossingNumber G := by linarith
    exact_mod_cast h3
  match r, h with
  | 0, _ => simp
  | 1, _ => simp
  | m + 2, h =>
    have h1 := odd_induced (m := m) hJ S.card S rfl (by omega)
    rw [h2] at h1
    push_cast at h1 ⊢
    linarith

theorem Adjacent.symm {G : Graph V E} {u v : V} (h : Adjacent G u v) : Adjacent G v u := by
  obtain ⟨e, h | h⟩ := h
  · exact ⟨e, Or.inr h⟩
  · exact ⟨e, Or.inl h⟩

/-- Every assignment of `k` colors to the vertices gives the same color to both endpoints of some edge in `S`. -/
def NotColorable (G : Graph V E) (k : ℕ) (S : Finset V) : Prop :=
  ∀ f : V → Fin k, ∃ e, G.src e ∈ S ∧ G.dst e ∈ S ∧ f (G.src e) = f (G.dst e)

/-- A vertex that is necessary for `S` not to be colorable has at least `k` neighbours in `S`. -/
theorem le_degree {G : Graph V E} {k : ℕ} {S : Finset V} (hS : NotColorable G k S) {v : V}
    (hv : ¬NotColorable G k (S.erase v)) : k ≤ (S.filter fun w => Adjacent G v w).card := by
  by_contra h
  push Not at h
  unfold NotColorable at hv
  push Not at hv
  obtain ⟨f, hf⟩ := hv
  obtain ⟨a, ha⟩ : ∃ a, a ∉ (S.filter fun w => Adjacent G v w).image f := by
    by_contra h1
    push Not at h1
    have h2 : (univ : Finset (Fin k)) ⊆ (S.filter fun w => Adjacent G v w).image f := fun a _ => h1 a
    have h3 := (card_le_card h2).trans card_image_le
    rw [card_univ, Fintype.card_fin] at h3
    omega
  obtain ⟨e, h1, h2, h3⟩ := hS (Function.update f v a)
  have hne := G.loopless e
  by_cases h4 : G.src e = v
  · have h5 : G.dst e ≠ v := fun h => hne (h4.trans h.symm)
    rw [h4, Function.update_self, Function.update_of_ne h5] at h3
    exact ha (mem_image.mpr ⟨G.dst e, mem_filter.mpr ⟨h2, ⟨e, Or.inl ⟨h4, rfl⟩⟩⟩, h3.symm⟩)
  · by_cases h5 : G.dst e = v
    · rw [h5, Function.update_self, Function.update_of_ne h4] at h3
      exact ha (mem_image.mpr ⟨G.src e, mem_filter.mpr ⟨h1, ⟨e, Or.inr ⟨rfl, h5⟩⟩⟩, h3⟩)
    · rw [Function.update_of_ne h4, Function.update_of_ne h5] at h3
      exact hf e (mem_erase.mpr ⟨h4, h1⟩) (mem_erase.mpr ⟨h5, h2⟩) h3

/-- Every edge gives at most two ordered pairs of joined vertices. -/
theorem card_joined_le (G : Graph V E) (S : Finset V) :
    ((S ×ˢ S).filter fun p => Adjacent G p.1 p.2).card ≤ 2 * Fintype.card (Inside G S) := by
  have h : Fintype.card (Inside G S × Bool) = 2 * Fintype.card (Inside G S) := by
    rw [Fintype.card_prod, Fintype.card_bool, mul_comm]
  rw [← h, ← card_univ]
  apply card_le_card_of_surjOn (fun x : Inside G S × Bool =>
    if x.2 then (G.src x.1.val, G.dst x.1.val) else (G.dst x.1.val, G.src x.1.val))
  rintro ⟨u, v⟩ hp
  obtain ⟨hp1, e, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := mem_filter.mp (mem_coe.mp hp)
  · obtain ⟨hu, hv⟩ := mem_product.mp hp1
    exact ⟨(⟨e, by rw [h1, h2]; exact ⟨hu, hv⟩⟩, true), mem_coe.mpr (mem_univ _), by simp [h1, h2]⟩
  · obtain ⟨hu, hv⟩ := mem_product.mp hp1
    exact ⟨(⟨e, by rw [h1, h2]; exact ⟨hv, hu⟩⟩, false), mem_coe.mpr (mem_univ _), by simp [h1, h2]⟩

/-- There are `q` disjoint pairs of vertices of `S` that are not joined. -/
def FreePairs (G : Graph V E) (S : Finset V) (q : ℕ) : Prop :=
  ∃ a b : Fin q → V, Function.Injective a ∧ Function.Injective b ∧ (∀ i j, a i ≠ b j) ∧
    (∀ i, a i ∈ S ∧ b i ∈ S) ∧ ∀ i, ¬Adjacent G (a i) (b i)

/-- If the vertices of `q` disjoint pairs get the same color, then `|S| - q` colors are enough. -/
theorem FreePairs.lt_card {G : Graph V E} {k : ℕ} (hk : 0 < k) {S : Finset V} (hS : NotColorable G k S) {q : ℕ}
    (h : FreePairs G S q) : k + q < S.card := by
  obtain ⟨a, b, ha, hb, hab, hin, hfree⟩ := h
  by_contra hcard
  push Not at hcard
  set T : Finset V := S \ univ.image b with hT
  have hT1 : T.card + q = S.card := by
    have h1 : univ.image b ⊆ S := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := mem_image.mp hx
      exact (hin i).2
    have h2 := card_sdiff_add_card_eq_card h1
    rw [card_image_of_injective _ hb, card_univ, Fintype.card_fin] at h2
    exact h2
  obtain ⟨φ⟩ : Nonempty ({x // x ∈ T} ↪ Fin k) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_coe, Fintype.card_fin]
    omega
  let g : V → V := fun x => if h : ∃ i, b i = x then a h.choose else x
  have g1 : ∀ i, g (b i) = a i := by
    intro i
    have h : ∃ j, b j = b i := ⟨i, rfl⟩
    have h2 : h.choose = i := hb h.choose_spec
    simp only [g, dite_eq_left h, h2]
  have g2 : ∀ x, (¬∃ i, b i = x) → g x = x := fun x h => dite_eq_right h
  have g3 : ∀ x ∈ S, g x ∈ T := by
    intro x hx
    rw [hT, mem_sdiff, mem_image]
    by_cases h : ∃ i, b i = x
    · obtain ⟨i, rfl⟩ := h
      rw [g1]
      exact ⟨(hin i).1, fun ⟨j, _, hj⟩ => hab i j hj.symm⟩
    · rw [g2 x h]
      exact ⟨hx, fun ⟨j, _, hj⟩ => h ⟨j, hj⟩⟩
  obtain ⟨e, h1, h2, h3⟩ := hS (fun x => if h : g x ∈ T then φ ⟨g x, h⟩ else ⟨0, hk⟩)
  simp only [dite_eq_left (g3 _ h1), dite_eq_left (g3 _ h2)] at h3
  have h4 : g (G.src e) = g (G.dst e) := congrArg Subtype.val (φ.injective h3)
  by_cases h5 : ∃ i, b i = G.src e
  · obtain ⟨i, hi⟩ := h5
    by_cases h6 : ∃ j, b j = G.dst e
    · obtain ⟨j, hj⟩ := h6
      rw [← hi, ← hj, g1, g1] at h4
      exact G.loopless e (by rw [← hi, ← hj, ha h4])
    · rw [← hi, g1, g2 _ h6] at h4
      exact hfree i ⟨e, Or.inr ⟨hi.symm, h4.symm⟩⟩
  · rw [g2 _ h5] at h4
    by_cases h6 : ∃ j, b j = G.dst e
    · obtain ⟨j, hj⟩ := h6
      rw [← hj, g1] at h4
      exact hfree j ⟨e, Or.inl ⟨h4, hj.symm⟩⟩
    · rw [g2 _ h6] at h4
      exact G.loopless e h4

/-- A family of disjoint pairs that cannot be extended by one more pair of the remaining vertices. -/
theorem exists_maximal_pairs {G : Graph V E} {k : ℕ} (hk : 0 < k) {S : Finset V} (hS : NotColorable G k S) :
    ∃ q, FreePairs G S q ∧ ¬FreePairs G S (q + 1) := by
  by_contra h
  push Not at h
  have h1 : ∀ q, FreePairs G S q := by
    intro q
    induction q with
    | zero => exact ⟨Fin.elim0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
        fun i => i.elim0⟩
    | succ q ih => exact h q ih
  have := (h1 S.card).lt_card hk hS
  omega

/-- At most `4 s ^ 2` ordered pairs of different vertices are not joined. -/
theorem card_missing_le {G : Graph V E} {k s : ℕ} (hk : 0 < k) {S : Finset V} (hS : NotColorable G k S)
    (hs : S.card = k + 1 + s) (hdeg : ∀ v ∈ S, k ≤ (S.filter fun w => Adjacent G v w).card) :
    ((S ×ˢ S).filter fun p => p.1 ≠ p.2 ∧ ¬Adjacent G p.1 p.2).card ≤ 4 * s ^ 2 := by
  obtain ⟨q, hfp, hmax⟩ := exists_maximal_pairs hk hS
  have hq := hfp.lt_card hk hS
  obtain ⟨a, b, ha, hb, hab, hin, hfree⟩ := hfp
  set W : Finset V := univ.image a ∪ univ.image b with hW
  have hWc : W.card ≤ 2 * s := by
    refine (card_union_le _ _).trans ?_
    have h1 := card_image_le (s := (univ : Finset (Fin q))) (f := a)
    have h2 := card_image_le (s := (univ : Finset (Fin q))) (f := b)
    rw [card_univ, Fintype.card_fin] at h1 h2
    omega
  have hWS : W ⊆ S := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · obtain ⟨i, _, rfl⟩ := mem_image.mp h; exact (hin i).1
    · obtain ⟨i, _, rfl⟩ := mem_image.mp h; exact (hin i).2
  have hout : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬Adjacent G u v → u ∈ W ∨ v ∈ W := by
    intro u hu v hv huv hn
    by_contra h
    push Not at h
    obtain ⟨h1, h2⟩ := h
    have h1a : ∀ i, a i ≠ u := fun i hi => h1 (mem_union_left _ (mem_image.mpr ⟨i, mem_univ _, hi⟩))
    have h1b : ∀ i, b i ≠ u := fun i hi => h1 (mem_union_right _ (mem_image.mpr ⟨i, mem_univ _, hi⟩))
    have h2a : ∀ i, a i ≠ v := fun i hi => h2 (mem_union_left _ (mem_image.mpr ⟨i, mem_univ _, hi⟩))
    have h2b : ∀ i, b i ≠ v := fun i hi => h2 (mem_union_right _ (mem_image.mpr ⟨i, mem_univ _, hi⟩))
    apply hmax
    refine ⟨Fin.cons u a, Fin.cons v b, Fin.cons_injective_iff.mpr ⟨fun ⟨i, hi⟩ => h1a i hi, ha⟩,
      Fin.cons_injective_iff.mpr ⟨fun ⟨i, hi⟩ => h2b i hi, hb⟩, ?_, ?_, ?_⟩
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · simpa using huv
      · simpa using (h1b j).symm
      · simpa using h2a i
      · simpa using hab i j
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using ⟨hu, hv⟩
      · simpa using hin i
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hn
      · simpa using hfree i
  have hmiss : ∀ v ∈ S, (S.filter fun w => v ≠ w ∧ ¬Adjacent G v w).card ≤ s := by
    intro v hv
    have h1 := hdeg v hv
    have h2 : (S.filter fun w => v ≠ w ∧ ¬Adjacent G v w) ∪ (S.filter fun w => Adjacent G v w) ⊆ S.erase v := by
      intro w hw
      rcases mem_union.mp hw with h | h
      · obtain ⟨h3, h4, _⟩ := mem_filter.mp h
        exact mem_erase.mpr ⟨h4.symm, h3⟩
      · obtain ⟨h3, e, h4⟩ := mem_filter.mp h
        refine mem_erase.mpr ⟨?_, h3⟩
        rintro rfl
        rcases h4 with ⟨h5, h6⟩ | ⟨h5, h6⟩
        · exact G.loopless e (h5.trans h6.symm)
        · exact G.loopless e (h5.trans h6.symm)
    have h3 : Disjoint (S.filter fun w => v ≠ w ∧ ¬Adjacent G v w) (S.filter fun w => Adjacent G v w) :=
      disjoint_filter.mpr fun w _ h h' => h.2 h'
    have h4 := card_le_card h2
    rw [card_union_of_disjoint h3, card_erase_of_mem hv] at h4
    omega
  have hA : ((W ×ˢ S).filter fun p => p.1 ≠ p.2 ∧ ¬Adjacent G p.1 p.2).card ≤ W.card * s := by
    rw [card_filter, sum_product]
    refine (sum_le_card_nsmul W _ s ?_).trans (by rw [smul_eq_mul])
    intro v hv
    rw [← card_filter]
    exact hmiss v (hWS hv)
  have hsub : ((S ×ˢ S).filter fun p => p.1 ≠ p.2 ∧ ¬Adjacent G p.1 p.2) ⊆
      ((W ×ˢ S).filter fun p => p.1 ≠ p.2 ∧ ¬Adjacent G p.1 p.2) ∪
        (((W ×ˢ S).filter fun p => p.1 ≠ p.2 ∧ ¬Adjacent G p.1 p.2).image Prod.swap) := by
    rintro ⟨u, v⟩ hp
    obtain ⟨h1, h2, h3⟩ := mem_filter.mp hp
    obtain ⟨hu, hv⟩ := mem_product.mp h1
    rcases hout u hu v hv h2 h3 with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_product.mpr ⟨h, hv⟩, h2, h3⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨(v, u), mem_filter.mpr ⟨mem_product.mpr ⟨h, hu⟩, Ne.symm h2,
        fun h => h3 h.symm⟩, rfl⟩)
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  have h2 := h1.trans (Nat.add_le_add_left card_image_le _)
  have h3 : W.card * s ≤ 2 * s * s := Nat.mul_le_mul_right s hWc
  nlinarith

/-- Two lower bounds for the number of edges. -/
theorem edges_lower {G : Graph V E} {k s : ℕ} (hk : 0 < k) {S : Finset V} (hS : NotColorable G k S)
    (hs : S.card = k + 1 + s) (hdeg : ∀ v ∈ S, k ≤ (S.filter fun w => Adjacent G v w).card) :
    k * S.card ≤ 2 * Fintype.card (Inside G S) ∧
      S.card * S.card ≤ 2 * Fintype.card (Inside G S) + S.card + 4 * s ^ 2 := by
  have h1 := card_joined_le G S
  constructor
  · refine le_trans ?_ h1
    rw [card_filter, sum_product, mul_comm, ← smul_eq_mul]
    apply card_nsmul_le_sum
    intro v hv
    rw [← card_filter]
    exact hdeg v hv
  · have h2 := card_missing_le hk hS hs hdeg
    have h3 : S ×ˢ S ⊆ (((S ×ˢ S).filter fun p => Adjacent G p.1 p.2) ∪ S.image fun v => (v, v)) ∪
        ((S ×ˢ S).filter fun p => p.1 ≠ p.2 ∧ ¬Adjacent G p.1 p.2) := by
      rintro ⟨u, v⟩ hp
      by_cases h4 : Adjacent G u v
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hp, h4⟩))
      · by_cases h5 : u = v
        · subst h5
          exact mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨u, (mem_product.mp hp).1, rfl⟩))
        · exact mem_union_right _ (mem_filter.mpr ⟨hp, h5, h4⟩)
    have h4 := card_le_card h3
    have h5 := card_union_le (((S ×ˢ S).filter fun p => Adjacent G p.1 p.2) ∪ S.image fun v => (v, v))
      ((S ×ˢ S).filter fun p => p.1 ≠ p.2 ∧ ¬Adjacent G p.1 p.2)
    have h6 := card_union_le ((S ×ˢ S).filter fun p => Adjacent G p.1 p.2) (S.image fun v => (v, v))
    have h7 := card_image_le (s := S) (f := fun v => (v, v))
    rw [card_product] at h4
    omega

/-- The inequality for an induced subgraph, multiplied by four and without binomial coefficients. -/
theorem induced_bound_four (G : Graph V E) (S : Finset V) (r : ℕ) (h : r + 1 < S.card) :
    ((r : ℤ) + 1) * r * (2 * (Fintype.card (Inside G S) : ℤ) - 2 * (r + 2) * S.card + (r + 3) * (r + 2)) ≤
      4 * independentOddCrossingNumber G := by
  have key := induced_bound G S (r + 1) h
  have hA : (2 : ℤ) * (((r + 1).choose 2 : ℕ) : ℤ) = (r + 1) * r := by
    have h2 : 2 * (r + 1).choose 2 = (r + 1) * r := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (r + 1) r]
      exact Nat.mul_div_cancel' (Nat.even_mul_succ_self r).two_dvd
    exact_mod_cast h2
  have hB : (2 : ℤ) * (((r + 1 + 2).choose 2 : ℕ) : ℤ) = (r + 3) * (r + 2) := by
    have h2 : 2 * (r + 3).choose 2 = (r + 3) * (r + 2) := by
      rw [Nat.choose_two_right, show r + 3 - 1 = r + 2 by omega, mul_comm (r + 3) (r + 2)]
      exact Nat.mul_div_cancel' (Nat.even_mul_succ_self (r + 2)).two_dvd
    exact_mod_cast h2
  push_cast at key
  rw [← hA, ← hB]
  linarith

/-- **Graphs with large chromatic number,** Albertson's conjecture for `c ≥ 18`. If every assignment of `c - 1` colors to the vertices gives the same color to both endpoints of
some edge, then the independent odd crossing number is at least the number from the conjecture of Harary and Hill for the complete graph with `c` vertices. The divisions and the
subtractions are the ones of natural numbers. -/
theorem albertson (G : Graph V E) (c : ℕ) (hc : 18 ≤ c)
    (hG : ∀ f : V → Fin (c - 1), ∃ e, f (G.src e) = f (G.dst e)) :
    c / 2 * ((c - 1) / 2) * ((c - 2) / 2) * ((c - 3) / 2) ≤ 4 * independentOddCrossingNumber G := by
  obtain ⟨S, hS, hmin⟩ : ∃ S, NotColorable G (c - 1) S ∧ ∀ v ∈ S, ¬NotColorable G (c - 1) (S.erase v) := by
    obtain ⟨S, hS, hm⟩ := exists_min_image (univ.filter fun S => NotColorable G (c - 1) S) card
      ⟨univ, mem_filter.mpr ⟨mem_univ _, fun f => by
        obtain ⟨e, he⟩ := hG f
        exact ⟨e, mem_univ _, mem_univ _, he⟩⟩⟩
    refine ⟨S, (mem_filter.mp hS).2, fun v hv h => ?_⟩
    have h1 := hm (S.erase v) (mem_filter.mpr ⟨mem_univ _, h⟩)
    have h2 := card_erase_lt_of_mem hv
    omega
  have hk : 0 < c - 1 := by omega
  have hdeg : ∀ v ∈ S, c - 1 ≤ (S.filter fun w => Adjacent G v w).card := fun v hv => le_degree hS (hmin v hv)
  have hcard : c - 1 + 0 < S.card := FreePairs.lt_card hk hS ⟨Fin.elim0, Fin.elim0, fun i => i.elim0,
    fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  obtain ⟨s, hs⟩ : ∃ s, S.card = c - 1 + 1 + s := ⟨S.card - c, by omega⟩
  obtain ⟨h1, h2⟩ := edges_lower hk hS hs hdeg
  have key := induced_bound_four G S
  set e : ℕ := Fintype.card (Inside G S) with he
  set x : ℕ := independentOddCrossingNumber G with hx
  have hs0 : (0 : ℤ) ≤ s := by positivity
  obtain ⟨j, hj | hj⟩ : ∃ j, c = 2 * j + 7 ∨ c = 2 * j + 8 := ⟨(c - 7) / 2, by omega⟩
  · -- `c = 2 h + 1` with `h = j + 3 ≥ 9`
    have hn : S.card = 2 * j + 7 + s := by omega
    have e1 : c / 2 = j + 3 := by omega
    have e2 : (c - 1) / 2 = j + 3 := by omega
    have e3 : (c - 2) / 2 = j + 2 := by omega
    have e4 : (c - 3) / 2 = j + 2 := by omega
    have e5 : c - 1 = 2 * j + 6 := by omega
    rw [hn] at h1 h2 key
    rw [e5] at h1
    rw [e1, e2, e3, e4]
    have hj6 : (6 : ℤ) ≤ j := by exact_mod_cast (show 6 ≤ j by omega)
    zify at h1 h2 ⊢
    rcases Nat.lt_or_ge (3 * s) (2 * j + 6) with h3 | h3
    · have h4 := key (j + 2) (by omega)
      have h3' : (0 : ℤ) ≤ 2 * j + 5 - 3 * s := by
        have : (3 : ℤ) * s < 2 * j + 6 := by exact_mod_cast h3
        linarith
      push_cast at h4
      have h5 := mul_nonneg hs0 h3'
      have h6 : (0 : ℤ) ≤ (j + 2 + 1) * (j + 2) := by positivity
      refine le_trans ?_ h4
      rw [show ((j : ℤ) + 3) * (j + 3) * (j + 2) * (j + 2) = (j + 2 + 1) * (j + 2) * ((j + 3) * (j + 2)) by ring]
      apply mul_le_mul_of_nonneg_left _ h6
      linarith
    · rcases Nat.lt_or_ge (2 * j + 6) (3 * s) with h3' | h3'
      · have h4 := key j (by omega)
        have hs7 : (7 : ℤ) ≤ s := by exact_mod_cast (show 7 ≤ s by omega)
        have h6 : (0 : ℤ) ≤ (j + 1) * j := by positivity
        refine le_trans ?_ h4
        have h5 : (4 : ℤ) * j + 28 + (j + 3) * (j + 2) ≤
            2 * (e : ℤ) - 2 * (j + 2) * ((2 * j + 7 + s : ℕ) : ℤ) + (j + 3) * (j + 2) := by
          push_cast; linarith
        refine le_trans ?_ (mul_le_mul_of_nonneg_left h5 h6)
        linarith [mul_nonneg (show (0 : ℤ) ≤ j by linarith) (show (0 : ℤ) ≤ j - 6 by linarith)]
      · obtain ⟨u, rfl⟩ : ∃ u, s = 2 * u + 6 := ⟨(s - 6) / 2, by omega⟩
        obtain rfl : j = 3 * u + 6 := by omega
        have h4 := key (3 * u + 6 + 1) (by omega)
        have hu : (0 : ℤ) ≤ u := by positivity
        have h6 : (0 : ℤ) ≤ (3 * u + 8) * (3 * u + 7) := by positivity
        push_cast at h1 h2 h4 ⊢
        have h5 : 9 * ((u : ℤ) + 3) ^ 2 + 5 * (u + 3) ≤
            2 * (e : ℤ) - 2 * (3 * u + 6 + 1 + 2) * (2 * (3 * u + 6) + 7 + (2 * u + 6)) +
              (3 * u + 6 + 1 + 3) * (3 * u + 6 + 1 + 2) := by linarith
        have h7 := mul_le_mul_of_nonneg_left h5 h6
        refine le_trans ?_ (le_trans h7 (le_of_eq_of_le (by ring) h4))
        have h8 : (0 : ℤ) ≤ u ^ 2 := by positivity
        have h9 : (0 : ℤ) ≤ u ^ 3 := by positivity
        linarith
  · -- `c = 2 h + 2` with `h = j + 3 ≥ 8`
    have hn : S.card = 2 * j + 8 + s := by omega
    have e1 : c / 2 = j + 4 := by omega
    have e2 : (c - 1) / 2 = j + 3 := by omega
    have e3 : (c - 2) / 2 = j + 3 := by omega
    have e4 : (c - 3) / 2 = j + 2 := by omega
    have e5 : c - 1 = 2 * j + 7 := by omega
    rw [hn] at h1 h2 key
    rw [e5] at h1
    rw [e1, e2, e3, e4]
    have hj5 : (5 : ℤ) ≤ j := by exact_mod_cast (show 5 ≤ j by omega)
    zify at h1 h2 ⊢
    rcases Nat.lt_or_ge (3 * s) (2 * j + 8) with h3 | h3
    · have h4 := key (j + 2) (by omega)
      have h3' : (0 : ℤ) ≤ 2 * j + 7 - 3 * s := by
        have : (3 : ℤ) * s < 2 * j + 8 := by exact_mod_cast h3
        linarith
      push_cast at h4
      have h5 := mul_nonneg hs0 h3'
      have h6 : (0 : ℤ) ≤ (j + 2 + 1) * (j + 2) := by positivity
      refine le_trans ?_ h4
      rw [show ((j : ℤ) + 4) * (j + 3) * (j + 3) * (j + 2) = (j + 2 + 1) * (j + 2) * ((j + 4) * (j + 3)) by ring]
      apply mul_le_mul_of_nonneg_left _ h6
      linarith
    · have h4 := key (j + 1) (by omega)
      have hs6 : (6 : ℤ) ≤ s := by exact_mod_cast (show 6 ≤ s by omega)
      have h6 : (0 : ℤ) ≤ (j + 1 + 1) * (j + 1) := by positivity
      push_cast at h4
      refine le_trans ?_ h4
      have h5 : (2 : ℤ) * j + 14 + (j + 4) * (j + 3) ≤
          2 * (e : ℤ) - 2 * (j + 1 + 2) * (2 * j + 8 + s) + (j + 1 + 3) * (j + 1 + 2) := by linarith
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h5 h6)
      have h7 := mul_nonneg (show (0 : ℤ) ≤ j + 2 by linarith) (show (0 : ℤ) ≤ 2 * (j : ℤ) - 10 by linarith)
      linarith

end OddCrossing
