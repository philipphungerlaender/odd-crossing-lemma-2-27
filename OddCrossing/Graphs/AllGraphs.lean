import OddCrossing.Graphs.Partitions

/-! The bounds for all graphs, from the main inequality for crossing matrices of bipartite graphs. -/

set_option linter.unusedSectionVars false

noncomputable section
open Finset Module OAI OAI.Paper170 OAI.Paper170Geometry
open scoped Classical BigOperators

namespace OddCrossing

section Error

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}

/-- The number of edges with the second endpoint `v`. -/
theorem sum_head (v : V) : (∑ g : E × Bool, if dB G g = v then (1 : ℝ) else 0) = degree G v := by
  rw [← card_fiber v, Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]
  push_cast
  apply Fintype.sum_equiv ((Equiv.refl E).prodCongr ⟨fun s => !s, fun s => !s, Bool.not_not, Bool.not_not⟩)
  rintro ⟨e, s⟩
  cases s <;> simp [dA, dB]

/-- A sum over the second endpoints. -/
theorem sum_over_heads (φ : V → ℝ) : ∑ f : E × Bool, φ (dB G f) = ∑ v, degree G v * φ v := by
  have h1 : ∀ f : E × Bool, φ (dB G f) = ∑ v, if dB G f = v then φ v else 0 := by intro f; simp
  rw [sum_congr rfl fun f _ => h1 f, sum_comm]
  apply sum_congr rfl; intro v _
  rw [← sum_head v, sum_mul]
  apply sum_congr rfl; intro f _
  split_ifs <;> ring

theorem sum_outer (U : Finset V) : (∑ f : E × Bool, if dB G f ∉ U then pr U (dA G f) else 0) = outerCard G U := by
  rw [Fintype.sum_prod_type, sum_congr rfl fun e _ => sum_bool_outer U e]
  unfold outerCard
  rw [card_filter]; push_cast; rfl

theorem adjSum_nonneg (U : Finset V) : 0 ≤ adjSum G U := by
  unfold adjSum
  refine sum_nonneg fun f _ => sum_nonneg fun g _ => ?_
  split_ifs
  · have h1 := pr_nonneg U (dA G f)
    have h2 := pr_nonneg U (dA G g)
    positivity
  · exact le_rfl

/-- The error term if all degrees outside `U` are at most `Δ`. -/
theorem adjSum_le (U : Finset V) {Δ : ℝ} (hΔ : ∀ x, x ∉ U → (degree G x : ℝ) ≤ Δ) :
    adjSum G U ≤ Δ * outerCard G U / 2 := by
  have h1 : adjSum G U ≤ ∑ f : E × Bool, (if dB G f ∉ U then pr U (dA G f) else 0) / 2 * Δ := by
    unfold adjSum
    apply sum_le_sum; intro f _
    by_cases hf : dB G f ∈ U
    · simp [hf]
    · simp only [hf, not_false_iff, and_true, ite_true]
      have h2 := pr_nonneg U (dA G f)
      calc _ ≤ ∑ g : E × Bool, pr U (dA G f) / 2 * (if dB G g = dB G f then 1 else 0) := by
            apply sum_le_sum; intro g _
            by_cases h3 : dB G g = dB G f
            · rw [ite_eq_left h3, mul_one]
              split_ifs
              · have h4 := pr_le_one U (dA G g)
                nlinarith
              · positivity
            · have h4 : ¬(dA G f ≠ dA G g ∧ dB G f = dB G g) := fun h => h3 h.2.symm
              rw [ite_eq_right h4, ite_eq_right h3, mul_zero]
        _ = pr U (dA G f) / 2 * degree G (dB G f) := by rw [← mul_sum, sum_head]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hΔ _ hf) (by positivity)
  refine h1.trans (le_of_eq ?_)
  rw [← sum_mul, ← Finset.sum_div, sum_outer]; ring

/-- The error term for `U = ∅`. -/
theorem adjSum_empty : adjSum G ∅ = 1 / 8 * ∑ v, (degree G v : ℝ) * ((degree G v : ℝ) - 1) := by
  unfold adjSum
  have h1 : ∀ f : E × Bool, (∑ g : E × Bool, if (dA G f ≠ dA G g ∧ dB G f = dB G g) ∧ dB G f ∉ (∅ : Finset V) then
      pr ∅ (dA G f) * pr ∅ (dA G g) / 2 else 0) = 1 / 8 * ((degree G (dB G f) : ℝ) - 1) := by
    intro f
    have h2 : ∀ g : E × Bool, (if (dA G f ≠ dA G g ∧ dB G f = dB G g) ∧ dB G f ∉ (∅ : Finset V) then
        pr ∅ (dA G f) * pr ∅ (dA G g) / 2 else 0) =
        1 / 8 * ((if dB G g = dB G f then (1 : ℝ) else 0) - if g = f then 1 else 0) := by
      intro g
      unfold pr
      by_cases h3 : g = f
      · subst h3; simp
      · by_cases h4 : dB G g = dB G f
        · have h5 : dA G f ≠ dA G g := fun h => h3 (double_injective _ _ h.symm h4)
          simp [h3, h4, h5]; norm_num
        · have h5 : ¬dB G f = dB G g := fun h => h4 h.symm
          simp [h3, h4, h5]
    rw [sum_congr rfl fun g _ => h2 g, ← mul_sum, sum_sub_distrib, sum_head]
    simp
  rw [sum_congr rfl fun f _ => h1 f, ← mul_sum, sum_over_heads fun v => (degree G v : ℝ) - 1]

/-- The inequality for a random partition with the best parameters. -/
theorem partition_bound_best {γ : ℕ} (hγ : γ ≤ 2) {J : E → E → ZMod 2} (hJ : IsCrossingMatrix G γ J) (U : Finset V) {n u e : ℝ}
    (hn : n = Fintype.card V) (hu : u = #U) (he : e = outerCard G U) (hU : u < n) :
    2 * e ^ 3 / (27 * (n ^ 2 - u ^ 2)) - 2 * e ^ 2 / (9 * (n + u)) ≤ (outerOdd G J U : ℝ) / 2 + adjSum G U := by
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have he0 : 0 ≤ e := by rw [he]; positivity
  have h1 : 0 < n - u := by linarith
  have h2 : 0 < n + u := by linarith
  have h3 : n ^ 2 - u ^ 2 = (n - u) * (n + u) := by ring
  have h4 : 2 * e ^ 3 / (27 * (n ^ 2 - u ^ 2)) - 2 * e ^ 2 / (9 * (n + u)) =
      2 * e ^ 2 * (e - 3 * (n - u)) / (27 * ((n - u) * (n + u))) := by
    rw [h3]; field_simp; ring
  have h0 : 0 ≤ (outerOdd G J U : ℝ) / 2 + adjSum G U := add_nonneg (by positivity) (adjSum_nonneg U)
  by_cases h5 : e < 3 / 2 * (n - u)
  · refine le_trans ?_ h0
    rw [h4]
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity); linarith
  · push Not at h5
    have he1 : 0 < e := by nlinarith
    have h6 := partition_bound (G := G) hγ hJ U (r := e / (3 * (n + u))) (t := e / (3 * (n - u))) (by positivity) (by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith)
    rw [← hn, ← hu, ← he] at h6
    refine le_trans (le_of_eq ?_) h6
    rw [h4]
    field_simp
    ring

end Error

section Sub

variable {V E : Type} [Fintype V] [Fintype E]

/-- The graph with the vertices in `U` and all edges between them. -/
def sub (G : Graph V E) (U : Finset V) : Graph {v // v ∈ U} {e // G.src e ∈ U ∧ G.dst e ∈ U} where
  src e := ⟨G.src e.val, e.property.1⟩
  dst e := ⟨G.dst e.val, e.property.2⟩
  loopless e h := G.loopless e.val (congrArg Subtype.val h)
  simple e f h := Subtype.ext (G.simple e.val f.val (h.imp
    (fun h' => ⟨congrArg Subtype.val h'.1, congrArg Subtype.val h'.2⟩)
    fun h' => ⟨congrArg Subtype.val h'.1, congrArg Subtype.val h'.2⟩))

omit [Fintype V] [Fintype E] in
theorem sub_independent {G : Graph V E} {U : Finset V} (e f : {e // G.src e ∈ U ∧ G.dst e ∈ U}) :
    Independent (sub G U) e f ↔ Independent G e.val f.val := by
  simp only [Independent, sub, ne_eq, Subtype.mk.injEq]

omit [Fintype V] [Fintype E] in
/-- The restriction of a crossing matrix to the edges inside `U`. -/
theorem IsCrossingMatrix.sub {γ : ℕ} {G : Graph V E} {J : E → E → ZMod 2} (hJ : IsCrossingMatrix G γ J) (U : Finset V) :
    IsCrossingMatrix (sub G U) γ fun e f => J e.val f.val := by
  obtain ⟨ρ, ρ', y, z, hform⟩ := hJ.form
  exact ⟨⟨fun v e => ρ v.val e.val, fun v e => ρ' v.val e.val, fun i e => y i e.val, fun i e => z i e.val, fun e f => hform _ _⟩,
    fun e f h1 h2 => hJ.adjacent _ _ (fun h => h1 (Subtype.ext h)) fun h => h2 ((sub_independent _ _).mpr h)⟩

/-- The pairs inside `U` and the pairs without an edge inside `U` are different. -/
theorem oddEntries_sub (G : Graph V E) (J : E → E → ZMod 2) (U : Finset V) :
    outerOdd G J U + oddEntries (sub G U) (fun e f => J e.val f.val) ≤ oddEntries G J := by
  have h1 : oddEntries (sub G U) (fun e f => J e.val f.val) =
      #(({ef : {e // G.src e ∈ U ∧ G.dst e ∈ U} × {e // G.src e ∈ U ∧ G.dst e ∈ U} |
        Independent (sub G U) ef.1 ef.2 ∧ J ef.1.val ef.2.val = 1} : Finset _).image fun ef => (ef.1.val, ef.2.val)) := by
    rw [oddEntries_eq_card, card_image_of_injective]
    intro x y h
    have h2 := Prod.mk.inj h
    exact Prod.ext (Subtype.ext h2.1) (Subtype.ext h2.2)
  rw [h1, oddEntries_eq_card G]
  unfold outerOdd
  rw [← card_union_of_disjoint]
  · apply card_le_card
    intro x hx
    rw [mem_union, mem_filter, mem_image] at hx
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rcases hx with hx | ⟨y, hy, rfl⟩
    · exact hx.2.1
    · rw [mem_filter] at hy
      exact ⟨(sub_independent _ _).mp hy.2.1, hy.2.2⟩
  · rw [disjoint_left]
    intro x hx hx'
    rw [mem_filter] at hx
    rw [mem_image] at hx'
    obtain ⟨y, _, rfl⟩ := hx'
    exact hx.2.2.1 y.1.property

theorem card_sub (G : Graph V E) (U : Finset V) :
    outerCard G U + Fintype.card {e // G.src e ∈ U ∧ G.dst e ∈ U} = Fintype.card E := by
  unfold outerCard Outer
  rw [Fintype.card_subtype, card_filter, card_filter, ← sum_add_distrib, ← card_univ, card_eq_sum_ones]
  apply sum_congr rfl; intro e _
  by_cases h : G.src e ∈ U ∧ G.dst e ∈ U <;> simp [h]

end Sub

/-- A polynomial inequality. -/
theorem cubic_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ x ^ 3 / 2 - x ^ 2 / 2 - 3 * x + 21 / 5 := by
  have h1 : 0 ≤ (x - 1787 / 1000) ^ 2 * (x + 2574 / 1000) := by positivity
  nlinarith

/-- The estimate for the edges inside `U`. -/
theorem inner_estimate {s u y : ℝ} (hs : 16 < s) (hu : 0 < u) (hy : 0 < y) :
    -(2 / 27 * (21 / 5) * s ^ 6 * u) + 2 / 27 * (3 * s ^ 4 * y) ≤ 2 / 27 * (y ^ 3 / u ^ 2) * (1 - 16 * √(u / y)) := by
  have hs0 : 0 < s := by linarith
  obtain ⟨x, hx⟩ : ∃ x, x = y / (s ^ 2 * u) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hyx : y = x * (s ^ 2 * u) := by rw [hx]; field_simp
  have h14 : (1 - 256 * (u / y)) / 2 ≤ 1 - 16 * √(u / y) := by
    have h15 : √(u / y) ^ 2 = u / y := Real.sq_sqrt (by positivity)
    nlinarith [sq_nonneg (1 - 16 * √(u / y))]
  have h15 : 0 ≤ 2 / 27 * (y ^ 3 / u ^ 2) := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h14 h15)
  have h16 : 2 / 27 * (y ^ 3 / u ^ 2) * ((1 - 256 * (u / y)) / 2) = (y ^ 3 / u ^ 2 - 256 * (y ^ 2 / u)) / 27 := by
    field_simp
  have h17 : y ^ 3 / u ^ 2 = x ^ 3 * (s ^ 6 * u) := by rw [hyx]; field_simp
  have h18 : y ^ 2 / u = x ^ 2 * (s ^ 4 * u) := by rw [hyx]; field_simp
  have h19 : (256 : ℝ) ≤ s ^ 2 := by nlinarith
  have h20 : 256 * (x ^ 2 * (s ^ 4 * u)) ≤ s ^ 2 * (x ^ 2 * (s ^ 4 * u)) := mul_le_mul_of_nonneg_right h19 (by positivity)
  have h21 := mul_nonneg (by positivity : (0 : ℝ) ≤ 2 / 27 * (s ^ 6 * u)) (cubic_nonneg hx0)
  rw [h16, h17, h18, hyx]
  have h22 : s ^ 2 * (x ^ 2 * (s ^ 4 * u)) = x ^ 2 * (s ^ 6 * u) := by ring
  have h23 : 2 / 27 * (3 * s ^ 4 * (x * (s ^ 2 * u))) = 2 / 9 * x * (s ^ 6 * u) := by ring
  rw [h22] at h20
  rw [h23]
  have h24 : -(2 / 27 * (21 / 5) * s ^ 6 * u) = -(2 / 27 * (21 / 5) * (s ^ 6 * u)) := by ring
  rw [h24]
  generalize s ^ 6 * u = z at *
  nlinarith

/-- The estimates for the other terms. -/
theorem outer_estimate {s n u c y W W₁ W₂ A : ℝ} (hs : 16 < s) (hn : 0 < n) (hu : 0 ≤ u) (hus : u * s ≤ 2 * n)
    (hc : 0 ≤ c) (hy : 0 ≤ y) (hcy : c + y = s ^ 2 * n)
    (h1 : 2 * c ^ 3 / (27 * (n ^ 2 - u ^ 2)) - 2 * c ^ 2 / (9 * (n + u)) ≤ W₁ / 2 + A) (h2 : A ≤ s ^ 3 * c / 2)
    (h3 : -(2 / 27 * (21 / 5) * s ^ 6 * u) + 2 / 27 * (3 * s ^ 4 * y) ≤ W₂ / 2) (h4 : W₁ + W₂ ≤ W) :
    2 / 27 * (s ^ 6 * n) - 32 / 27 * (s ^ 5 * n) ≤ W / 2 := by
  have hs0 : 0 < s := by linarith
  have hun : u < n := by nlinarith
  have e1 : 2 / 27 * (s ^ 6 * n - 3 * s ^ 4 * y) ≤ 2 * c ^ 3 / (27 * (n ^ 2 - u ^ 2)) := by
    have h5 : 0 < n ^ 2 - u ^ 2 := by nlinarith
    have h6 : 2 * c ^ 3 / (27 * n ^ 2) ≤ 2 * c ^ 3 / (27 * (n ^ 2 - u ^ 2)) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      nlinarith [sq_nonneg u]
    refine le_trans ?_ h6
    have h7 : (s ^ 2 * n) ^ 3 - 3 * (s ^ 2 * n) ^ 2 * y ≤ c ^ 3 := by
      have h8 : c ^ 3 - ((c + y) ^ 3 - 3 * (c + y) ^ 2 * y) = y ^ 2 * (3 * c + 2 * y) := by ring
      have h9 : 0 ≤ y ^ 2 * (3 * c + 2 * y) := by positivity
      rw [← hcy]; linarith
    have h8 : 2 / 27 * (s ^ 6 * n - 3 * s ^ 4 * y) = 2 * ((s ^ 2 * n) ^ 3 - 3 * (s ^ 2 * n) ^ 2 * y) / (27 * n ^ 2) := by
      field_simp
    rw [h8]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  have e2 : 2 * c ^ 2 / (9 * (n + u)) ≤ 2 / 9 * (s ^ 4 * n) := by
    rw [div_le_iff₀ (by positivity)]
    have h6 : c ^ 2 ≤ (s ^ 2 * n) ^ 2 := pow_le_pow_left₀ hc (by linarith) 2
    have h7 : (0 : ℝ) ≤ s ^ 4 * n * u := by positivity
    have h8 : 2 / 9 * (s ^ 4 * n) * (9 * (n + u)) = 2 * (s ^ 2 * n) ^ 2 + 2 * (s ^ 4 * n * u) := by ring
    rw [h8]; linarith
  have e3 : s ^ 3 * c ≤ s ^ 5 * n := by
    have h7 : s ^ 3 * c ≤ s ^ 3 * (s ^ 2 * n) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h8 : s ^ 3 * (s ^ 2 * n) = s ^ 5 * n := by ring
    linarith
  have e4 : s ^ 6 * u ≤ 2 * (s ^ 5 * n) := by
    have h11 := mul_le_mul_of_nonneg_left hus (by positivity : (0 : ℝ) ≤ s ^ 5)
    have h12 : s ^ 5 * (u * s) = s ^ 6 * u := by ring
    have h13 : s ^ 5 * (2 * n) = 2 * (s ^ 5 * n) := by ring
    linarith
  have e5 : 16 * (s ^ 4 * n) ≤ s ^ 5 * n := by
    have h12 := mul_le_mul_of_nonneg_right hs.le (by positivity : (0 : ℝ) ≤ s ^ 4 * n)
    have h13 : s * (s ^ 4 * n) = s ^ 5 * n := by ring
    linarith
  have e6 : 0 ≤ s ^ 5 * n := by positivity
  linarith

/-- The crossing lemma for the matrix of a graph. -/
theorem explicit_aux {γ : ℕ} (hγ : γ ≤ 2) : ∀ (N : ℕ) (V E : Type) [Fintype V] [Fintype E] (G : Graph V E)
    (J : E → E → ZMod 2), IsCrossingMatrix G γ J → Fintype.card V = N →
    ∀ n e : ℝ, n = Fintype.card V → e = Fintype.card E → 0 < n → 0 < e →
      2 / 27 * (e ^ 3 / n ^ 2) * (1 - 16 * √(n / e)) ≤ (oddEntries G J : ℝ) / 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro V E _ _ G J hJ hN n e hn he hn0 he0
    -- `s ^ 2 = e / n`
    obtain ⟨s, hs⟩ : ∃ s, s = √(e / n) := ⟨_, rfl⟩
    have hs0 : 0 < s := by rw [hs]; exact Real.sqrt_pos.mpr (by positivity)
    have hs2 : s ^ 2 = e / n := by rw [hs]; exact Real.sq_sqrt (by positivity)
    have hes : e = s ^ 2 * n := by rw [hs2]; field_simp
    have hroot : √(n / e) = 1 / s := by
      have h1 : n / e = (1 / s) ^ 2 := by rw [hes]; field_simp
      rw [h1, Real.sqrt_sq (by positivity)]
    have hB : e ^ 3 / n ^ 2 = s ^ 6 * n := by rw [hes]; field_simp
    rw [hroot, hB]
    have h0 : (0 : ℝ) ≤ oddEntries G J := by positivity
    by_cases hs16 : s ≤ 16
    · have h1 : 1 - 16 * (1 / s) ≤ 0 := by
        rw [sub_nonpos, ← mul_div_assoc, mul_one, le_div_iff₀ hs0]; linarith
      have h2 : 2 / 27 * (s ^ 6 * n) * (1 - 16 * (1 / s)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h1
      linarith
    push Not at hs16
    have hgoal : 2 / 27 * (s ^ 6 * n) * (1 - 16 * (1 / s)) = 2 / 27 * (s ^ 6 * n) - 32 / 27 * (s ^ 5 * n) := by
      field_simp; ring
    rw [hgoal]
    -- the vertices of large degree
    obtain ⟨U, hU⟩ : ∃ U : Finset V, U = univ.filter fun v => s ^ 3 < (degree G v : ℝ) := ⟨_, rfl⟩
    have h1 : (#U : ℝ) * s ^ 3 ≤ 2 * e := by
      have h2 : (∑ v, (degree G v : ℝ)) = 2 * e := by rw [he]; exact_mod_cast sum_degree G
      rw [← h2]
      calc (#U : ℝ) * s ^ 3 = ∑ _v ∈ U, s ^ 3 := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ U, (degree G v : ℝ) := sum_le_sum fun v hv => by rw [hU] at hv; exact (mem_filter.mp hv).2.le
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ U) fun v _ _ => by positivity
    have hus : (#U : ℝ) * s ≤ 2 * n := by
      rw [hes] at h1
      have h2 : ((#U : ℝ) * s) * s ^ 2 ≤ (2 * n) * s ^ 2 := by linarith
      exact le_of_mul_le_mul_right h2 (by positivity)
    have hu0 : (0 : ℝ) ≤ #U := Nat.cast_nonneg _
    have hun : (#U : ℝ) < n := by
      have h5 := mul_le_mul_of_nonneg_left hs16.le hu0
      linarith only [h5, hus, hn0]
    have h3 := adjSum_le (G := G) U (Δ := s ^ 3) fun x hx => by
      by_contra h4; push Not at h4; exact hx (by rw [hU]; exact mem_filter.mpr ⟨mem_univ x, h4⟩)
    refine outer_estimate (W₁ := (outerOdd G J U : ℝ))
      (W₂ := (oddEntries (sub G U) (fun e f => J e.val f.val) : ℝ)) hs16 hn0 hu0 hus (by positivity)
      (by positivity : (0 : ℝ) ≤ Fintype.card {e // G.src e ∈ U ∧ G.dst e ∈ U}) (by
        rw [← hes, he]; exact_mod_cast card_sub G U) (partition_bound_best hγ hJ U hn rfl rfl hun) h3 ?_
      (by exact_mod_cast oddEntries_sub G J U)
    -- the edges inside `U`
    rcases Nat.eq_zero_or_pos (Fintype.card {e // G.src e ∈ U ∧ G.dst e ∈ U}) with h10 | h10
    · rw [h10]
      have h11 : (0 : ℝ) ≤ oddEntries (sub G U) (fun e f => J e.val f.val) := by positivity
      have h12 : 0 ≤ 2 / 27 * (21 / 5) * s ^ 6 * (#U : ℝ) := mul_nonneg (by positivity) hu0
      push_cast
      linarith
    · have h11 : 0 < #U := by
        obtain ⟨e₁⟩ := Fintype.card_pos_iff.mp h10
        exact card_pos.mpr ⟨_, e₁.property.1⟩
      have h12 : Fintype.card {v // v ∈ U} < N := by
        rw [Fintype.card_coe, ← hN]
        rw [hn] at hun
        exact_mod_cast hun
      have h13 := ih _ h12 {v // v ∈ U} {e // G.src e ∈ U ∧ G.dst e ∈ U} (sub G U) (fun e f => J e.val f.val)
        (hJ.sub U) rfl (#U : ℝ)
        (Fintype.card {e // G.src e ∈ U ∧ G.dst e ∈ U} : ℝ) (by rw [Fintype.card_coe]) rfl (by exact_mod_cast h11)
        (by exact_mod_cast h10)
      exact (inner_estimate hs16 (by exact_mod_cast h11) (by exact_mod_cast h10)).trans h13

section Final

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} {γ : ℕ} {J : E → E → ZMod 2} {n e : ℝ}

theorem outerOdd_empty (G : Graph V E) (J : E → E → ZMod 2) : outerOdd G J ∅ = oddEntries G J := by
  rw [oddEntries_eq_card]; unfold outerOdd Outer; congr 1; ext ef; simp

theorem outerCard_empty (G : Graph V E) : outerCard G ∅ = Fintype.card E := by unfold outerCard Outer; simp

/-- **The crossing lemma for all graphs with an explicit error term.** -/
theorem graph_explicit_bound (hγ : γ ≤ 2) (hJ : IsCrossingMatrix G γ J) (hn : n = Fintype.card V) (he : e = Fintype.card E) :
    2 / 27 * (e ^ 3 / n ^ 2) * (1 - 16 * √(n / e)) ≤ (oddEntries G J : ℝ) / 2 := by
  have h0 : (0 : ℝ) ≤ (oddEntries G J : ℝ) / 2 := by positivity
  rcases (by rw [hn]; positivity : 0 ≤ n).eq_or_lt with hn0 | hn0
  · rw [← hn0]; simpa using h0
  rcases (by rw [he]; positivity : 0 ≤ e).eq_or_lt with he0 | he0
  · rw [← he0]; simpa using h0
  exact explicit_aux hγ _ V E G J hJ rfl n e hn he hn0 he0

/-- Every constant below `2 / 27` is possible. -/
theorem graph_constant_bound (hγ : γ ≤ 2) {k : ℝ} (hk : k < 2 / 27) :
    ∃ C : ℝ, ∀ (V E : Type) [Fintype V] [Fintype E] (G : Graph V E) (J : E → E → ZMod 2) (n e : ℝ), IsCrossingMatrix G γ J →
      n = Fintype.card V → e = Fintype.card E → C * n ≤ e → k * (e ^ 3 / n ^ 2) ≤ (oddEntries G J : ℝ) / 2 := by
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = 1 - 27 / 2 * k := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  refine ⟨(16 / δ) ^ 2, fun V E _ _ G J n e hJ hn he hC => (le_trans ?_ (graph_explicit_bound hγ hJ hn he))⟩
  have hn0 : 0 ≤ n := by rw [hn]; exact Nat.cast_nonneg _
  have he0 : 0 ≤ e := by rw [he]; exact Nat.cast_nonneg _
  have h1 : √(n / e) ≤ δ / 16 := by
    rw [Real.sqrt_le_left (by positivity)]
    rcases he0.eq_or_lt with h2 | h2
    · rw [← h2, div_zero]; positivity
    · rw [div_le_iff₀ h2]
      have h3 : (δ / 16) ^ 2 * ((16 / δ) ^ 2 * n) ≤ (δ / 16) ^ 2 * e := mul_le_mul_of_nonneg_left hC (by positivity)
      have h4 : (δ / 16) ^ 2 * ((16 / δ) ^ 2 * n) = n := by field_simp
      linarith
  have h2 : k ≤ 2 / 27 * (1 - 16 * √(n / e)) := by rw [hδ] at h1; linarith
  calc k * (e ^ 3 / n ^ 2) ≤ 2 / 27 * (1 - 16 * √(n / e)) * (e ^ 3 / n ^ 2) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by ring

/-- The bound in terms of the degrees. -/
theorem graph_degree_bound (hγ : γ ≤ 2) (hJ : IsCrossingMatrix G γ J) (hn : n = Fintype.card V) (he : e = Fintype.card E) :
    2 * e ^ 3 / (27 * n ^ 2) - 2 * e ^ 2 / (9 * n) - 1 / 8 * ∑ v, (degree G v : ℝ) * ((degree G v : ℝ) - 1) ≤
      (oddEntries G J : ℝ) / 2 := by
  have h0 : (0 : ℝ) ≤ (oddEntries G J : ℝ) / 2 := by positivity
  have h3 : 0 ≤ 1 / 8 * ∑ v, (degree G v : ℝ) * ((degree G v : ℝ) - 1) := by
    rw [← adjSum_empty]; exact adjSum_nonneg ∅
  rcases (by rw [hn]; positivity : 0 ≤ n).eq_or_lt with hn0 | hn0
  · rw [← hn0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, div_zero]; linarith
  have h1 := partition_bound_best (G := G) hγ hJ ∅ (n := n) (u := 0) (e := e) hn (by simp) (by rw [he, outerCard_empty]) hn0
  rw [outerOdd_empty, adjSum_empty] at h1
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, add_zero] at h1
  linarith

/-- **The bound for all graphs with a free parameter `s`,** for every genus. -/
theorem graph_parameter_bound (hJ : IsCrossingMatrix G γ J) {s : ℝ} (hn : n = Fintype.card V) (he : e = Fintype.card E) (hs : 1 ≤ s)
    (hsn : s ≤ (n - 1) / 2) :
    2 * s ^ 2 * (e - 2 * s * n + (2 - γ) * s ^ 2) - s * (e - s * n) - 1 / 8 * ∑ v, (degree G v : ℝ) * (degree G v - 1) ≤
      (oddEntries G J : ℝ) / 2 := by
  have h1 := partition_bound_parameter (G := G) hJ hs (by rw [← hn]; linarith)
  rw [outerOdd_empty, adjSum_empty, outerCard_empty, ← he, ← hn] at h1
  linarith

/-- The degree of a vertex is smaller than the number of the vertices. -/
theorem degree_lt_card (G : Graph V E) (v : V) : degree G v < Fintype.card V := by
  rw [← card_fiber, Nat.card_eq_fintype_card]
  refine Fintype.card_lt_of_injective_of_notMem (fun f : {f // dA G f = v} => dB G f.val)
    (fun f g h => Subtype.ext (double_injective _ _ (f.property.trans g.property.symm) h)) (b := v) ?_
  rintro ⟨f, hf⟩
  exact dA_ne_dB f.val (f.property.trans hf.symm)

/-- **The bound in terms of the degrees for every genus** and all graphs with at least `3 * n` edges. For a fixed genus the additional factor tends to
one if `e / n ^ 2` tends to zero. -/
theorem graph_degree_bound_genus (hJ : IsCrossingMatrix G γ J) (hn : n = Fintype.card V) (he : e = Fintype.card E) (h : 3 * n ≤ e) :
    2 * e ^ 3 / (27 * n ^ 2) * (1 + (2 - γ) * e / (3 * n ^ 2)) - 2 * e ^ 2 / (9 * n) -
      1 / 8 * ∑ v, (degree G v : ℝ) * (degree G v - 1) ≤ (oddEntries G J : ℝ) / 2 := by
  rcases (by rw [hn]; exact Nat.cast_nonneg _ : 0 ≤ n).eq_or_lt with h0 | h0
  · have h1 : IsEmpty V := by
      rw [← h0] at hn
      exact Fintype.card_eq_zero_iff.mp (by exact_mod_cast hn.symm)
    rw [← h0]
    simp
    positivity
  · -- the number of edges is at most `n * (n - 1) / 2`
    have h1 : 2 * e ≤ n * (n - 1) := by
      have h3 : (∑ v, (degree G v : ℝ)) = 2 * e := by rw [he]; exact_mod_cast sum_degree G
      rw [← h3]
      calc ∑ v, (degree G v : ℝ) ≤ ∑ _v : V, (n - 1) := sum_le_sum fun v _ => by
            have h4 := degree_lt_card G v
            have h5 : (degree G v : ℝ) + 1 ≤ n := by rw [hn]; exact_mod_cast h4
            linarith
        _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul, ← hn]
    have h2 := graph_parameter_bound hJ (s := e / (3 * n)) hn he (by rw [le_div_iff₀ (by positivity)]; linarith)
      (by rw [div_le_iff₀ (by positivity)]; nlinarith)
    refine le_trans (le_of_eq ?_) h2
    field_simp
    ring

/-- Regular graphs. -/
theorem graph_regular_bound (hγ : γ ≤ 2) (hJ : IsCrossingMatrix G γ J) (d : ℕ) (hd : ∀ v, degree G v = d) (hn : n = Fintype.card V)
    (he : e = Fintype.card E) : 2 / 27 * (e ^ 3 / n ^ 2) * (1 - 39 / 4 * (n / e)) ≤ (oddEntries G J : ℝ) / 2 := by
  have h0 : (0 : ℝ) ≤ (oddEntries G J : ℝ) / 2 := by positivity
  rcases (by rw [hn]; positivity : 0 ≤ n).eq_or_lt with hn0 | hn0
  · rw [← hn0]; simpa using h0
  rcases (by rw [he]; positivity : 0 ≤ e).eq_or_lt with he0 | he0
  · rw [← he0]; simpa using h0
  have h1 := graph_degree_bound hγ hJ hn he
  have h2 : n * d = 2 * e := by
    have h3 := sum_degree G
    rw [sum_congr rfl fun v _ => hd v, sum_const, card_univ, smul_eq_mul] at h3
    rw [hn, he]; exact_mod_cast h3
  have h3 : ∑ v, (degree G v : ℝ) * ((degree G v : ℝ) - 1) = n * d * (d - 1) := by
    rw [sum_congr rfl fun v _ => by rw [hd v], sum_const, card_univ, nsmul_eq_mul, hn]; ring
  have h4 : (d : ℝ) = 2 * e / n := by field_simp; linarith
  rw [h3, h2, h4] at h1
  refine le_trans ?_ h1
  have h5 : 2 * e ^ 3 / (27 * n ^ 2) - 2 * e ^ 2 / (9 * n) - 1 / 8 * (2 * e * (2 * e / n - 1)) =
      2 / 27 * (e ^ 3 / n ^ 2) * (1 - 39 / 4 * (n / e)) + e / 4 := by field_simp; ring
  rw [h5]; linarith

end Final

end OddCrossing
