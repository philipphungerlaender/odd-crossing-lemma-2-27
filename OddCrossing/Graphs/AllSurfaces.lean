import OddCrossing.Graphs.AllGraphs

/-! **The constant `2 / 27` for every closed surface.** For a genus `γ ≥ 3` the main inequality has an additional negative term. For graphs with
`C * n ≤ e ≤ δ * n ^ 2` it is small. The vertices of very large degree need a separate argument: if there are many edges between them, then the graph
with these vertices has a much larger density, and a crossing lemma with a small constant is sufficient. -/

set_option linter.unusedSectionVars false

noncomputable section
open Finset Module OAI OAI.Paper170 OAI.Paper170Geometry
open scoped Classical BigOperators

namespace OddCrossing

section High

variable {A B E : Type} {a : E → A} {b : E → B} {J : E → E → ZMod 2} [Fintype A] [Fintype B] [Fintype E]

/-- The inequality for a bipartite graph and a genus `γ ≥ 2`, for all real numbers `r > 0`. -/
theorem real_bound_high {γ : ℕ} (hγ : 2 ≤ γ) (hinj : ∀ f g, a f = a g → b f = b g → f = g) (hJ : BipartiteCrossingMatrix γ a b J) {r t : ℝ}
    (hr : 0 < r) (ht : 1 / 2 ≤ t) :
    2 * (2 * t - 1) * r * (Fintype.card E - r * Fintype.card A) - 4 * t ^ 2 * r * (Fintype.card B + (γ / 2 - 1) * r) ≤
      2 * oddCard a b J + adjCard a b := by
  have hA : (0 : ℝ) ≤ Fintype.card A := Nat.cast_nonneg _
  have h0 : (0 : ℝ) ≤ γ / 2 - 1 := by
    have h4 : (2 : ℝ) ≤ γ := by exact_mod_cast hγ
    linarith
  rcases le_or_gt r (Fintype.card B) with hrB | hrB
  · have h1 := real_bound hinj hJ hr hrB ht
    have h2 : (Fintype.card B : ℝ) + (γ / 2 - 1) * r = Fintype.card B - (1 - γ / 2) * r := by ring
    rw [h2]; exact h1
  · have h1 := card_edges_le_mul hinj
    have h3 : (Fintype.card E : ℝ) - r * Fintype.card A ≤ 0 := by
      have h4 := mul_le_mul_of_nonneg_left hrB.le hA
      linarith
    have h4 : 2 * (2 * t - 1) * r * (Fintype.card E - r * Fintype.card A) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) hr.le) h3
    have h5 : 0 ≤ 4 * t ^ 2 * r * (Fintype.card B + (γ / 2 - 1) * r) :=
      mul_nonneg (by positivity) (add_nonneg (Nat.cast_nonneg _) (mul_nonneg h0 hr.le))
    have h6 : (0 : ℝ) ≤ 2 * oddCard a b J + adjCard a b := by positivity
    linarith

end High

section Partition

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}

/-- The inequality for a random partition for a genus `γ ≥ 2`. -/
theorem partition_bound_high {γ : ℕ} (hγ : 2 ≤ γ) {J : E → E → ZMod 2} (hJ : IsCrossingMatrix G γ J) (U : Finset V) {r t : ℝ} (hr : 0 < r)
    (ht : 1 / 2 ≤ t) :
    (2 * t - 1) * r * (outerCard G U - r * (Fintype.card V + #U)) - 2 * t ^ 2 * r * (Fintype.card V - #U) -
      2 * (γ - 2) * (r ^ 2 * t ^ 2) ≤ (outerOdd G J U : ℝ) / 2 + adjSum G U := by
  have key : ∀ S : Finset V, 2 * (2 * t - 1) * r * (∑ f : E × Bool, if Out G S f then (1 : ℝ) else 0) +
      (-(2 * (2 * t - 1) * r * r) + 4 * t ^ 2 * r) * #S + -(4 * t ^ 2 * r * (Fintype.card V + (γ / 2 - 1) * r)) ≤
      2 * (∑ f : E × Bool, ∑ g : E × Bool, if (Out G S f ∧ Out G S g) ∧ Independent G f.1 g.1 ∧
        J f.1 g.1 = 1 then (1 : ℝ) else 0) +
      ∑ f : E × Bool, ∑ g : E × Bool, if (Out G S f ∧ Out G S g) ∧ dA G f ≠ dA G g ∧ dB G f = dB G g then (1 : ℝ) else 0 := by
    intro S
    have h1 := real_bound_high hγ (a := outA (G := G) S) (b := outB (G := G) S)
      (J := fun f g => J f.val.1 g.val.1) (r := r) (t := t)
      (fun f g h1 h2 => Subtype.ext (double_injective f.val g.val (congrArg Subtype.val h1) (congrArg Subtype.val h2)))
      (crossingMatrix_of_ends (out_ends S) Subtype.val_injective Subtype.val_injective
        (fun i j h' => j.property (h' ▸ i.property)) (out_edge_injective S) hJ) hr ht
    rw [card_out, card_second, oddCard_out, adjCard_out, card_mem] at h1
    linarith
  have h1 := mean_mono U key
  simp only [mean_add, mean_mul, mean_const] at h1
  rw [mean_edges, mean_odd, mean_adj, mean_card] at h1
  linarith

/-- The number of the edges that are not inside `U` is at most `(n ^ 2 - u ^ 2) / 2`. -/
theorem outerCard_le (G : Graph V E) (U : Finset V) : 2 * (outerCard G U : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 - (#U : ℝ) ^ 2 := by
  have h1 : #((univ.filter fun e => Outer G U e) ×ˢ (univ : Finset Bool)) ≤ #((univ ×ˢ univ : Finset (V × V)) \ U ×ˢ U) := by
    refine card_le_card_of_injOn (fun f => (dA G f, dB G f)) ?_ ?_
    · rintro ⟨e, s⟩ he
      have h2 : Outer G U e := by simpa using he
      unfold Outer at h2
      cases s <;> simp [dA, dB] <;> tauto
    · intro f _ g _ h
      exact double_injective f g (Prod.mk.inj h).1 (Prod.mk.inj h).2
  rw [card_product, card_sdiff_of_subset (fun x _ => by simp), card_product, card_product] at h1
  have h2 : #U * #U ≤ #(univ : Finset V) * #(univ : Finset V) := Nat.mul_le_mul (card_le_univ U) (card_le_univ U)
  have h3 : ((#(univ.filter fun e => Outer G U e) * #(univ : Finset Bool) : ℕ) : ℝ) ≤
      ((#(univ : Finset V) * #(univ : Finset V) - #U * #U : ℕ) : ℝ) := by exact_mod_cast h1
  rw [Nat.cast_sub h2] at h3
  push_cast at h3
  rw [card_univ, card_univ, Fintype.card_bool] at h3
  unfold outerCard
  push_cast at h3 ⊢
  linarith

/-- The inequality for a random partition with `r = β * e / (n + u)` and `t = β * e / (n - u)`. -/
theorem partition_bound_beta {γ : ℕ} (hγ : 2 ≤ γ) {J : E → E → ZMod 2} (hJ : IsCrossingMatrix G γ J) (U : Finset V) {n u e β Δ : ℝ}
    (hn : n = Fintype.card V) (hu : u = #U) (he : e = outerCard G U) (hU : u < n) (hβ : 0 < β) (hΔ : ∀ x, x ∉ U → (degree G x : ℝ) ≤ Δ)
    (hb : n - u ≤ 2 * β * e) :
    2 * β ^ 2 * e ^ 3 / (n ^ 2 - u ^ 2) * (1 - 2 * β - (γ - 2) * β ^ 2 * e / (n ^ 2 - u ^ 2)) - e ^ 2 / (4 * n) - Δ * e / 2 ≤
      (outerOdd G J U : ℝ) / 2 := by
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have h1 : 0 < n - u := by linarith
  have h2 : 0 < n + u := by linarith
  have hn0 : 0 < n := by linarith
  have he0 : 0 < e := by
    by_contra h; push Not at h
    have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ 2 * β) h
    linarith
  have h3 : n ^ 2 - u ^ 2 = (n - u) * (n + u) := by ring
  have h6 := partition_bound_high hγ hJ U (r := β * e / (n + u)) (t := β * e / (n - u)) (by positivity) (by
    rw [div_le_div_iff₀ (by norm_num) h1]; linarith)
  have h7 := adjSum_le (G := G) U hΔ
  rw [← hn, ← hu, ← he] at h6
  rw [← he] at h7
  have h8 : (2 * (β * e / (n - u)) - 1) * (β * e / (n + u)) * (e - β * e / (n + u) * (n + u)) -
      2 * (β * e / (n - u)) ^ 2 * (β * e / (n + u)) * (n - u) - 2 * (γ - 2) * ((β * e / (n + u)) ^ 2 * (β * e / (n - u)) ^ 2) =
      2 * β ^ 2 * e ^ 3 / (n ^ 2 - u ^ 2) * (1 - 2 * β - (γ - 2) * β ^ 2 * e / (n ^ 2 - u ^ 2)) - β * (1 - β) * (e ^ 2 / (n + u)) := by
    rw [h3]; field_simp; ring
  have h9 : β * (1 - β) * (e ^ 2 / (n + u)) ≤ e ^ 2 / (4 * n) := by
    have h10 : β * (1 - β) ≤ 1 / 4 := by nlinarith [sq_nonneg (β - 1 / 2)]
    have h11 : e ^ 2 / (n + u) ≤ e ^ 2 / n := div_le_div_of_nonneg_left (by positivity) hn0 (by linarith)
    have h12 : 0 ≤ e ^ 2 / (n + u) := by positivity
    calc β * (1 - β) * (e ^ 2 / (n + u)) ≤ 1 / 4 * (e ^ 2 / (n + u)) := mul_le_mul_of_nonneg_right h10 h12
      _ ≤ 1 / 4 * (e ^ 2 / n) := by linarith
      _ = _ := by field_simp
  rw [h8] at h6
  linarith

/-- The set of the vertices of large degree. -/
theorem card_large (G : Graph V E) (Δ : ℝ) :
    (#(univ.filter fun v => Δ < (degree G v : ℝ)) : ℝ) * Δ ≤ 2 * Fintype.card E := by
  have h2 : (∑ v, (degree G v : ℝ)) = 2 * Fintype.card E := by exact_mod_cast sum_degree G
  rw [← h2]
  calc (#(univ.filter fun v => Δ < (degree G v : ℝ)) : ℝ) * Δ = ∑ _v ∈ univ.filter (fun v => Δ < (degree G v : ℝ)), Δ := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ v ∈ univ.filter (fun v => Δ < (degree G v : ℝ)), (degree G v : ℝ) := sum_le_sum fun v hv => (mem_filter.mp hv).2.le
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => by positivity

end Partition

/-! ### A small constant for every genus -/

/-- The estimate for the case of few edges between the vertices of large degree. -/
theorem small_estimate {g n u e c y β W : ℝ} (hg : 3 ≤ g) (hβ : β = 1 / (g + 1)) (hn : 0 < n) (hcy : c + y = e)
    (hy : 0 ≤ y) (hc : e / 2 ≤ c) (hcn : 2 * c ≤ n ^ 2 - u ^ 2) (hen : 100 * (g + 1) ^ 2 * n ≤ e)
    (hW : 2 * β ^ 2 * c ^ 3 / (n ^ 2 - u ^ 2) * (1 - 2 * β - (g - 2) * β ^ 2 * c / (n ^ 2 - u ^ 2)) - c ^ 2 / (4 * n) - 6 * e / n * c / 2 ≤ W) :
    3 / (64 * (g + 1) ^ 2) * (e ^ 3 / n ^ 2) ≤ W := by
  have hg1 : 0 < g + 1 := by linarith
  have hβ0 : 0 < β := by rw [hβ]; positivity
  have hβ1 : β ≤ 1 / 4 := by rw [hβ]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  have hβg : β * (g + 1) = 1 := by rw [hβ]; field_simp
  have he0 : 0 < e := lt_of_lt_of_le (by positivity) hen
  have hc0 : 0 < c := by linarith
  have hX : 0 < n ^ 2 - u ^ 2 := by linarith
  have hX1 : n ^ 2 - u ^ 2 ≤ n ^ 2 := by nlinarith [sq_nonneg u]
  -- the number in the large brackets
  have h1 : (g - 2) * β ^ 2 * c / (n ^ 2 - u ^ 2) ≤ β / 2 := by
    rw [div_le_iff₀ hX]
    have h2 : (g - 2) * β ≤ 1 := by nlinarith
    have h3 : (g - 2) * β ^ 2 * c = (g - 2) * β * (β * c) := by ring
    have h4 : (g - 2) * β * (β * c) ≤ 1 * (β * c) := mul_le_mul_of_nonneg_right h2 (by positivity)
    have h5 : β * (2 * c) ≤ β * (n ^ 2 - u ^ 2) := mul_le_mul_of_nonneg_left hcn hβ0.le
    rw [h3]; linarith
  have h2 : 3 / 8 ≤ 1 - 2 * β - (g - 2) * β ^ 2 * c / (n ^ 2 - u ^ 2) := by linarith
  -- the first term
  have h3 : β ^ 2 * e ^ 3 / (4 * n ^ 2) ≤ 2 * β ^ 2 * c ^ 3 / (n ^ 2 - u ^ 2) := by
    have h4 : (e / 2) ^ 3 ≤ c ^ 3 := pow_le_pow_left₀ (by positivity) hc 3
    calc β ^ 2 * e ^ 3 / (4 * n ^ 2) = 2 * β ^ 2 * (e / 2) ^ 3 / n ^ 2 := by field_simp; ring
      _ ≤ 2 * β ^ 2 * c ^ 3 / n ^ 2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (by positivity)) (by positivity)
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hX hX1
  have h4 : β ^ 2 * e ^ 3 / (4 * n ^ 2) * (3 / 8) ≤
      2 * β ^ 2 * c ^ 3 / (n ^ 2 - u ^ 2) * (1 - 2 * β - (g - 2) * β ^ 2 * c / (n ^ 2 - u ^ 2)) :=
    mul_le_mul h3 h2 (by norm_num) (by positivity)
  -- the other terms
  have h5 : c ^ 2 / (4 * n) ≤ e ^ 2 / (4 * n) := div_le_div_of_nonneg_right (pow_le_pow_left₀ hc0.le (by linarith) 2) (by positivity)
  have h6 : 6 * e / n * c / 2 ≤ 3 * (e ^ 2 / n) := by
    have h7 : 6 * e / n * c ≤ 6 * e / n * e := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h8 : 6 * e / n * e = 6 * (e ^ 2 / n) := by field_simp
    linarith
  have h7 : e ^ 2 / (4 * n) = 1 / 4 * (e ^ 2 / n) := by field_simp
  have h8 : 100 * (e ^ 2 / n) ≤ β ^ 2 * (e ^ 3 / n ^ 2) := by
    have h9 : 100 * n ≤ β ^ 2 * e := by
      have h10 := mul_le_mul_of_nonneg_left hen (sq_nonneg β)
      have h11 : β ^ 2 * (100 * (g + 1) ^ 2 * n) = (β * (g + 1)) ^ 2 * (100 * n) := by ring
      rw [h11, hβg] at h10; linarith
    have h12 := mul_le_mul_of_nonneg_right h9 (by positivity : 0 ≤ e ^ 2 / n ^ 2)
    have h13 : 100 * n * (e ^ 2 / n ^ 2) = 100 * (e ^ 2 / n) := by field_simp
    have h14 : β ^ 2 * e * (e ^ 2 / n ^ 2) = β ^ 2 * (e ^ 3 / n ^ 2) := by field_simp
    linarith
  have h9 : 3 / (64 * (g + 1) ^ 2) * (e ^ 3 / n ^ 2) = 3 / 64 * (β ^ 2 * (e ^ 3 / n ^ 2)) := by rw [hβ]; field_simp
  have h10 : β ^ 2 * e ^ 3 / (4 * n ^ 2) = 1 / 4 * (β ^ 2 * (e ^ 3 / n ^ 2)) := by field_simp
  have h11 : 0 ≤ e ^ 2 / n := by positivity
  rw [h10] at h4
  rw [h9]
  linarith

/-- The crossing lemma with a small constant for a genus `γ ≥ 3`. -/
theorem small_constant_aux {γ : ℕ} (hγ : 3 ≤ γ) : ∀ (N : ℕ) (V E : Type) [Fintype V] [Fintype E] (G : Graph V E)
    (J : E → E → ZMod 2), IsCrossingMatrix G γ J → Fintype.card V = N →
    ∀ n e : ℝ, n = Fintype.card V → e = Fintype.card E → 0 < n → 100 * ((γ : ℝ) + 1) ^ 2 * n ≤ e →
      3 / (64 * ((γ : ℝ) + 1) ^ 2) * (e ^ 3 / n ^ 2) ≤ (oddEntries G J : ℝ) / 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro V E _ _ G J hJ hN n e hn he hn0 hen
    have hγ' : (3 : ℝ) ≤ γ := by exact_mod_cast hγ
    have he0 : 0 < e := lt_of_lt_of_le (by positivity) hen
    -- the vertices of large degree
    obtain ⟨U, hU⟩ : ∃ U : Finset V, U = univ.filter fun v => 6 * e / n < (degree G v : ℝ) := ⟨_, rfl⟩
    have hu0 : (0 : ℝ) ≤ #U := Nat.cast_nonneg _
    have hun : 3 * (#U : ℝ) ≤ n := by
      have h1 := card_large G (6 * e / n)
      rw [← hU, ← he] at h1
      have h2 : (#U : ℝ) * (6 * e / n) = 2 * e * (3 * #U / n) := by field_simp; ring
      rw [h2] at h1
      have h3 : 3 * (#U : ℝ) / n ≤ 1 := by
        by_contra h; push Not at h
        nlinarith
      rwa [div_le_one hn0] at h3
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = Fintype.card {e // G.src e ∈ U ∧ G.dst e ∈ U} := ⟨_, rfl⟩
    have hy0 : 0 ≤ y := by rw [hy]; exact Nat.cast_nonneg _
    have hcy : (outerCard G U : ℝ) + y = e := by rw [hy, he]; exact_mod_cast card_sub G U
    have hodd : (outerOdd G J U : ℝ) + oddEntries (sub G U) (fun e f => J e.val f.val) ≤ oddEntries G J := by
      exact_mod_cast oddEntries_sub G J U
    have hc0 : (0 : ℝ) ≤ outerCard G U := Nat.cast_nonneg _
    rcases le_or_gt (y ^ 3 * n ^ 2) ((#U : ℝ) ^ 2 * e ^ 3) with h1 | h1
    · -- there are few edges between the vertices of large degree
      have h2 : y ≤ e / 2 := by
        by_contra h; push Not at h
        have h3 : (e / 2) ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ (by positivity) h.le 3
        have h4 : (3 * (#U : ℝ)) ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ (by positivity) hun 2
        have h5 : (e / 2) ^ 3 * n ^ 2 ≤ y ^ 3 * n ^ 2 := mul_le_mul_of_nonneg_right h3 (by positivity)
        have h6 : (#U : ℝ) ^ 2 * e ^ 3 ≤ n ^ 2 / 9 * e ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        have h7 : 0 < n ^ 2 * e ^ 3 := by positivity
        nlinarith
      have h3 := partition_bound_beta (by omega) hJ U (n := n) (u := #U) (e := outerCard G U) (β := 1 / (γ + 1)) (Δ := 6 * e / n) hn rfl rfl
        (by linarith) (by positivity) (fun x hx => by
          by_contra h4; push Not at h4; exact hx (by rw [hU]; exact mem_filter.mpr ⟨mem_univ x, h4⟩)) (by
          have h4 : 2 * (1 / ((γ : ℝ) + 1)) * outerCard G U = 2 * outerCard G U / (γ + 1) := by ring
          rw [h4, le_div_iff₀ (by positivity)]
          have h5 : (γ : ℝ) + 1 ≤ 100 * ((γ : ℝ) + 1) ^ 2 := by nlinarith
          have h6 := mul_le_mul_of_nonneg_right h5 hn0.le
          have h7 : (n - #U) * ((γ : ℝ) + 1) ≤ n * ((γ : ℝ) + 1) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          linarith)
      have h4 := small_estimate hγ' rfl hn0 hcy hy0 (by linarith) (by rw [hn]; exact outerCard_le G U) hen h3
      have h5 : (0 : ℝ) ≤ oddEntries (sub G U) (fun e f => J e.val f.val) := Nat.cast_nonneg _
      linarith
    · -- there are many edges between the vertices of large degree
      have hyn : 0 < y := by
        rcases hy0.eq_or_lt with h2 | h2
        · rw [← h2] at h1
          have h3 : 0 ≤ (#U : ℝ) ^ 2 * e ^ 3 := by positivity
          norm_num at h1; linarith
        · exact h2
      have hy1 : 0 < Fintype.card {e // G.src e ∈ U ∧ G.dst e ∈ U} := by rw [hy] at hyn; exact_mod_cast hyn
      have hU0 : 0 < #U := by
        obtain ⟨e₁⟩ := Fintype.card_pos_iff.mp hy1
        exact card_pos.mpr ⟨_, e₁.property.1⟩
      have hU1 : (0 : ℝ) < #U := by exact_mod_cast hU0
      have h12 : Fintype.card {v // v ∈ U} < N := by
        rw [Fintype.card_coe, ← hN]
        have h2 : (#U : ℝ) < Fintype.card V := by rw [← hn]; linarith
        exact_mod_cast h2
      -- the density is larger
      have h2 : e * #U ≤ y * n := by
        by_contra h; push Not at h
        have h3 : (y * n) ^ 2 ≤ (e * #U) ^ 2 := pow_le_pow_left₀ (by positivity) h.le 2
        have h4 : (y * n) ^ 2 * y ≤ (e * #U) ^ 2 * e := mul_le_mul h3 (by linarith) hy0 (by positivity)
        nlinarith
      have h3 := ih _ h12 {v // v ∈ U} {e // G.src e ∈ U ∧ G.dst e ∈ U} (sub G U) (fun e f => J e.val f.val) (hJ.sub U) rfl (#U : ℝ) y
        (by rw [Fintype.card_coe]) hy hU1 (by
          have h4 := mul_le_mul_of_nonneg_right hen hU1.le
          have h5 : 100 * ((γ : ℝ) + 1) ^ 2 * #U * n ≤ y * n := by linarith
          exact le_of_mul_le_mul_right h5 hn0)
      have h4 : e ^ 3 / n ^ 2 ≤ y ^ 3 / (#U : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
      have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 3 / (64 * ((γ : ℝ) + 1) ^ 2))
      have h6 : (0 : ℝ) ≤ outerOdd G J U := Nat.cast_nonneg _
      linarith

/-- **A crossing lemma with an explicit constant for every genus `γ ≥ 1`.** -/
theorem graph_small_constant {γ : ℕ} (hγ : 1 ≤ γ) {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} {J : E → E → ZMod 2}
    (hJ : IsCrossingMatrix G γ J) {n e : ℝ} (hn : n = Fintype.card V) (he : e = Fintype.card E) (hen : 100 * ((γ : ℝ) + 1) ^ 2 * n ≤ e) :
    3 / (64 * ((γ : ℝ) + 1) ^ 2) * (e ^ 3 / n ^ 2) ≤ (oddEntries G J : ℝ) / 2 := by
  rcases (by rw [hn]; positivity : 0 ≤ n).eq_or_lt with hn0 | hn0
  · rw [← hn0]; simp; positivity
  rcases Nat.lt_or_ge γ 3 with h3 | h3
  · have he0 : 0 < e := lt_of_lt_of_le (by positivity) hen
    have h1 := explicit_aux (by omega : γ ≤ 2) _ V E G J hJ rfl n e hn he hn0 he0
    refine le_trans ?_ h1
    have hγ' : (1 : ℝ) ≤ γ := by exact_mod_cast hγ
    have h4 : (4 : ℝ) ≤ ((γ : ℝ) + 1) ^ 2 := by nlinarith
    have h5 : √(n / e) ≤ 1 / 20 := by
      rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ he0]
      have h6 := mul_le_mul_of_nonneg_right h4 hn0.le
      linarith
    have h6 : 3 / (64 * ((γ : ℝ) + 1) ^ 2) ≤ 2 / 27 * (1 - 16 * √(n / e)) := by
      have h7 : 3 / (64 * ((γ : ℝ) + 1) ^ 2) ≤ 3 / (64 * 4) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
      have h8 : (3 : ℝ) / (64 * 4) ≤ 2 / 27 * (1 / 5) := by norm_num
      linarith
    calc _ ≤ 2 / 27 * (1 - 16 * √(n / e)) * (e ^ 3 / n ^ 2) := mul_le_mul_of_nonneg_right h6 (by positivity)
      _ = _ := by ring
  · exact small_constant_aux h3 _ V E G J hJ rfl n e hn he hn0 hen

/-! ### Every constant below `2 / 27` for every genus -/

/-- The estimate for the case of few edges between the vertices of large degree. The number of the edges is `s ^ 2 * n`. -/
theorem few_estimate {g s n u c y θ W : ℝ} (hg : 3 ≤ g) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hs : 81 ≤ 4 * (θ * s)) (hn : 0 < n) (hu : 0 ≤ u)
    (hus : u * s ≤ 2 * n) (hc : 0 ≤ c) (hy : 0 ≤ y) (hcy : c + y = s ^ 2 * n) (hyθ : y ≤ θ / 12 * (s ^ 2 * n))
    (hen : 2 * g * (s ^ 2 * n) ≤ θ * n ^ 2)
    (hW : 2 * (1 / 3) ^ 2 * c ^ 3 / (n ^ 2 - u ^ 2) * (1 - 2 * (1 / 3) - (g - 2) * (1 / 3) ^ 2 * c / (n ^ 2 - u ^ 2)) -
      c ^ 2 / (4 * n) - s ^ 3 * c / 2 ≤ W) :
    2 / 27 * (1 - θ) * (s ^ 6 * n) ≤ W := by
  have hs20 : 20 ≤ s := by nlinarith
  have hs0 : 0 < s := by linarith
  have hun : 2 * u ≤ n := by nlinarith
  have hX1 : 3 / 4 * n ^ 2 ≤ n ^ 2 - u ^ 2 := by nlinarith
  have hX : 0 < n ^ 2 - u ^ 2 := lt_of_lt_of_le (by positivity) hX1
  have hX2 : n ^ 2 - u ^ 2 ≤ n ^ 2 := by nlinarith [sq_nonneg u]
  have hce : c ≤ s ^ 2 * n := by linarith
  -- the number in the large brackets
  have h1 : (g - 2) * (1 / 3) ^ 2 * c / (n ^ 2 - u ^ 2) ≤ θ / 12 := by
    rw [div_le_iff₀ hX]
    have h2 : (g - 2) * c ≤ g * (s ^ 2 * n) := mul_le_mul (by linarith) hce hc (by linarith)
    have h3 : θ / 12 * (3 / 4 * n ^ 2) ≤ θ / 12 * (n ^ 2 - u ^ 2) := mul_le_mul_of_nonneg_left hX1 (by positivity)
    have h4 : 0 ≤ θ * n ^ 2 := by positivity
    have h5 : (g - 2) * (1 / 3) ^ 2 * c = (g - 2) * c / 9 := by ring
    rw [h5]; linarith
  have h2 : 1 / 3 * (1 - θ / 4) ≤ 1 - 2 * (1 / 3) - (g - 2) * (1 / 3) ^ 2 * c / (n ^ 2 - u ^ 2) := by linarith
  -- the first term
  have h3 : (1 - θ / 4) * (s ^ 2 * n) ^ 3 ≤ c ^ 3 := by
    have h4 : (1 - θ / 12) * (s ^ 2 * n) ≤ c := by linarith
    have h5 : 0 ≤ 1 - θ / 12 := by linarith
    have h6 := pow_le_pow_left₀ (mul_nonneg h5 (by positivity)) h4 3
    have h7 : 1 - θ / 4 ≤ (1 - θ / 12) ^ 3 := by nlinarith [sq_nonneg θ, mul_nonneg hθ0.le (sq_nonneg θ)]
    have h8 := mul_le_mul_of_nonneg_right h7 (by positivity : 0 ≤ (s ^ 2 * n) ^ 3)
    have h9 : ((1 - θ / 12) * (s ^ 2 * n)) ^ 3 = (1 - θ / 12) ^ 3 * (s ^ 2 * n) ^ 3 := by ring
    linarith
  have h4 : 2 / 9 * (1 - θ / 4) * (s ^ 6 * n) ≤ 2 * (1 / 3) ^ 2 * c ^ 3 / (n ^ 2 - u ^ 2) := by
    calc 2 / 9 * (1 - θ / 4) * (s ^ 6 * n) = 2 / 9 * ((1 - θ / 4) * (s ^ 2 * n) ^ 3) / n ^ 2 := by field_simp
      _ ≤ 2 / 9 * c ^ 3 / n ^ 2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by norm_num)) (by positivity)
      _ = 2 * (1 / 3) ^ 2 * c ^ 3 / n ^ 2 := by norm_num
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hX hX2
  have h5 : 0 ≤ 1 - θ / 4 := by linarith
  have h6 : 2 / 9 * (1 - θ / 4) * (s ^ 6 * n) * (1 / 3 * (1 - θ / 4)) ≤
      2 * (1 / 3) ^ 2 * c ^ 3 / (n ^ 2 - u ^ 2) * (1 - 2 * (1 / 3) - (g - 2) * (1 / 3) ^ 2 * c / (n ^ 2 - u ^ 2)) :=
    mul_le_mul h4 h2 (mul_nonneg (by norm_num) h5) (by positivity)
  have hP : 0 ≤ s ^ 6 * n := by positivity
  have h7 : 2 / 27 * (1 - θ / 2) * (s ^ 6 * n) ≤ 2 / 9 * (1 - θ / 4) * (s ^ 6 * n) * (1 / 3 * (1 - θ / 4)) := by
    have h8 : 0 ≤ θ ^ 2 * (s ^ 6 * n) := by positivity
    linarith
  -- the other terms
  have h8 : c ^ 2 / (4 * n) ≤ 1 / 4 * (s ^ 4 * n) := by
    calc c ^ 2 / (4 * n) ≤ (s ^ 2 * n) ^ 2 / (4 * n) := div_le_div_of_nonneg_right (pow_le_pow_left₀ hc hce 2) (by positivity)
      _ = _ := by field_simp
  have h9 : s ^ 3 * c ≤ s ^ 5 * n := by
    have h10 := mul_le_mul_of_nonneg_left hce (by positivity : 0 ≤ s ^ 3)
    have h11 : s ^ 3 * (s ^ 2 * n) = s ^ 5 * n := by ring
    linarith
  have h10 : 81 * (s ^ 5 * n) ≤ 4 * (θ * (s ^ 6 * n)) := by
    have h11 := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ s ^ 5 * n)
    have h12 : 4 * (θ * s) * (s ^ 5 * n) = 4 * (θ * (s ^ 6 * n)) := by ring
    linarith
  have h11 : 20 * (s ^ 4 * n) ≤ s ^ 5 * n := by
    have h12 := mul_le_mul_of_nonneg_right hs20 (by positivity : 0 ≤ s ^ 4 * n)
    have h13 : s * (s ^ 4 * n) = s ^ 5 * n := by ring
    linarith
  have h12 : 0 ≤ s ^ 4 * n := by positivity
  linarith

/-- The estimates for the case of many edges between the vertices of large degree. -/
theorem many_estimate {g s n u y θ : ℝ} (hg : 3 ≤ g) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hs : 200 * (g + 1) ^ 2 ≤ (θ / 12) ^ 3 * s) (hn : 0 < n)
    (hu : 0 < u) (hus : u * s ≤ 2 * n) (hyθ : θ / 12 * (s ^ 2 * n) < y) :
    100 * (g + 1) ^ 2 * u ≤ y ∧ 2 / 27 * (s ^ 6 * n) ≤ 3 / (64 * (g + 1) ^ 2) * (y ^ 3 / u ^ 2) := by
  obtain ⟨η, hη⟩ : ∃ η, η = θ / 12 := ⟨_, rfl⟩
  rw [← hη] at hs hyθ
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη1 : η ≤ 1 := by rw [hη]; linarith
  have hq : 16 ≤ (g + 1) ^ 2 := by nlinarith
  have hs0 : 0 < s := by
    by_contra h; push Not at h
    have := mul_nonpos_of_nonneg_of_nonpos (by positivity : 0 ≤ η ^ 3) h
    linarith
  have hη3 : η ^ 3 ≤ 1 := pow_le_one₀ hη0.le hη1
  have hs1 : 1 ≤ s := by nlinarith
  have hy0 : 0 < y := lt_of_le_of_lt (by positivity) hyθ
  constructor
  · have h1 : η ^ 3 * s ≤ η * s ^ 3 := by
      have h2 : η ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hη0.le (hη1.trans hs1) 2
      have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ η * s)
      have h4 : η * s * η ^ 2 = η ^ 3 * s := by ring
      have h5 : η * s * s ^ 2 = η * s ^ 3 := by ring
      linarith
    have h2 := mul_le_mul_of_nonneg_right (hs.trans h1) hu.le
    have h3 := mul_le_mul_of_nonneg_left hus (by positivity : 0 ≤ η * s ^ 2)
    have h4 : η * s ^ 2 * (u * s) = η * s ^ 3 * u := by ring
    have h5 : η * s ^ 2 * (2 * n) = 2 * (η * (s ^ 2 * n)) := by ring
    linarith
  · have h1 : η ^ 3 * (s ^ 8 * n) / 4 ≤ y ^ 3 / u ^ 2 := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have h2 : (u * s) ^ 2 ≤ (2 * n) ^ 2 := pow_le_pow_left₀ (by positivity) hus 2
      have h3 : (η * (s ^ 2 * n)) ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ (by positivity) hyθ.le 3
      have h4 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ η ^ 3 * (s ^ 6 * n))
      have h5 : η ^ 3 * (s ^ 6 * n) * (u * s) ^ 2 = η ^ 3 * (s ^ 8 * n) * u ^ 2 := by ring
      have h6 : η ^ 3 * (s ^ 6 * n) * (2 * n) ^ 2 = (η * (s ^ 2 * n)) ^ 3 * 4 := by ring
      linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 3 / (64 * (g + 1) ^ 2))
    refine le_trans ?_ h2
    have h3 : 3 / (64 * (g + 1) ^ 2) * (η ^ 3 * (s ^ 8 * n) / 4) = 3 * (η ^ 3 * s) * (s ^ 7 * n) / (256 * (g + 1) ^ 2) := by
      field_simp; ring
    rw [h3, le_div_iff₀ (by positivity)]
    have h4 : 3 * (200 * (g + 1) ^ 2) * (s ^ 7 * n) ≤ 3 * (η ^ 3 * s) * (s ^ 7 * n) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h5 : s ^ 6 * n ≤ s ^ 7 * n := by
      have h6 := mul_le_mul_of_nonneg_right hs1 (by positivity : 0 ≤ s ^ 6 * n)
      have h7 : s * (s ^ 6 * n) = s ^ 7 * n := by ring
      linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ (g + 1) ^ 2)
    have h7 : 0 ≤ (g + 1) ^ 2 * (s ^ 7 * n) := by positivity
    linarith

/-- The bound for a genus `γ ≥ 3`, with explicit conditions. -/
theorem high_genus_bound {γ : ℕ} (hγ : 3 ≤ γ) {V E : Type} [Fintype V] [Fintype E] {G : Graph V E} {J : E → E → ZMod 2}
    (hJ : IsCrossingMatrix G γ J) {n e s θ : ℝ} (hn : n = Fintype.card V) (he : e = Fintype.card E) (hn0 : 0 < n) (hes : e = s ^ 2 * n)
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hs0 : 0 < s) (hs : 200 * ((γ : ℝ) + 1) ^ 2 ≤ (θ / 12) ^ 3 * s) (hen : 2 * γ * e ≤ θ * n ^ 2) :
    2 / 27 * (1 - θ) * (e ^ 3 / n ^ 2) ≤ (oddEntries G J : ℝ) / 2 := by
  have hγ' : (3 : ℝ) ≤ γ := by exact_mod_cast hγ
  have hq : (16 : ℝ) ≤ ((γ : ℝ) + 1) ^ 2 := by nlinarith
  have hB : e ^ 3 / n ^ 2 = s ^ 6 * n := by rw [hes]; field_simp
  have hs81 : 81 ≤ 4 * (θ * s) := by
    have h1 : (θ / 12) ^ 3 ≤ θ / 12 := by
      have h2 : (θ / 12) ^ 3 = θ / 12 * (θ / 12) ^ 2 := by ring
      have h3 : (θ / 12) ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (by linarith)
      rw [h2]
      exact mul_le_of_le_one_right (by positivity) h3
    have h4 := mul_le_mul_of_nonneg_right h1 hs0.le
    linarith
  rw [hB]
  -- the vertices of large degree
  obtain ⟨U, hU⟩ : ∃ U : Finset V, U = univ.filter fun v => s ^ 3 < (degree G v : ℝ) := ⟨_, rfl⟩
  have hu0 : (0 : ℝ) ≤ #U := Nat.cast_nonneg _
  have hus : (#U : ℝ) * s ≤ 2 * n := by
    have h1 := card_large G (s ^ 3)
    rw [← hU, ← he, hes] at h1
    have h2 : ((#U : ℝ) * s) * s ^ 2 ≤ (2 * n) * s ^ 2 := by linarith
    exact le_of_mul_le_mul_right h2 (by positivity)
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = Fintype.card {e // G.src e ∈ U ∧ G.dst e ∈ U} := ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by rw [hy]; exact Nat.cast_nonneg _
  have hcy : (outerCard G U : ℝ) + y = s ^ 2 * n := by rw [← hes, hy, he]; exact_mod_cast card_sub G U
  have hodd : (outerOdd G J U : ℝ) + oddEntries (sub G U) (fun e f => J e.val f.val) ≤ oddEntries G J := by
    exact_mod_cast oddEntries_sub G J U
  have hc0 : (0 : ℝ) ≤ outerCard G U := Nat.cast_nonneg _
  have hs20 : 20 ≤ s := by nlinarith
  rcases le_or_gt y (θ / 12 * (s ^ 2 * n)) with h1 | h1
  · have hun : (#U : ℝ) < n := by nlinarith
    have h2 := partition_bound_beta (by omega) hJ U (n := n) (u := #U) (e := outerCard G U) (β := 1 / 3) (Δ := s ^ 3) hn rfl rfl
      hun (by norm_num) (fun x hx => by
        by_contra h4; push Not at h4; exact hx (by rw [hU]; exact mem_filter.mpr ⟨mem_univ x, h4⟩)) (by
        have h3 : 0 ≤ s ^ 2 * n := by positivity
        have h4 : θ / 12 * (s ^ 2 * n) ≤ 1 / 12 * (s ^ 2 * n) := mul_le_mul_of_nonneg_right (by linarith) h3
        have h5 : 400 * n ≤ s ^ 2 * n := mul_le_mul_of_nonneg_right (by nlinarith) hn0.le
        linarith)
    have h3 := few_estimate hγ' hθ0 hθ1 hs81 hn0 hu0 hus hc0 hy0 hcy h1 (by rw [← hes]; exact hen) h2
    have h5 : (0 : ℝ) ≤ oddEntries (sub G U) (fun e f => J e.val f.val) := Nat.cast_nonneg _
    linarith
  · have hyn : 0 < y := lt_of_le_of_lt (by positivity) h1
    have hy1 : 0 < Fintype.card {e // G.src e ∈ U ∧ G.dst e ∈ U} := by rw [hy] at hyn; exact_mod_cast hyn
    have hU0 : 0 < #U := by
      obtain ⟨e₁⟩ := Fintype.card_pos_iff.mp hy1
      exact card_pos.mpr ⟨_, e₁.property.1⟩
    have hU1 : (0 : ℝ) < #U := by exact_mod_cast hU0
    obtain ⟨h2, h3⟩ := many_estimate hγ' hθ0 hθ1 hs hn0 hU1 hus h1
    have h4 := small_constant_aux hγ _ {v // v ∈ U} {e // G.src e ∈ U ∧ G.dst e ∈ U} (sub G U) (fun e f => J e.val f.val) (hJ.sub U) rfl
      (#U : ℝ) y (by rw [Fintype.card_coe]) hy hU1 h2
    have h5 : (0 : ℝ) ≤ outerOdd G J U := Nat.cast_nonneg _
    have h6 : 2 / 27 * (1 - θ) * (s ^ 6 * n) ≤ 2 / 27 * (s ^ 6 * n) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith

/-- **Every constant below `2 / 27` is possible for every genus, for graphs with at least `C * n` and at most `δ * n ^ 2` edges.** -/
theorem graph_constant_every_genus (γ : ℕ) {k : ℝ} (hk : k < 2 / 27) :
    ∃ C δ : ℝ, 0 < δ ∧ ∀ (V E : Type) [Fintype V] [Fintype E] (G : Graph V E) (J : E → E → ZMod 2) (n e : ℝ), IsCrossingMatrix G γ J →
      n = Fintype.card V → e = Fintype.card E → C * n ≤ e → e ≤ δ * n ^ 2 → k * (e ^ 3 / n ^ 2) ≤ (oddEntries G J : ℝ) / 2 := by
  rcases Nat.lt_or_ge γ 3 with h3 | h3
  · -- a genus at most two
    obtain ⟨C, hC⟩ := graph_constant_bound (by omega : γ ≤ 2) hk
    exact ⟨C, 1, one_pos, fun V E _ _ G J n e hJ hn he h1 _ => hC V E G J n e hJ hn he h1⟩
  rcases le_or_gt k 0 with hk0 | hk0
  · refine ⟨0, 1, one_pos, fun V E _ _ G J n e _ hn he _ _ => ?_⟩
    have hn0 : 0 ≤ n := by rw [hn]; exact Nat.cast_nonneg _
    have he0 : 0 ≤ e := by rw [he]; exact Nat.cast_nonneg _
    have h1 : k * (e ^ 3 / n ^ 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hk0 (by positivity)
    have h2 : (0 : ℝ) ≤ (oddEntries G J : ℝ) / 2 := by positivity
    linarith
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = 1 - 27 / 2 * k := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; linarith
  have hθ1 : θ ≤ 1 := by rw [hθ]; linarith
  have hkθ : k = 2 / 27 * (1 - θ) := by rw [hθ]; ring
  -- a genus at least three
  have hγ' : (3 : ℝ) ≤ γ := by exact_mod_cast h3
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = 200 * ((γ : ℝ) + 1) ^ 2 / (θ / 12) ^ 3 := ⟨_, rfl⟩
  have hS0 : 0 < S := by rw [hS]; positivity
  refine ⟨S ^ 2, θ / (2 * γ), by positivity, fun V E _ _ G J n e hJ hn he hC hδ => ?_⟩
  rcases (by rw [hn]; positivity : 0 ≤ n).eq_or_lt with hn0 | hn0
  · rw [← hn0]; simp; positivity
  have he0 : 0 < e := lt_of_lt_of_le (by positivity) hC
  obtain ⟨s, hs⟩ : ∃ s, s = √(e / n) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; exact Real.sqrt_pos.mpr (by positivity)
  have hs2 : s ^ 2 = e / n := by rw [hs]; exact Real.sq_sqrt (by positivity)
  have hsS : S ≤ s := by
    rw [hs]; apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hn0]; exact hC
  rw [hkθ]
  refine high_genus_bound h3 hJ hn he hn0 (by rw [hs2]; field_simp) hθ0 hθ1 hs0 ?_ ?_
  · rw [hS, div_le_iff₀ (by positivity)] at hsS; linarith
  · have h4 := mul_le_mul_of_nonneg_left hδ (by positivity : 0 ≤ 2 * (γ : ℝ))
    have h5 : 2 * (γ : ℝ) * (θ / (2 * γ) * n ^ 2) = θ * n ^ 2 := by field_simp
    linarith

end OddCrossing
