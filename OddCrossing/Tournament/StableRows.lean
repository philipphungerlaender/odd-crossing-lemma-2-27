import OddCrossing.Tournament.ExtremalData

/-! **The best subspaces for the rows are stable.** For extremal data every subspace of the dual space, not only those that come from constant data,
has at most the extremal excess. We use this for two families of subspaces in which some components have a larger or a smaller degree. -/

set_option linter.unusedSectionVars false

noncomputable section
open Finset Module
open scoped Classical BigOperators

namespace OddCrossing

section Points

variable {K V E : Type} [Field K] [Fintype V] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
  {e : E} {β : E →ₗ[K] K} {Γ : V → Submodule K E} {b r : ℕ} {T : V → V → Prop}

theorem Extremal.zMax_eq (hE : Extremal K b r T e β Γ) : zMax b β Γ = 0 := by
  refine le_antisymm (maxDeg_le b Γ (P := fun L => L ≤ LinearMap.ker β) (L₀ := ⊥) bot_le fun L hL => ?_) ?_
  · by_cases h : L = ⊥
    · rw [h, deg_bot]
    · exact (hE.ker_neg L hL h).le
  · rw [← deg_bot b Γ]; exact le_maxDeg b Γ (P := fun L => L ≤ LinearMap.ker β) bot_le

theorem Extremal.tMax_eq (hE : Extremal K b r T e β Γ) : tMax b e Γ = deg b Γ ⊤ := by
  refine le_antisymm (maxDeg_le b Γ (P := fun L => e ∈ L) (L₀ := ⊤) Submodule.mem_top fun L hL => ?_)
    (le_maxDeg b Γ (P := fun L => e ∈ L) Submodule.mem_top)
  by_cases h : L = ⊤
  · rw [h]
  · exact (hE.lt_top L hL h).le

theorem Extremal.fVal_eq (hE : Extremal K b r T e β Γ) : fVal b e β Γ = deg b Γ ⊤ + b := by
  unfold fVal; rw [hE.zMax_eq, hE.tMax_eq, sub_zero]

theorem Extremal.psiVal_eq (hE : Extremal K b r T e β Γ) :
    psiVal b r T e β Γ = ∑ p : V × Bool, gMax b e β Γ (twinArc T p) - 2 * r * (deg b Γ ⊤ + b) := by
  unfold psiVal; rw [hE.fVal_eq, hE.zMax_eq]
  congr 1
  exact sum_congr rfl fun p _ => sub_zero _

theorem GoodFor.mono {n : ℕ} {x : Fin n × V → K} {Γ : V → Submodule K E} {k : ℕ} {ε ε' : ℝ} (h : GoodFor x Γ k ε) (hε : ε ≤ ε') : GoodFor x Γ k ε' := by
  obtain ⟨L, hL⟩ := h
  exact ⟨L, hL.trans (by gcongr)⟩

/-- **Points for extremal data.** All subspaces of the dual space have at most the extremal excess, with and without a small extra weight of the
dimension, and the points are good for finitely many further systems. -/
theorem exists_points [Infinite K] [Nonempty V] (h2 : (2 : K) = 0) (hV : Fintype.card V = b + r) (hb : 1 ≤ b) (hE : Extremal K b r T e β Γ)
    {q : ℕ} (hq : Fintype.card V < q) {ι : Type} [Fintype ι] (S : ι → SubspaceSystem K V) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, 0 < n → ∀ k : ι → ℕ, (∀ i, k i ≤ n * Fintype.card V) → ∃ x : Fin n × V → K, Function.Injective x ∧
      (∀ κ₁ ≤ 1, ∀ W ≤ codeDual x (n * b),
        ∑ p : V × Bool, (finrank K (W ⊓ LinearMap.ker (localMap x (n * b) (fun p (s : Fin n × V) => twinArc T p s.2) p) :
          Submodule K (Fin (n * b) ⊕ (Fin n × V) → K)) : ℝ) - (2 * r + (κ₁ : ℕ) / q) * finrank K W ≤
            ((psiVal b r T e β Γ : ℝ) - κ₁ / q * fVal b e β Γ + η) * n) ∧
      ∀ i, GoodFor x (S i).Γ (k i) η := by
  have hq0 : 1 ≤ q := by omega
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq0
  have hf0 := fVal_nonneg b e β Γ
  have hf1 := fVal_le (Γ := Γ) h2 hE.apply_eq_zero hV
  have hf1' : (fVal b e β Γ : ℝ) ≤ q := by
    have h3 : fVal b e β Γ ≤ q := by omega
    exact_mod_cast h3
  have hpos : (1 : ℝ) ≤ psiVal b r T e β Γ := by exact_mod_cast hE.pos
  -- the bound for all data
  have hall : ∀ κ₁ ≤ 1, ∀ (E' : Type) [AddCommGroup E'] [Module K E'] [FiniteDimensional K E'] (e' : E') (β' : E' →ₗ[K] K) (Γ' : V → Submodule K E'),
      e' ≠ 0 → β' e' = 0 → (psiVal b r T e' β' Γ' : ℝ) - (κ₁ : ℕ) / q * fVal b e' β' Γ' ≤ psiVal b r T e β Γ - κ₁ / q * fVal b e β Γ := by
    intro κ₁ hκ₁ E' _ _ _ e' β' Γ' he' hβ'
    have h3 := hE.le_psi E' e' β' Γ' he' hβ'
    have h4 : (0 : ℝ) ≤ (κ₁ : ℕ) / q := by positivity
    have h5 : ((κ₁ : ℕ) : ℝ) / q ≤ 1 / q := by gcongr; exact_mod_cast hκ₁
    rcases h3.lt_or_eq with h6 | h6
    · have h7 : (psiVal b r T e' β' Γ' : ℝ) + 1 ≤ psiVal b r T e β Γ := by exact_mod_cast h6
      have h8 : (0 : ℝ) ≤ (κ₁ : ℕ) / q * fVal b e' β' Γ' := mul_nonneg h4 (by exact_mod_cast fVal_nonneg b e' β' Γ')
      have h9 : (κ₁ : ℕ) / q * (fVal b e β Γ : ℝ) ≤ 1 := by
        calc _ ≤ 1 / (q : ℝ) * q := mul_le_mul h5 hf1' (by exact_mod_cast hf0) (by positivity)
          _ = 1 := by field_simp
      linarith
    · have h7 : (fVal b e β Γ : ℝ) ≤ fVal b e' β' Γ' := by exact_mod_cast hE.f_le E' e' β' Γ' he' hβ' h6
      rw [h6]
      linarith [mul_le_mul_of_nonneg_left h7 h4]
  have hm₀ : ∀ κ₁ : ℕ, κ₁ ≤ 1 → (0 : ℝ) ≤ psiVal b r T e β Γ - κ₁ / q * fVal b e β Γ := by
    intro κ₁ hκ₁
    have h5 : ((κ₁ : ℕ) : ℝ) / q ≤ 1 / q := by gcongr; exact_mod_cast hκ₁
    have h9 : (κ₁ : ℕ) / q * (fVal b e β Γ : ℝ) ≤ 1 := by
      calc _ ≤ 1 / (q : ℝ) * q := mul_le_mul h5 hf1' (by exact_mod_cast hf0) (by positivity)
        _ = 1 := by field_simp
    linarith
  obtain ⟨ι₀, _, S₀, ε₀, hε₀, h0⟩ := exists_family h2 hV hb T hq0 (κ₁ := 0) (Nat.zero_le 1) (hm₀ 0 (Nat.zero_le 1)) (hall 0 (Nat.zero_le 1)) hη
  obtain ⟨ι₁, _, S₁, ε₁, hε₁, h1⟩ := exists_family h2 hV hb T hq0 (κ₁ := 1) le_rfl (hm₀ 1 le_rfl) (hall 1 le_rfl) hη
  have hε : 0 < min η (min ε₀ ε₁) := lt_min hη (lt_min hε₀ hε₁)
  obtain ⟨n₀, hn₀⟩ := exists_nodes (Sum.elim S (Sum.elim S₀ S₁)) hε
  refine ⟨n₀, fun n hn hn0 k hk => ?_⟩
  have hbN : n * b ≤ n * Fintype.card V := Nat.mul_le_mul_left _ (by omega)
  obtain ⟨x, hx, hgood⟩ := hn₀ n hn (Sum.elim k fun _ => n * b) (by
    rintro (i | i)
    · exact hk i
    · exact hbN)
  refine ⟨x, hx, fun κ₁ hκ₁ W hW => ?_, fun i => ?_⟩
  · have h3 : κ₁ = 0 ∨ κ₁ = 1 := by omega
    rcases h3 with rfl | rfl
    · exact h0 n hn0 x hx (fun i => GoodFor.mono (hgood (Sum.inr (Sum.inl i))) ((min_le_right _ _).trans (min_le_left _ _))) W hW
    · exact h1 n hn0 x hx (fun i => GoodFor.mono (hgood (Sum.inr (Sum.inr i))) ((min_le_right _ _).trans (min_le_right _ _))) W hW
  · exact GoodFor.mono (hgood (Sum.inl i)) (min_le_left _ _)

end Points

section Stable

variable {K V E : Type} [Field K] [Fintype V] [AddCommGroup E] [Module K E] [FiniteDimensional K E]
  {e : E} {β : E →ₗ[K] K} {Γ : V → Submodule K E} {b r : ℕ} {T : V → V → Prop}

theorem sum_range_ite (k s f g : ℕ) : ∑ d ∈ range (k + s), (if d < k then f else g) = k * f + s * g := by
  rw [sum_range_add, sum_congr rfl fun d hd => ite_eq_left (mem_range.mp hd), sum_const, card_range, smul_eq_mul]
  congr 1
  rw [sum_congr rfl fun d _ => ite_eq_right (by omega), sum_const, card_range, smul_eq_mul]

theorem sum_prod_bool (f : V → ℝ) : ∑ p : V × Bool, f p.1 = 2 * ∑ q, f q := by
  rw [Fintype.sum_prod_type, mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [Fintype.sum_bool]; ring

/-- The solutions modulo the vector `e` for extremal data. -/
theorem Extremal.finrank_span_le_deg (hE : Extremal K b r T e β Γ) {n : ℕ} {x : Fin n × V → K} {η : ℝ}
    (h : GoodFor x (fun p => (Γ p).map (K ∙ e).mkQ) (n * b) η) :
    (finrank K (momSol x (fun v => Γ v.2) (fun _ => K ∙ e) (n * b)) : ℝ) ≤ n * ((deg b Γ ⊤ : ℝ) + b) + η * n := by
  obtain ⟨L, hL, h1⟩ := finrank_span_le hE.ne_zero h
  have h2 : deg b Γ L ≤ deg b Γ ⊤ := by rw [← hE.tMax_eq]; exact le_maxDeg b Γ (P := fun L => e ∈ L) hL
  have h3 : ((deg b Γ L : ℤ) : ℝ) ≤ deg b Γ ⊤ := by exact_mod_cast h2
  have h4 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) n)
  have h5 : ((deg b Γ L : ℤ) : ℝ) = ∑ p, (finrank K (L ⊓ Γ p : Submodule K E) : ℝ) - b * finrank K L := by rw [deg]; push_cast; rfl
  rw [h5] at h4
  push_cast at h1
  linarith

/-- The solutions in the kernel of the functional for extremal data, with a slightly smaller degree. -/
theorem Extremal.finrank_ker_le_small (hE : Extremal K b r T e β Γ) {n s k : ℕ} {x : Fin n × V → K} {η : ℝ} (hk : n * b = k + s)
    (hs : s * finrank K E ≤ n) (h : GoodFor x (fun p => Γ p ⊓ LinearMap.ker β) k η) :
    (finrank K (momSol x (fun v => Γ v.2 ⊓ LinearMap.ker β) (fun _ => ⊥) k) : ℝ) ≤ η * n := by
  obtain ⟨L, h1⟩ := h
  refine h1.trans ?_
  set L' : Submodule K E := L ⊓ LinearMap.ker β with hL'
  have h2 : ∀ p, (finrank K (L ⊓ (Γ p ⊓ LinearMap.ker β) : Submodule K E) : ℝ) = finrank K (L' ⊓ Γ p : Submodule K E) := fun p => by
    rw [hL', inf_comm (Γ p), inf_assoc]
  have h3 : (k : ℝ) * finrank K L' ≤ k * finrank K L :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast Submodule.finrank_mono inf_le_left) (Nat.cast_nonneg _)
  have hkR : (n : ℝ) * b = k + s := by exact_mod_cast hk
  have h4 : (n : ℝ) * ∑ p, (finrank K (L' ⊓ Γ p : Submodule K E) : ℝ) - k * finrank K L' ≤ 0 := by
    by_cases h5 : L' = ⊥
    · have h6 : ∀ p, (finrank K (L' ⊓ Γ p : Submodule K E) : ℝ) = 0 := fun p => by rw [h5, bot_inf_eq, finrank_bot, Nat.cast_zero]
      rw [sum_eq_zero fun p _ => h6 p, h5, finrank_bot]; simp
    · have h6 : deg b Γ L' ≤ -1 := by have := hE.ker_neg L' inf_le_right h5; omega
      have h7 : ((deg b Γ L' : ℤ) : ℝ) ≤ -1 := by exact_mod_cast h6
      have h8 : ((deg b Γ L' : ℤ) : ℝ) = ∑ p, (finrank K (L' ⊓ Γ p : Submodule K E) : ℝ) - b * finrank K L' := by rw [deg]; push_cast; rfl
      have h9 : (s : ℝ) * finrank K L' ≤ n := by
        have h10 : s * finrank K L' ≤ n := (Nat.mul_le_mul_left _ (Submodule.finrank_le _)).trans hs
        exact_mod_cast h10
      have h10 := mul_le_mul_of_nonneg_left h7 (Nat.cast_nonneg (α := ℝ) n)
      rw [h8] at h10
      have h11 : (k : ℝ) * finrank K L' = n * (b * finrank K L') - s * finrank K L' := by
        rw [← mul_assoc, hkR]; ring
      rw [h11]
      linarith
  rw [sum_congr rfl fun p _ => h2 p]
  linarith

/-- The lower bound for a row if the moments may lie in larger subspaces. -/
theorem row_lower {n : ℕ} (x : Fin n × V → K) {L : V → Submodule K E}
    (hL : ∀ p : V × Bool, deg b (twistIf e β (twinArc T p) Γ) (L p.1) = gMax b e β Γ (twinArc T p)) (p : V × Bool) (C : ℕ → Submodule K E) (m : ℕ) :
    (n : ℝ) * (gMax b e β Γ (twinArc T p) : ℝ) + n * b * finrank K (L p.1) ≤
      finrank K (momSol x (fun v => twistIf e β (twinArc T p) Γ v.2) C m) +
        ∑ d ∈ range m, ((finrank K (L p.1) : ℝ) - finrank K (L p.1 ⊓ C d : Submodule K E)) := by
  have h1 := sum_finrank_le_momSol x (fun v : Fin n × V => twistIf e β (twinArc T p) Γ v.2) C m (L p.1)
  rw [sum_copies fun q => finrank K (L p.1 ⊓ twistIf e β (twinArc T p) Γ q : Submodule K E)] at h1
  have h3 : finrank K (momSol x (fun v : Fin n × V => L p.1 ⊓ twistIf e β (twinArc T p) Γ v.2) C m) ≤
      finrank K (momSol x (fun v : Fin n × V => twistIf e β (twinArc T p) Γ v.2) C m) :=
    Submodule.finrank_mono (momSol_mono x (fun _ => inf_le_right) le_rfl fun _ _ => le_rfl)
  have h4 : ((n * ∑ q, finrank K (L p.1 ⊓ twistIf e β (twinArc T p) Γ q : Submodule K E) : ℕ) : ℝ) ≤
      ((finrank K (momSol x (fun v : Fin n × V => twistIf e β (twinArc T p) Γ v.2) C m) +
        ∑ d ∈ range m, (finrank K (L p.1) - finrank K (L p.1 ⊓ C d : Submodule K E)) : ℕ) : ℝ) := by
    exact_mod_cast h1.trans (Nat.add_le_add_right h3 _)
  push_cast [Nat.cast_sub (Submodule.finrank_mono (inf_le_left : L p.1 ⊓ C _ ≤ L p.1))] at h4
  have h5 : ((gMax b e β Γ (twinArc T p) : ℤ) : ℝ) =
      ∑ q, (finrank K (L p.1 ⊓ twistIf e β (twinArc T p) Γ q : Submodule K E) : ℝ) - b * finrank K (L p.1) := by
    rw [← hL p, deg]; push_cast; rfl
  rw [h5]
  linarith

theorem stable_arith_ker {N r κ η n s G X f m w sw D₁ : ℝ} (hs : 0 < s) (hn : n = D₁ * s) (hη : η * ((2 * N + 2 * r + 2) * D₁) = 1 / 4)
    (hη0 : 0 ≤ η) (hr : 0 ≤ r) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hD : 0 ≤ D₁)
    (h1 : sw - (2 * r + κ) * w ≤ (G - 2 * r * f - κ * f + η) * n)
    (h2 : n * G + 2 * s * X - 2 * N * (η * n) ≤ sw) (h3 : w ≤ n * f + η * n + s * m) :
    2 * X - (2 * r + κ) * m ≤ 1 / 4 := by
  have h4 : (2 * r + κ) * w ≤ (2 * r + κ) * (n * f + η * n + s * m) := mul_le_mul_of_nonneg_left h3 (by linarith)
  have h5 : s * (2 * X - (2 * r + κ) * m) ≤ (2 * N + 2 * r + κ + 1) * (η * n) := by nlinarith
  have h6 : (2 * N + 2 * r + κ + 1) * (η * n) ≤ (2 * N + 2 * r + 2) * (η * n) :=
    mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hη0 (by rw [hn]; positivity))
  have h7 : (2 * N + 2 * r + 2) * (η * n) = s * (1 / 4) := by rw [hn, ← hη]; ring
  rw [h7] at h6
  exact le_of_mul_le_mul_left (h5.trans h6) hs

/-- **The best subspaces for the rows and the subspaces of the kernel of the functional.** -/
theorem Extremal.sum_inf_le [Infinite K] [Nonempty V] (h2 : (2 : K) = 0) (hV : Fintype.card V = b + r) (hb : 1 ≤ b) (hE : Extremal K b r T e β Γ)
    {L : V → Submodule K E} (hL : ∀ p : V × Bool, deg b (twistIf e β (twinArc T p) Γ) (L p.1) = gMax b e β Γ (twinArc T p))
    {M : Submodule K E} (hM : M ≤ LinearMap.ker β) : ∑ q, finrank K (L q ⊓ M : Submodule K E) ≤ r * finrank K M := by
  set D := finrank K E with hD
  let q : ℕ := Fintype.card V + 2 * D + 2
  have hq : Fintype.card V < q := by omega
  set A : ℝ := (2 * Fintype.card V + 2 * r + 2) * ((D + 1 : ℕ) : ℝ) with hA
  have hA0 : 0 < A := by positivity
  set η : ℝ := 1 / (4 * A) with hη
  have hη0 : 0 < η := by positivity
  let S : Bool → SubspaceSystem K V := fun i => if i then ⟨E ⧸ K ∙ e, fun p => (Γ p).map (K ∙ e).mkQ⟩ else ⟨E, fun p => Γ p ⊓ LinearMap.ker β⟩
  obtain ⟨n₀, hn₀⟩ := exists_points h2 hV hb hE hq S hη0
  let s : ℕ := n₀ + 1
  let n : ℕ := (D + 1) * s
  have hn0 : 0 < n := by positivity
  have hsn : s ≤ n := Nat.le_mul_of_pos_left s (Nat.succ_pos D)
  have hnb : s ≤ n * b := hsn.trans (Nat.le_mul_of_pos_right n hb)
  obtain ⟨k, hk⟩ : ∃ k, n * b = k + s := ⟨n * b - s, by omega⟩
  have hbN : n * b ≤ n * Fintype.card V := Nat.mul_le_mul_left _ (by omega)
  obtain ⟨x, hx, hW, hgood⟩ := hn₀ n (by have : n₀ ≤ s := Nat.le_succ _; omega) hn0 (fun i => if i then n * b else k) (by
    intro i; cases i
    · exact (by omega : k ≤ n * b).trans hbN
    · exact hbN)
  have hg1 : GoodFor x (fun p => (Γ p).map (K ∙ e).mkQ) (n * b) η := hgood true
  have hg2 : GoodFor x (fun p => Γ p ⊓ LinearMap.ker β) k η := hgood false
  let C : ℕ → Submodule K E := fun d => if d < k then ⊥ else M
  have hC1 : ∀ d, d < k → C d = ⊥ := fun d h => ite_eq_left h
  have hC2 : ∀ d, ¬d < k → C d = M := fun d h => ite_eq_right h
  set W := dataSpace x (n * b) e β (fun v => Γ v.2) C (n * b) with hWdef
  have hWle : W ≤ codeDual x (n * b) := dataSpace_le_codeDual hE.apply_eq_zero fun d _ => by
    change (if d < k then ⊥ else M) ≤ _
    split_ifs
    · exact bot_le
    · exact hM
  -- the dimension
  have h3 : (finrank K W : ℝ) ≤ n * ((deg b Γ ⊤ : ℝ) + b) + η * n + s * finrank K M := by
    have h4 := finrank_dataSpace_relax (x := x) (nb := n * b) (e := e) (β := β) (G := fun v : Fin n × V => Γ v.2) C
    have h5 : ∑ d ∈ range (n * b), finrank K (C d) = s * finrank K M := by
      have h6 : ∀ d, finrank K (C d) = if d < k then 0 else finrank K M := fun d => by
        by_cases h : d < k
        · rw [hC1 d h, ite_eq_left h, finrank_bot]
        · rw [hC2 d h, ite_eq_right h]
      rw [sum_congr rfl fun d _ => h6 d, hk, sum_range_ite, mul_zero, zero_add]
    rw [h5] at h4
    have h6 := finrank_dataSpace_add (x := x) (nb := n * b) (G := fun v : Fin n × V => Γ v.2) (β := β) hE.ne_zero
    have h7 := hE.finrank_span_le_deg hg1
    have h8 : (finrank K W : ℝ) ≤ finrank K (momSol x (fun v : Fin n × V => Γ v.2) (fun _ => K ∙ e) (n * b)) + s * finrank K M := by
      exact_mod_cast h4.trans (Nat.add_le_add_right (by omega) _)
    linarith
  -- the rows
  have h4 : ∀ p : V × Bool, (n : ℝ) * (gMax b e β Γ (twinArc T p) : ℝ) + s * finrank K (L p.1 ⊓ M : Submodule K E) - η * n ≤
      finrank K (W ⊓ LinearMap.ker (localMap x (n * b) (fun p (s : Fin n × V) => twinArc T p s.2) p) : Submodule K (Fin (n * b) ⊕ (Fin n × V) → K)) := by
    intro p
    have h5 := row_lower x hL p C (n * b)
    have h6 : ∑ d ∈ range (n * b), ((finrank K (L p.1) : ℝ) - finrank K (L p.1 ⊓ C d : Submodule K E)) =
        n * b * finrank K (L p.1) - s * finrank K (L p.1 ⊓ M : Submodule K E) := by
      have h7 : ∀ d, (finrank K (L p.1 ⊓ C d : Submodule K E) : ℝ) = ((if d < k then 0 else finrank K (L p.1 ⊓ M : Submodule K E) : ℕ) : ℝ) := fun d => by
        by_cases h : d < k
        · rw [hC1 d h, ite_eq_left h, inf_bot_eq, finrank_bot]
        · rw [hC2 d h, ite_eq_right h]
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sum_congr rfl fun d _ => h7 d, ← Nat.cast_sum, hk, sum_range_ite, ← hk]
      push_cast; ring
    have h7 : finrank K (momSol x (fun v : Fin n × V => twistIf e β (twinArc T p) Γ v.2) C (n * b)) ≤
        finrank K (W ⊓ LinearMap.ker (localMap x (n * b) (fun p (s : Fin n × V) => twinArc T p s.2) p) : Submodule K (Fin (n * b) ⊕ (Fin n × V) → K)) +
          finrank K (momSol x (fun v : Fin n × V => Γ v.2 ⊓ LinearMap.ker β) C (n * b)) :=
      finrank_momSol_twist_le (x := x) (nb := n * b) (G := fun v : Fin n × V => Γ v.2) h2 hE.apply_eq_zero
        (fun p (s : Fin n × V) => twinArc T p s.2) p le_rfl fun d h8 h9 => absurd h9 (by omega)
    have h8 : finrank K (momSol x (fun v : Fin n × V => Γ v.2 ⊓ LinearMap.ker β) C (n * b)) ≤
        finrank K (momSol x (fun v : Fin n × V => Γ v.2 ⊓ LinearMap.ker β) (fun _ => ⊥) k) :=
      Submodule.finrank_mono (momSol_mono x (fun _ => le_rfl) (by omega) fun d hd => le_of_eq (ite_eq_left hd))
    have h9 := hE.finrank_ker_le_small hk (by rw [mul_comm]; exact Nat.mul_le_mul_right _ (Nat.le_succ D)) hg2
    have h10 : (finrank K (momSol x (fun v : Fin n × V => twistIf e β (twinArc T p) Γ v.2) C (n * b)) : ℝ) ≤
        finrank K (W ⊓ LinearMap.ker (localMap x (n * b) (fun p (s : Fin n × V) => twinArc T p s.2) p) : Submodule K (Fin (n * b) ⊕ (Fin n × V) → K)) +
          finrank K (momSol x (fun v : Fin n × V => Γ v.2 ⊓ LinearMap.ker β) (fun _ => ⊥) k) := by
      exact_mod_cast h7.trans (Nat.add_le_add_left h8 _)
    rw [h6] at h5
    linarith
  -- the comparison
  have h5 := hW 1 le_rfl W hWle
  have h6 := sum_le_sum fun p (_ : p ∈ univ) => h4 p
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_prod_bool fun q => (finrank K (L q ⊓ M : Submodule K E) : ℝ), sum_const, card_univ,
    Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul] at h6
  have hs' : (0 : ℝ) < s := by exact_mod_cast Nat.succ_pos n₀
  have hn' : (n : ℝ) = ((D + 1 : ℕ) : ℝ) * s := by push_cast [n]; ring
  have hq' : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hψ : (psiVal b r T e β Γ : ℝ) = ∑ p : V × Bool, (gMax b e β Γ (twinArc T p) : ℝ) - 2 * r * ((deg b Γ ⊤ : ℝ) + b) := by
    rw [hE.psiVal_eq]; push_cast; rfl
  have hf : (fVal b e β Γ : ℝ) = (deg b Γ ⊤ : ℝ) + b := by rw [hE.fVal_eq]; push_cast; rfl
  have h7 : 2 * (∑ q, (finrank K (L q ⊓ M : Submodule K E) : ℝ)) - (2 * r + ((1 : ℕ) : ℝ) / q) * finrank K M ≤ 1 / 4 := by
    refine stable_arith_ker (N := Fintype.card V) (r := r) (η := η) (n := n) (s := s) (G := ∑ p : V × Bool, (gMax b e β Γ (twinArc T p) : ℝ))
      (f := (deg b Γ ⊤ : ℝ) + b) (w := finrank K W) (D₁ := ((D + 1 : ℕ) : ℝ)) hs' hn' ?_ hη0.le (Nat.cast_nonneg r) (by positivity) ?_ (Nat.cast_nonneg _)
      (h5.trans (le_of_eq ?_)) ?_ h3
    · rw [hη, ← hA]; field_simp
    · rw [Nat.cast_one, div_le_one hq']; exact_mod_cast (by omega : 1 ≤ q)
    · rw [hψ, hf]
    · push_cast at h6; linarith
  have h8 : ((1 : ℕ) : ℝ) / q * finrank K M ≤ 1 / 2 := by
    have h9 : finrank K M ≤ D := Submodule.finrank_le M
    have h10 : 2 * (finrank K M : ℝ) ≤ q := by exact_mod_cast (by omega : 2 * finrank K M ≤ q)
    rw [Nat.cast_one, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hq' two_pos]
    linarith
  have h9 : ((2 * ∑ q, finrank K (L q ⊓ M : Submodule K E) : ℕ) : ℝ) < ((2 * (r * finrank K M) + 1 : ℕ) : ℝ) := by push_cast; linarith
  have h10 : 2 * ∑ q, finrank K (L q ⊓ M : Submodule K E) < 2 * (r * finrank K M) + 1 := by exact_mod_cast h9
  omega

theorem stable_arith_top {N r κ η n s G Y f δ w sw D₁ : ℝ} (hs : 0 < s) (hn : n = D₁ * s) (hη : η * ((2 * N + 2 * r + 2) * D₁) = κ / 2)
    (hη0 : 0 ≤ η) (hr : 0 ≤ r) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 1) (hD : 0 ≤ D₁)
    (h1 : sw - (2 * r + κ) * w ≤ (G - 2 * r * f - κ * f + η) * n)
    (h2 : n * G - 2 * s * Y - 2 * N * (η * n) ≤ sw) (h3 : w ≤ n * f - s * δ + η * n) :
    (2 * r + κ) * δ - 2 * Y ≤ κ / 2 := by
  have h4 : (2 * r + κ) * w ≤ (2 * r + κ) * (n * f - s * δ + η * n) := mul_le_mul_of_nonneg_left h3 (by linarith)
  have h5 : s * ((2 * r + κ) * δ - 2 * Y) ≤ (2 * N + 2 * r + κ + 1) * (η * n) := by nlinarith
  have h6 : (2 * N + 2 * r + κ + 1) * (η * n) ≤ (2 * N + 2 * r + 2) * (η * n) :=
    mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hη0 (by rw [hn]; positivity))
  have h7 : (2 * N + 2 * r + 2) * (η * n) = s * (κ / 2) := by rw [hn, ← hη]; ring
  rw [h7] at h6
  exact le_of_mul_le_mul_left (h5.trans h6) hs

/-- **The best subspaces for the rows and the subspaces that contain the vector.** -/
theorem Extremal.lt_sum_quotient [Infinite K] [Nonempty V] (h2 : (2 : K) = 0) (hV : Fintype.card V = b + r) (hb : 1 ≤ b) (hr : 1 ≤ r)
    (hE : Extremal K b r T e β Γ) {L : V → Submodule K E}
    (hL : ∀ p : V × Bool, deg b (twistIf e β (twinArc T p) Γ) (L p.1) = gMax b e β Γ (twinArc T p))
    {X : Submodule K E} (hX : e ∈ X) (hXtop : X ≠ ⊤) :
    (r : ℤ) * ((finrank K E : ℤ) - finrank K X) < ∑ q, ((finrank K (L q) : ℤ) - finrank K (L q ⊓ X : Submodule K E)) := by
  set D := finrank K E with hD
  let q : ℕ := Fintype.card V + 1
  have hq : Fintype.card V < q := Nat.lt_succ_self _
  have hq' : (0 : ℝ) < q := by exact_mod_cast Nat.succ_pos (Fintype.card V)
  set A : ℝ := (2 * Fintype.card V + 2 * r + 2) * ((D + 1 : ℕ) : ℝ) with hA
  have hA0 : 0 < A := by positivity
  set η : ℝ := 1 / (2 * q * A) with hη
  have hη0 : 0 < η := by positivity
  let S : Bool → SubspaceSystem K V := fun i => if i then ⟨E ⧸ K ∙ e, fun p => (Γ p).map (K ∙ e).mkQ⟩ else ⟨E, fun p => Γ p ⊓ LinearMap.ker β⟩
  obtain ⟨n₀, hn₀⟩ := exists_points h2 hV hb hE hq S hη0
  let s : ℕ := n₀ + 1
  let n : ℕ := (D + 1) * s
  have hn0 : 0 < n := by positivity
  have hsn : s ≤ n := Nat.le_mul_of_pos_left s (Nat.succ_pos D)
  have hbN : n * b ≤ n * Fintype.card V := Nat.mul_le_mul_left _ (by omega)
  have hbsN : n * b + s ≤ n * Fintype.card V := by
    calc n * b + s ≤ n * b + n := Nat.add_le_add_left hsn _
      _ = n * (b + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  obtain ⟨x, hx, hW, hgood⟩ := hn₀ n (by have : n₀ ≤ s := Nat.le_succ _; omega) hn0 (fun i => if i then n * b + s else n * b) (by
    intro i; cases i
    · exact hbN
    · exact hbsN)
  have hg1 : GoodFor x (fun p => (Γ p).map (K ∙ e).mkQ) (n * b + s) η := hgood true
  have hg2 : GoodFor x (fun p => Γ p ⊓ LinearMap.ker β) (n * b) η := hgood false
  let C : ℕ → Submodule K E := fun d => if d < n * b then ⊥ else X
  have hC1 : ∀ d, d < n * b → C d = ⊥ := fun d h => ite_eq_left h
  have hC2 : ∀ d, ¬d < n * b → C d = X := fun d h => ite_eq_right h
  set W := dataSpace x (n * b) e β (fun v => Γ v.2) C (n * b + s) with hWdef
  have hWle : W ≤ codeDual x (n * b) := dataSpace_le_codeDual hE.apply_eq_zero fun d hd => by rw [hC1 d hd]; exact bot_le
  have hspan : K ∙ e ≤ X := (Submodule.span_singleton_le_iff_mem _ _).mpr hX
  have hX1 : 1 ≤ finrank K X := by rw [← finrank_span_singleton (K := K) hE.ne_zero]; exact Submodule.finrank_mono hspan
  have hsD : (s : ℝ) * D ≤ n := by exact_mod_cast (by rw [mul_comm]; exact Nat.mul_le_mul_right _ (Nat.le_succ D) : s * D ≤ n)
  -- the dimension
  have h3 : (finrank K W : ℝ) ≤ n * ((deg b Γ ⊤ : ℝ) + b) - s * ((D : ℝ) - finrank K X) + η * n := by
    have h4 := finrank_dataSpace_le_momSol (x := x) (nb := n * b) (e := e) (β := β) (G := fun v : Fin n × V => Γ v.2) hE.ne_zero (C := C)
      (m := n * b + s) hC1
    have h5 := finrank_momSol_relax x (fun v : Fin n × V => Γ v.2) (C := fun _ => K ∙ e) (C' := fun d => if d < n * b then K ∙ e else C d)
      (m := n * b + s) (fun d _ => by
        by_cases h : d < n * b
        · rw [ite_eq_left h]
        · rw [ite_eq_right h, hC2 d h]; exact hspan)
    have h6 : ∑ d ∈ range (n * b + s), (finrank K (if d < n * b then K ∙ e else C d : Submodule K E) - finrank K (K ∙ e)) = s * (finrank K X - 1) := by
      have h7 : ∀ d, finrank K (if d < n * b then K ∙ e else C d : Submodule K E) - finrank K (K ∙ e) = if d < n * b then 0 else finrank K X - 1 := by
        intro d
        by_cases h : d < n * b
        · rw [ite_eq_left h, ite_eq_left h, Nat.sub_self]
        · rw [ite_eq_right h, ite_eq_right h, hC2 d h, finrank_span_singleton hE.ne_zero]
      rw [sum_congr rfl fun d _ => h7 d, sum_range_ite, mul_zero, zero_add]
    rw [h6] at h5
    obtain ⟨L₀, hL₀, h7⟩ := finrank_span_le hE.ne_zero hg1
    have h8 : (finrank K W : ℝ) ≤ finrank K (momSol x (fun v : Fin n × V => Γ v.2) (fun _ => K ∙ e) (n * b + s)) + s * ((finrank K X : ℝ) - 1) := by
      have h9 : ((finrank K W : ℕ) : ℝ) ≤
          ((finrank K (momSol x (fun v : Fin n × V => Γ v.2) (fun _ => K ∙ e) (n * b + s)) + s * (finrank K X - 1) : ℕ) : ℝ) := by
        exact_mod_cast h4.trans h5
      push_cast [Nat.cast_sub hX1] at h9
      exact h9
    have h9 : ((deg b Γ L₀ : ℤ) : ℝ) = ∑ p, (finrank K (L₀ ⊓ Γ p : Submodule K E) : ℝ) - b * finrank K L₀ := by rw [deg]; push_cast; rfl
    have h10 : (n : ℝ) * (deg b Γ L₀ : ℝ) - s * ((finrank K L₀ : ℝ) - 1) ≤ n * (deg b Γ ⊤ : ℝ) - s * ((D : ℝ) - 1) := by
      by_cases h11 : L₀ = ⊤
      · rw [h11, finrank_top]
      · have h12 : deg b Γ L₀ ≤ deg b Γ ⊤ - 1 := by have := hE.lt_top L₀ hL₀ h11; omega
        have h13 : ((deg b Γ L₀ : ℤ) : ℝ) ≤ deg b Γ ⊤ - 1 := by exact_mod_cast h12
        have h14 := mul_le_mul_of_nonneg_left h13 (Nat.cast_nonneg (α := ℝ) n)
        have h15 : (0 : ℝ) ≤ s * finrank K L₀ := by positivity
        linarith
    push_cast at h7
    have h11 : (n : ℝ) * ∑ p, (finrank K (L₀ ⊓ Γ p : Submodule K E) : ℝ) - (n * b + s) * ((finrank K L₀ : ℝ) - 1) =
        n * (deg b Γ L₀ : ℝ) - s * ((finrank K L₀ : ℝ) - 1) + n * b := by rw [h9]; ring
    rw [h11] at h7
    linarith
  -- the rows
  have h4 : ∀ p : V × Bool, (n : ℝ) * (gMax b e β Γ (twinArc T p) : ℝ) - s * ((finrank K (L p.1) : ℝ) - finrank K (L p.1 ⊓ X : Submodule K E)) - η * n ≤
      finrank K (W ⊓ LinearMap.ker (localMap x (n * b) (fun p (s : Fin n × V) => twinArc T p s.2) p) : Submodule K (Fin (n * b) ⊕ (Fin n × V) → K)) := by
    intro p
    have h5 := row_lower x hL p C (n * b + s)
    have h6 : ∑ d ∈ range (n * b + s), ((finrank K (L p.1) : ℝ) - finrank K (L p.1 ⊓ C d : Submodule K E)) =
        n * b * finrank K (L p.1) + s * ((finrank K (L p.1) : ℝ) - finrank K (L p.1 ⊓ X : Submodule K E)) := by
      have h7 : ∀ d, (finrank K (L p.1 ⊓ C d : Submodule K E) : ℝ) = ((if d < n * b then 0 else finrank K (L p.1 ⊓ X : Submodule K E) : ℕ) : ℝ) := fun d => by
        by_cases h : d < n * b
        · rw [hC1 d h, ite_eq_left h, inf_bot_eq, finrank_bot]
        · rw [hC2 d h, ite_eq_right h]
      rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sum_congr rfl fun d _ => h7 d, ← Nat.cast_sum, sum_range_ite]
      push_cast; ring
    have h7 : finrank K (momSol x (fun v : Fin n × V => twistIf e β (twinArc T p) Γ v.2) C (n * b + s)) ≤
        finrank K (W ⊓ LinearMap.ker (localMap x (n * b) (fun p (s : Fin n × V) => twinArc T p s.2) p) : Submodule K (Fin (n * b) ⊕ (Fin n × V) → K)) +
          finrank K (momSol x (fun v : Fin n × V => Γ v.2 ⊓ LinearMap.ker β) C (n * b + s)) :=
      finrank_momSol_twist_le (x := x) (nb := n * b) (G := fun v : Fin n × V => Γ v.2) h2 hE.apply_eq_zero
        (fun p (s : Fin n × V) => twinArc T p s.2) p (Nat.le_add_right _ _) fun d h8 _ => by rw [hC2 d (by omega)]; exact hX
    have h8 : finrank K (momSol x (fun v : Fin n × V => Γ v.2 ⊓ LinearMap.ker β) C (n * b + s)) ≤
        finrank K (momSol x (fun v : Fin n × V => Γ v.2 ⊓ LinearMap.ker β) (fun _ => ⊥) (n * b)) :=
      Submodule.finrank_mono (momSol_mono x (fun _ => le_rfl) (Nat.le_add_right _ _) fun d hd => le_of_eq (hC1 d hd))
    have h9 := finrank_ker_le hg2
    rw [hE.zMax_eq, Int.cast_zero, mul_zero, zero_add] at h9
    have h10 : (finrank K (momSol x (fun v : Fin n × V => twistIf e β (twinArc T p) Γ v.2) C (n * b + s)) : ℝ) ≤
        finrank K (W ⊓ LinearMap.ker (localMap x (n * b) (fun p (s : Fin n × V) => twinArc T p s.2) p) : Submodule K (Fin (n * b) ⊕ (Fin n × V) → K)) +
          finrank K (momSol x (fun v : Fin n × V => Γ v.2 ⊓ LinearMap.ker β) (fun _ => ⊥) (n * b)) := by
      exact_mod_cast h7.trans (Nat.add_le_add_left h8 _)
    rw [h6] at h5
    linarith
  -- the comparison
  have h5 := hW 1 le_rfl W hWle
  have h6 := sum_le_sum fun p (_ : p ∈ univ) => h4 p
  rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
    sum_prod_bool fun q => (finrank K (L q) : ℝ) - finrank K (L q ⊓ X : Submodule K E), sum_const, card_univ,
    Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul] at h6
  have hs' : (0 : ℝ) < s := by exact_mod_cast Nat.succ_pos n₀
  have hn' : (n : ℝ) = ((D + 1 : ℕ) : ℝ) * s := by push_cast [n]; ring
  have hψ : (psiVal b r T e β Γ : ℝ) = ∑ p : V × Bool, (gMax b e β Γ (twinArc T p) : ℝ) - 2 * r * ((deg b Γ ⊤ : ℝ) + b) := by
    rw [hE.psiVal_eq]; push_cast; rfl
  have hf : (fVal b e β Γ : ℝ) = (deg b Γ ⊤ : ℝ) + b := by rw [hE.fVal_eq]; push_cast; rfl
  have h7 : (2 * r + ((1 : ℕ) : ℝ) / q) * ((D : ℝ) - finrank K X) - 2 * (∑ q, ((finrank K (L q) : ℝ) - finrank K (L q ⊓ X : Submodule K E))) ≤
      ((1 : ℕ) : ℝ) / q / 2 := by
    refine stable_arith_top (N := Fintype.card V) (r := r) (η := η) (n := n) (s := s) (G := ∑ p : V × Bool, (gMax b e β Γ (twinArc T p) : ℝ))
      (f := (deg b Γ ⊤ : ℝ) + b) (w := finrank K W) (D₁ := ((D + 1 : ℕ) : ℝ)) hs' hn' ?_ hη0.le (Nat.cast_nonneg r) (by positivity) ?_ (Nat.cast_nonneg _)
      (h5.trans (le_of_eq ?_)) ?_ h3
    · rw [hη, ← hA, Nat.cast_one]; field_simp
    · rw [Nat.cast_one, div_le_one hq']; exact_mod_cast (by omega : 1 ≤ q)
    · rw [hψ, hf]
    · push_cast at h6; linarith
  have h8 : finrank K X + 1 ≤ D := Submodule.finrank_lt hXtop
  have h9 : (1 : ℝ) ≤ (D : ℝ) - finrank K X := by
    have : ((finrank K X + 1 : ℕ) : ℝ) ≤ D := by exact_mod_cast h8
    push_cast at this; linarith
  have h10 : ((1 : ℕ) : ℝ) / q ≤ ((1 : ℕ) : ℝ) / q * ((D : ℝ) - finrank K X) := le_mul_of_one_le_right (by positivity) h9
  have h11 : (0 : ℝ) < ((1 : ℕ) : ℝ) / q := by rw [Nat.cast_one]; positivity
  have h12 : (r : ℝ) * ((D : ℝ) - finrank K X) < ∑ q, ((finrank K (L q) : ℝ) - finrank K (L q ⊓ X : Submodule K E)) := by linarith
  exact_mod_cast h12

end Stable

end OddCrossing
