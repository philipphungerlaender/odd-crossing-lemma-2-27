import OddCrossing.Pairs.StarRank

/-! **Common points for several tournaments.** The vertices of finitely many tournaments belong to one finite set. Then there are points for many
copies of the elements of this set such that the inequality for the subspaces holds for all tournaments. -/

set_option linter.unusedSectionVars false

noncomputable section
open Finset Module
open scoped Classical BigOperators

namespace OddCrossing

section Extend

variable {K V V' E : Type} [Field K] [AddCommGroup E] [Module K E]

/-- The subspaces for a larger set of types. The new subspaces are zero. -/
def extendSub (g : V' → V) (Γ : V' → Submodule K E) (y : V) : Submodule K E := if h : ∃ u, g u = y then Γ h.choose else ⊥

theorem extendSub_apply {g : V' → V} (hg : Function.Injective g) (Γ : V' → Submodule K E) (u : V') : extendSub g Γ (g u) = Γ u := by
  have h : ∃ u', g u' = g u := ⟨u, rfl⟩
  rw [extendSub, dite_eq_left h, hg h.choose_spec]

theorem extendSub_eq_bot {g : V' → V} {y : V} (h : ¬∃ u, g u = y) (Γ : V' → Submodule K E) : extendSub g Γ y = ⊥ := dite_eq_right h

/-- Good points for the larger set of types are good points for the smaller one. -/
theorem GoodFor.comap [Fintype V] [Fintype V'] [FiniteDimensional K E] {n : ℕ} {x : Fin n × V → K} {g : V' → V} (hg : Function.Injective g)
    {Γ : V' → Submodule K E} {k : ℕ} {ε : ℝ} (h : GoodFor x (extendSub g Γ) k ε) : GoodFor (fun s : Fin n × V' => x (s.1, g s.2)) Γ k ε := by
  obtain ⟨L, hL⟩ := h
  refine ⟨L, ?_⟩
  let G : Fin n × V' → Fin n × V := fun s => (s.1, g s.2)
  have hG : Function.Injective G := fun s s' h => Prod.ext (Prod.mk.inj h).1 (hg (Prod.mk.inj h).2)
  have hne : ∀ s : Fin n × V, (¬∃ u, G u = s) → ¬∃ u, g u = s.2 := fun s h ⟨u, hu⟩ => h ⟨(s.1, u), Prod.ext rfl hu⟩
  have h1 : ∑ p, (finrank K (L ⊓ Γ p : Submodule K E) : ℝ) = ∑ p, (finrank K (L ⊓ extendSub g Γ p : Submodule K E) : ℝ) :=
    Fintype.sum_of_injective g hg _ _ (fun y hy => by rw [extendSub_eq_bot hy, inf_bot_eq, finrank_bot, Nat.cast_zero]) fun u => by
      rw [extendSub_apply hg]
  have h2 : momSol (fun s : Fin n × V' => x (s.1, g s.2)) (fun v => Γ v.2) (fun _ => ⊥) k ≤
      (momSol x (fun v => extendSub g Γ v.2) (fun _ => ⊥) k).map (LinearMap.funLeft K E G) := by
    intro u hu
    rw [mem_momSol] at hu
    refine ⟨Function.extend G u 0, mem_momSol.mpr ⟨fun s => ?_, fun d hd => ?_⟩, funext fun s => ?_⟩
    · by_cases h : ∃ u, G u = s
      · obtain ⟨u', rfl⟩ := h
        rw [hG.extend_apply]
        change u u' ∈ extendSub g Γ (g u'.2)
        rw [extendSub_apply hg]
        exact hu.1 u'
      · rw [Function.extend_apply' _ _ _ h]
        exact Submodule.zero_mem _
    · have h3 := hu.2 d hd
      rw [Submodule.mem_bot] at h3 ⊢
      rw [← h3]
      exact (Fintype.sum_of_injective G hG _ _ (fun s hs => by rw [Function.extend_apply' _ _ _ hs, Pi.zero_apply, smul_zero]) fun u' => by
        rw [hG.extend_apply]).symm
    · rw [LinearMap.funLeft_apply]
      exact hG.extend_apply _ _ _
  have h3 : (finrank K (momSol (fun s : Fin n × V' => x (s.1, g s.2)) (fun v => Γ v.2) (fun _ => ⊥) k) : ℝ) ≤
      finrank K (momSol x (fun v => extendSub g Γ v.2) (fun _ => ⊥) k) := by
    exact_mod_cast (Submodule.finrank_mono h2).trans (Submodule.finrank_map_le _ _)
  rw [h1]
  exact h3.trans hL

end Extend

/-- A positive number that is at most every number of a finite family of positive numbers. -/
theorem exists_pos_le {ι : Type} [Fintype ι] {ε : ι → ℝ} (h : ∀ i, 0 < ε i) : ∃ δ, 0 < δ ∧ ∀ i, δ ≤ ε i := by
  have h1 : 0 ≤ ∑ i, 1 / ε i := sum_nonneg fun i _ => (one_div_pos.mpr (h i)).le
  refine ⟨1 / (1 + ∑ i, 1 / ε i), by positivity, fun i => ?_⟩
  have h2 : 1 / ε i ≤ ∑ i, 1 / ε i := single_le_sum (f := fun i => 1 / ε i) (fun i _ => (one_div_pos.mpr (h i)).le) (mem_univ i)
  rw [div_le_iff₀ (by positivity)]
  have h3 : ε i * (1 / ε i) = 1 := mul_one_div_cancel (h i).ne'
  nlinarith [h i, mul_le_mul_of_nonneg_left h2 (h i).le]

section Common

variable {K A B : Type} [Field K] [Infinite K] [Fintype A] [Fintype B] [Nonempty B] {V : A → Type} [∀ v, Fintype (V v)] {r : ℕ}

/-- **Common points for the second group of copies.** -/
theorem exists_common_points (h2 : (2 : K) = 0) {g : ∀ v, V v → B} (hg : ∀ v, Function.Injective (g v)) {T : ∀ v, V v → V v → Prop}
    (hT : ∀ v, IsTournament (T v)) (hr : 1 ≤ r) {θ : ℝ} (hθ : 0 < θ) :
    ∃ (n : ℕ) (x : Fin n × B → K), 0 < n ∧ Function.Injective x ∧ ∀ v, r < Fintype.card (V v) →
      ∀ W ≤ codeDual (fun s : Fin n × V v => x (s.1, g v s.2)) (n * (Fintype.card (V v) - r)),
        ∑ p : V v × Bool, (finrank K (W ⊓ LinearMap.ker (localMap (fun s : Fin n × V v => x (s.1, g v s.2)) (n * (Fintype.card (V v) - r))
          (fun p (s : Fin n × V v) => twinArc (T v) p s.2) p) : Submodule K (Fin (n * (Fintype.card (V v) - r)) ⊕ (Fin n × V v) → K)) : ℝ) -
            2 * r * finrank K W ≤ θ * n := by
  -- a finite family of systems for every tournament
  have h1 : ∀ v : {v // r < Fintype.card (V v)}, ∃ (ι : Type) (_ : Fintype ι) (S : ι → SubspaceSystem K (V v.val)) (ε : ℝ), 0 < ε ∧
      ∀ n : ℕ, 0 < n → ∀ x : Fin n × V v.val → K, Function.Injective x → (∀ i, GoodFor x (S i).Γ (n * (Fintype.card (V v.val) - r)) ε) →
        ∀ W ≤ codeDual x (n * (Fintype.card (V v.val) - r)),
          ∑ p : V v.val × Bool, (finrank K (W ⊓ LinearMap.ker (localMap x (n * (Fintype.card (V v.val) - r))
            (fun p (s : Fin n × V v.val) => twinArc (T v.val) p s.2) p) : Submodule K (Fin (n * (Fintype.card (V v.val) - r)) ⊕ (Fin n × V v.val) → K)) : ℝ) -
              2 * r * finrank K W ≤ θ * n := by
    intro v
    have hv := v.property
    have hne : Nonempty (V v.val) := Fintype.card_pos_iff.mp (by omega)
    have hV : Fintype.card (V v.val) = (Fintype.card (V v.val) - r) + r := by omega
    obtain ⟨ι, hι, S, ε, hε, h3⟩ := exists_family (K := K) h2 hV (by omega) (T v.val) (q := 1) (κ₁ := 0) le_rfl (Nat.zero_le 1) (m₀ := 0) le_rfl
      (fun E _ _ _ e β Γ he hβ => by
        have h4 : (psiVal (Fintype.card (V v.val) - r) r (T v.val) e β Γ : ℝ) ≤ 0 := by
          exact_mod_cast psiVal_nonpos h2 hV (by omega) hr (hT v.val) E e β Γ he hβ
        simpa using h4) hθ
    exact ⟨ι, hι, S, ε, hε, fun n hn x hx hgood W hW => by simpa using h3 n hn x hx hgood W hW⟩
  choose ι hι S ε hε h3 using h1
  obtain ⟨δ, hδ, hδε⟩ := exists_pos_le hε
  let S' : (Σ v, ι v) → SubspaceSystem K B := fun i => ⟨(S i.1 i.2).E, extendSub (g i.1.val) (S i.1 i.2).Γ⟩
  obtain ⟨n₀, hn₀⟩ := exists_nodes S' hδ
  obtain ⟨x, hx, hgood⟩ := hn₀ (n₀ + 1) (Nat.le_succ _) (fun i => (n₀ + 1) * (Fintype.card (V i.1.val) - r)) fun i =>
    Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans (Fintype.card_le_of_injective _ (hg i.1.val)))
  refine ⟨n₀ + 1, x, Nat.succ_pos _, hx, fun v hv => h3 ⟨v, hv⟩ (n₀ + 1) (Nat.succ_pos _) _ (fun s s' h => ?_) fun i => ?_⟩
  · have h4 := Prod.mk.inj (hx h)
    exact Prod.ext h4.1 (hg v h4.2)
  · have h4 : GoodFor x (extendSub (g v) (S ⟨v, hv⟩ i).Γ) ((n₀ + 1) * (Fintype.card (V v) - r)) δ := hgood ⟨⟨v, hv⟩, i⟩
    exact (h4.comap (hg v)).mono (hδε _)

/-- **Common points for the first group of copies.** The two kinds of copies can be numbered in a different way for every edge. -/
theorem exists_common_points' {g : ∀ v, V v → B} (hg : ∀ v, Function.Injective (g v)) {G : ∀ v, V v × Bool → B × Bool}
    (hG : ∀ v, Function.Injective (G v)) (T : ∀ v, V v → V v → Prop) {n : ℕ} (x : Fin n × B → K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : ℕ) (t : Fin s × (B × Bool) → K), 0 < s ∧ Function.Injective t ∧ ∀ v, r < Fintype.card (V v) →
      GoodFor (fun i : Fin s × (V v × Bool) => t (i.1, G v i.2))
        (dualRowSpace (fun s : Fin n × V v => x (s.1, g v s.2)) (Fintype.card (V v) - r) (T v)) (s * (2 * r)) ε := by
  let S : {v // r < Fintype.card (V v)} → SubspaceSystem K (B × Bool) := fun v =>
    ⟨Fin (n * (Fintype.card (V v.val) - r)) ⊕ (Fin n × V v.val) → K,
      extendSub (G v.val) (dualRowSpace (fun s : Fin n × V v.val => x (s.1, g v.val s.2)) (Fintype.card (V v.val) - r) (T v.val))⟩
  obtain ⟨n₀, hn₀⟩ := exists_nodes S hε
  obtain ⟨t, ht, hgood⟩ := hn₀ (n₀ + 1) (Nat.le_succ _) (fun _ => (n₀ + 1) * (2 * r)) fun v => by
    refine Nat.mul_le_mul_left _ ?_
    rw [Fintype.card_prod, Fintype.card_bool]
    have h1 := v.property.le.trans (Fintype.card_le_of_injective _ (hg v.val))
    omega
  refine ⟨n₀ + 1, t, Nat.succ_pos _, ht, fun v hv => ?_⟩
  have h4 : GoodFor t (extendSub (G v) (dualRowSpace (fun s : Fin n × V v => x (s.1, g v s.2)) (Fintype.card (V v) - r) (T v))) ((n₀ + 1) * (2 * r)) ε :=
    hgood ⟨v, hv⟩
  exact h4.comap (hG v)

end Common

end OddCrossing
