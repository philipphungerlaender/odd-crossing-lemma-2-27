import OddCrossing.Tournament.StableRows

/-! **The extremal data embed into all data with the same excess.** The subspaces of the dual space for two such data have an intersection of almost
the full dimension of the smaller one, and the intersection comes from constant data in the product of the two spaces. -/

set_option linter.unusedSectionVars false

noncomputable section
open Finset Module
open scoped Classical BigOperators

namespace OddCrossing

section Glue

variable {K V E E' : Type} [Field K] [Fintype V] [AddCommGroup E] [Module K E] [FiniteDimensional K E] [AddCommGroup E'] [Module K E']
  [FiniteDimensional K E'] {e : E} {β : E →ₗ[K] K} {Γ : V → Submodule K E} {e' : E'} {β' : E' →ₗ[K] K} {Γ' : V → Submodule K E'}
  {b r : ℕ} {T : V → V → Prop}

/-- The subspaces of the glued data. -/
def glue (β : E →ₗ[K] K) (β' : E' →ₗ[K] K) (Γ : V → Submodule K E) (Γ' : V → Submodule K E') (p : V) : Submodule K (E × E') :=
  (Γ p).prod (Γ' p) ⊓ LinearMap.ker (β.comp (LinearMap.fst K E E') - β'.comp (LinearMap.snd K E E'))

/-- **The intersection comes from the glued data.** -/
theorem dataSpace_inf_le {J : Type} [Fintype J] (x : J → K) (nb : ℕ) (G : J → Submodule K E) (G' : J → Submodule K E') :
    dataSpace x nb e β G (fun _ => ⊥) nb ⊓ dataSpace x nb e' β' G' (fun _ => ⊥) nb ≤
      dataSpace x nb (e, e') (β.comp (LinearMap.fst K E E'))
        (fun v => (G v).prod (G' v) ⊓ LinearMap.ker (β.comp (LinearMap.fst K E E') - β'.comp (LinearMap.snd K E E'))) (fun _ => ⊥) nb := by
  rintro g ⟨⟨z, hz, rfl⟩, ⟨z', hz', h⟩⟩
  have h1 : ∀ v, β' (z'.1 v) = β (z.1 v) := fun v => congrFun h (Sum.inr v)
  have h2 : ∀ d, z'.2 d = z.2 d := fun d => congrFun h (Sum.inl d)
  refine ⟨(fun v => (z.1 v, z'.1 v), z.2), ⟨fun v => ⟨⟨hz.1 v, hz'.1 v⟩, ?_⟩, fun d => (Submodule.mem_bot K).mpr (Prod.ext ?_ ?_),
    fun d h3 h4 => absurd h4 (by omega)⟩, funext fun i => ?_⟩
  · refine LinearMap.mem_ker.mpr ?_
    rw [LinearMap.sub_apply, sub_eq_zero]
    exact (h1 v).symm
  · rw [Prod.fst_add, Prod.fst_sum]
    exact (Submodule.mem_bot K).mp (hz.2.1 d)
  · rw [Prod.snd_add, Prod.snd_sum]
    have h3 := (Submodule.mem_bot K).mp (hz'.2.1 d)
    rw [h2 d] at h3
    exact h3
  · rcases i with d | v
    · rfl
    · rfl

/-- The lower bound for the excess of the subspace for constant data. -/
theorem le_excess_dataSpace {n : ℕ} {x : Fin n × V → K} (h2 : (2 : K) = 0) (he : e ≠ 0) (hβ : β e = 0) (T : V → V → Prop) {η : ℝ}
    (hker : GoodFor x (fun p => Γ p ⊓ LinearMap.ker β) (n * b) η) (hquot : GoodFor x (fun p => (Γ p).map (K ∙ e).mkQ) (n * b) η) :
    (n : ℝ) * psiVal b r T e β Γ - (2 * Fintype.card V + 2 * r) * (η * n) ≤
      ∑ p : V × Bool, (finrank K (dataSpace x (n * b) e β (fun v => Γ v.2) (fun _ => ⊥) (n * b) ⊓
        LinearMap.ker (localMap x (n * b) (fun p (s : Fin n × V) => twinArc T p s.2) p) : Submodule K (Fin (n * b) ⊕ (Fin n × V) → K)) : ℝ) -
        2 * r * finrank K (dataSpace x (n * b) e β (fun v => Γ v.2) (fun _ => ⊥) (n * b)) := by
  have h3 := finrank_ker_le hker
  have h4 : (n : ℝ) * zMax b β Γ ≤ finrank K (momSol x (fun v => Γ v.2 ⊓ LinearMap.ker β) (fun _ => ⊥) (n * b)) := by
    exact_mod_cast le_finrank_ker x b β Γ
  have h5 : ∀ p : V × Bool, (n : ℝ) * ((gMax b e β Γ (twinArc T p) : ℝ) - zMax b β Γ) - η * n ≤
      finrank K (dataSpace x (n * b) e β (fun v => Γ v.2) (fun _ => ⊥) (n * b) ⊓
        LinearMap.ker (localMap x (n * b) (fun p (s : Fin n × V) => twinArc T p s.2) p) : Submodule K (Fin (n * b) ⊕ (Fin n × V) → K)) := by
    intro p
    have h6 : (n : ℝ) * gMax b e β Γ (twinArc T p) ≤ finrank K (momSol x (fun v => twistIf e β (twinArc T p) Γ v.2) (fun _ => ⊥) (n * b)) := by
      exact_mod_cast le_finrank_row x b e β Γ (twinArc T p)
    have h7 : finrank K (momSol x (fun v => twistIf e β (twinArc T p) Γ v.2) (fun _ => ⊥) (n * b)) ≤
        finrank K (dataSpace x (n * b) e β (fun v => Γ v.2) (fun _ => ⊥) (n * b) ⊓
          LinearMap.ker (localMap x (n * b) (fun p (s : Fin n × V) => twinArc T p s.2) p) : Submodule K (Fin (n * b) ⊕ (Fin n × V) → K)) +
          finrank K (momSol x (fun v => Γ v.2 ⊓ LinearMap.ker β) (fun _ => ⊥) (n * b)) :=
      finrank_momSol_twist_le (x := x) (nb := n * b) (G := fun v : Fin n × V => Γ v.2) h2 hβ (fun p (s : Fin n × V) => twinArc T p s.2) p le_rfl
        fun d h8 h9 => absurd h9 (by omega)
    have h8 : (finrank K (momSol x (fun v => twistIf e β (twinArc T p) Γ v.2) (fun _ => ⊥) (n * b)) : ℝ) ≤
        finrank K (dataSpace x (n * b) e β (fun v => Γ v.2) (fun _ => ⊥) (n * b) ⊓
          LinearMap.ker (localMap x (n * b) (fun p (s : Fin n × V) => twinArc T p s.2) p) : Submodule K (Fin (n * b) ⊕ (Fin n × V) → K)) +
          finrank K (momSol x (fun v => Γ v.2 ⊓ LinearMap.ker β) (fun _ => ⊥) (n * b)) := by exact_mod_cast h7
    rw [mul_sub]; linarith
  have h6 : (finrank K (dataSpace x (n * b) e β (fun v => Γ v.2) (fun _ => ⊥) (n * b)) : ℝ) ≤ n * fVal b e β Γ + η * n := by
    have h7 : (finrank K (dataSpace x (n * b) e β (fun v => Γ v.2) (fun _ => ⊥) (n * b)) : ℝ) +
        finrank K (momSol x (fun v => Γ v.2 ⊓ LinearMap.ker β) (fun _ => ⊥) (n * b)) =
          finrank K (momSol x (fun v => Γ v.2) (fun _ => K ∙ e) (n * b)) := by
      exact_mod_cast finrank_dataSpace_add (x := x) (nb := n * b) (G := fun v : Fin n × V => Γ v.2) (β := β) he
    obtain ⟨L, hL, h8⟩ := finrank_span_le he hquot
    have h9 : ((deg b Γ L : ℤ) : ℝ) ≤ tMax b e Γ := by exact_mod_cast le_maxDeg b Γ (P := fun L => e ∈ L) hL
    have h10 : ((deg b Γ L : ℤ) : ℝ) = ∑ p, (finrank K (L ⊓ Γ p : Submodule K E) : ℝ) - b * finrank K L := by rw [deg]; push_cast; rfl
    have h11 := mul_le_mul_of_nonneg_left h9 (Nat.cast_nonneg (α := ℝ) n)
    rw [h10] at h11
    push_cast at h8
    unfold fVal
    push_cast
    linarith
  have h7 := sum_le_sum fun p (_ : p ∈ univ) => h5 p
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul, ← mul_sum] at h7
  have h8 : (0 : ℝ) ≤ 2 * r := by positivity
  have h9 := mul_le_mul_of_nonneg_left h6 h8
  have h10 : (psiVal b r T e β Γ : ℝ) = ∑ p : V × Bool, ((gMax b e β Γ (twinArc T p) : ℝ) - zMax b β Γ) - 2 * r * fVal b e β Γ := by
    unfold psiVal; push_cast; rfl
  rw [h10]
  push_cast at h7
  linarith

/-- **The extremal data embed into all data with the same excess.** -/
theorem Extremal.exists_glue [Infinite K] [Nonempty V] (h2 : (2 : K) = 0) (hV : Fintype.card V = b + r) (hb : 1 ≤ b) (hE : Extremal K b r T e β Γ)
    (he' : e' ≠ 0) (hβ' : β' e' = 0) (hψ : psiVal b r T e β Γ ≤ psiVal b r T e' β' Γ') :
    ∃ X : Submodule K (E × E'), (e, e') ∈ X ∧ deg b Γ ⊤ ≤ deg b (glue β β' Γ Γ') X := by
  let q : ℕ := Fintype.card V + 1
  have hq : Fintype.card V < q := Nat.lt_succ_self _
  have hq' : (0 : ℝ) < q := by exact_mod_cast Nat.succ_pos (Fintype.card V)
  set A : ℝ := q * (4 * Fintype.card V + 4 * r + 2) + 1 with hA
  have hA0 : 0 < A := by positivity
  set η : ℝ := 1 / (2 * A) with hη
  have hη0 : 0 < η := by positivity
  have hne : (e, e') ≠ (0 : E × E') := fun h => hE.ne_zero (congrArg Prod.fst h)
  let S : Fin 5 → SubspaceSystem K V := ![⟨E, fun p => Γ p ⊓ LinearMap.ker β⟩, ⟨E ⧸ K ∙ e, fun p => (Γ p).map (K ∙ e).mkQ⟩,
    ⟨E', fun p => Γ' p ⊓ LinearMap.ker β'⟩, ⟨E' ⧸ K ∙ e', fun p => (Γ' p).map (K ∙ e').mkQ⟩,
    ⟨(E × E') ⧸ K ∙ (e, e'), fun p => (glue β β' Γ Γ' p).map (K ∙ (e, e')).mkQ⟩]
  obtain ⟨n₀, hn₀⟩ := exists_points h2 hV hb hE hq S hη0
  let n : ℕ := n₀ + 1
  have hn0 : 0 < n := Nat.succ_pos _
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  obtain ⟨x, hx, hW, hgood⟩ := hn₀ n (Nat.le_succ _) hn0 (fun _ => n * b) fun _ => Nat.mul_le_mul_left _ (by omega)
  have g1 : GoodFor x (fun p => Γ p ⊓ LinearMap.ker β) (n * b) η := hgood 0
  have g2 : GoodFor x (fun p => (Γ p).map (K ∙ e).mkQ) (n * b) η := hgood 1
  have g3 : GoodFor x (fun p => Γ' p ⊓ LinearMap.ker β') (n * b) η := hgood 2
  have g4 : GoodFor x (fun p => (Γ' p).map (K ∙ e').mkQ) (n * b) η := hgood 3
  have g5 : GoodFor x (fun p => (glue β β' Γ Γ' p).map (K ∙ (e, e')).mkQ) (n * b) η := hgood 4
  let G : V × Bool → Submodule K (Fin (n * b) ⊕ (Fin n × V) → K) := fun p =>
    LinearMap.ker (localMap x (n * b) (fun p (s : Fin n × V) => twinArc T p s.2) p)
  set W₁ := dataSpace x (n * b) e β (fun v => Γ v.2) (fun _ => ⊥) (n * b) with hW₁
  set W₂ := dataSpace x (n * b) e' β' (fun v => Γ' v.2) (fun _ => ⊥) (n * b) with hW₂
  have l1 : W₁ ≤ codeDual x (n * b) := dataSpace_le_codeDual hE.apply_eq_zero fun _ _ => bot_le
  have l2 : W₂ ≤ codeDual x (n * b) := dataSpace_le_codeDual hβ' fun _ _ => bot_le
  have h3 := le_excess_dataSpace (r := r) h2 hE.ne_zero hE.apply_eq_zero T g1 g2
  have h4 := le_excess_dataSpace (r := r) h2 he' hβ' T g3 g4
  have hdeg : ∀ W : Submodule K (Fin (n * b) ⊕ (Fin n × V) → K), ((deg (2 * r) G W : ℤ) : ℝ) =
      ∑ p : V × Bool, (finrank K (W ⊓ G p : Submodule K (Fin (n * b) ⊕ (Fin n × V) → K)) : ℝ) - 2 * r * finrank K W := fun W => by
    rw [deg]; push_cast; rfl
  have h5 : ((deg (2 * r) G W₁ : ℤ) : ℝ) + deg (2 * r) G W₂ ≤ deg (2 * r) G (W₁ ⊔ W₂) + deg (2 * r) G (W₁ ⊓ W₂) := by
    exact_mod_cast deg_add_le (2 * r) G W₁ W₂
  have h6 : ((deg (2 * r) G (W₁ ⊔ W₂) : ℤ) : ℝ) ≤ ((psiVal b r T e β Γ : ℝ) + η) * n := by
    have h7 := hW 0 (Nat.zero_le 1) (W₁ ⊔ W₂) (sup_le l1 l2)
    rw [Nat.cast_zero, zero_div, add_zero, zero_mul, sub_zero] at h7
    rw [hdeg]; exact h7
  have h7 : ((deg (2 * r) G (W₁ ⊓ W₂) : ℤ) : ℝ) - 1 / q * finrank K (W₁ ⊓ W₂ : Submodule K (Fin (n * b) ⊕ (Fin n × V) → K)) ≤
      ((psiVal b r T e β Γ : ℝ) - 1 / q * fVal b e β Γ + η) * n := by
    have h8 := hW 1 le_rfl (W₁ ⊓ W₂) (inf_le_left.trans l1)
    rw [Nat.cast_one, add_mul (2 * (r : ℝ)) (1 / (q : ℝ))] at h8
    rw [hdeg]; linarith
  have h3' : (n : ℝ) * psiVal b r T e β Γ - (2 * Fintype.card V + 2 * r) * (η * n) ≤ deg (2 * r) G W₁ := by rw [hdeg]; exact h3
  have h4' : (n : ℝ) * psiVal b r T e β Γ - (2 * Fintype.card V + 2 * r) * (η * n) ≤ deg (2 * r) G W₂ := by
    have h8 : (n : ℝ) * psiVal b r T e β Γ ≤ n * psiVal b r T e' β' Γ' := mul_le_mul_of_nonneg_left (by exact_mod_cast hψ) hn'.le
    rw [hdeg]; linarith
  -- the dimension of the intersection from below
  have h8 : (n : ℝ) * fVal b e β Γ - q * (4 * Fintype.card V + 4 * r + 2) * (η * n) ≤ finrank K (W₁ ⊓ W₂ : Submodule K (Fin (n * b) ⊕ (Fin n × V) → K)) := by
    have h9 : 1 / (q : ℝ) * (n * fVal b e β Γ) - (4 * Fintype.card V + 4 * r + 2) * (η * n) ≤
        1 / q * finrank K (W₁ ⊓ W₂ : Submodule K (Fin (n * b) ⊕ (Fin n × V) → K)) := by linarith
    have h10 := mul_le_mul_of_nonneg_left h9 hq'.le
    have h11 : (q : ℝ) * (1 / q * (n * fVal b e β Γ) - (4 * Fintype.card V + 4 * r + 2) * (η * n)) =
        n * fVal b e β Γ - q * (4 * Fintype.card V + 4 * r + 2) * (η * n) := by field_simp
    have h12 : (q : ℝ) * (1 / q * finrank K (W₁ ⊓ W₂ : Submodule K (Fin (n * b) ⊕ (Fin n × V) → K))) =
        finrank K (W₁ ⊓ W₂ : Submodule K (Fin (n * b) ⊕ (Fin n × V) → K)) := by field_simp
    rw [h11, h12] at h10
    exact h10
  -- the dimension of the intersection from above
  have h9 : W₁ ⊓ W₂ ≤ dataSpace x (n * b) (e, e') (β.comp (LinearMap.fst K E E')) (fun v => glue β β' Γ Γ' v.2) (fun _ => ⊥) (n * b) :=
    dataSpace_inf_le x (n * b) (fun v : Fin n × V => Γ v.2) fun v : Fin n × V => Γ' v.2
  have h10 := finrank_dataSpace_add (x := x) (nb := n * b) (G := fun v : Fin n × V => glue β β' Γ Γ' v.2) (β := β.comp (LinearMap.fst K E E')) hne
  obtain ⟨X, hX, h11⟩ := finrank_span_le hne g5
  refine ⟨X, hX, ?_⟩
  have h12 : (finrank K (W₁ ⊓ W₂ : Submodule K (Fin (n * b) ⊕ (Fin n × V) → K)) : ℝ) ≤
      finrank K (momSol x (fun v : Fin n × V => glue β β' Γ Γ' v.2) (fun _ => K ∙ (e, e')) (n * b)) := by
    exact_mod_cast (Submodule.finrank_mono h9).trans (by omega)
  have h13 : ((deg b (glue β β' Γ Γ') X : ℤ) : ℝ) = ∑ p, (finrank K (X ⊓ glue β β' Γ Γ' p : Submodule K (E × E')) : ℝ) - b * finrank K X := by
    rw [deg]; push_cast; rfl
  have hf : (fVal b e β Γ : ℝ) = (deg b Γ ⊤ : ℝ) + b := by rw [hE.fVal_eq]; push_cast; rfl
  rw [hf] at h8
  push_cast at h11
  have h14 : (n : ℝ) * (deg b Γ ⊤ : ℝ) ≤ n * ((deg b (glue β β' Γ Γ') X : ℝ) + 1 / 2) := by
    have h15 : A * (η * n) = n * (1 / 2) := by rw [hη]; field_simp
    rw [hA] at h15
    rw [h13]
    linarith
  have h15 := le_of_mul_le_mul_left h14 hn'
  have h16 : ((deg b Γ ⊤ : ℤ) : ℝ) < ((deg b (glue β β' Γ Γ') X + 1 : ℤ) : ℝ) := by push_cast; linarith
  have h17 : deg b Γ ⊤ < deg b (glue β β' Γ Γ') X + 1 := by exact_mod_cast h16
  omega

end Glue

end OddCrossing
