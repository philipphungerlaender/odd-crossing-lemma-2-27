module

public import ConjectureD.Theorem
public import OddCrossing.Graphs.Cross

/-!
The matrix of a drawing over a field of characteristic two.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
open Finset Module OAI.Paper170
open scoped BigOperators Classical

namespace OddCrossing

variable {𝕜 : Type} [Field 𝕜] {V E : Type} {G : Graph V E}

theorem independent_iff (e f : E) : Independent G e f ↔ ∀ v, At G v e → ¬At G v f := by
  unfold Independent At
  constructor
  · rintro ⟨h1, h2, h3, h4⟩ v (h | h) (h' | h')
    · exact h1 (h.trans h'.symm)
    · exact h2 (h.trans h'.symm)
    · exact h3 (h.trans h'.symm)
    · exact h4 (h.trans h'.symm)
  · intro h
    exact ⟨fun h' => h _ (Or.inl rfl) (Or.inl h'.symm), fun h' => h _ (Or.inl rfl) (Or.inr h'.symm), fun h' => h _ (Or.inr rfl) (Or.inl h'.symm),
      fun h' => h _ (Or.inr rfl) (Or.inr h'.symm)⟩

theorem two_eq_zero (φ : ZMod 2 →+* 𝕜) : (2 : 𝕜) = 0 := by
  have h1 : φ 2 = 2 := map_ofNat φ 2
  rw [← h1, show (2 : ZMod 2) = 0 from rfl, map_zero]

theorem eq_zero_of_ne_one : ∀ x : ZMod 2, x ≠ 1 → x = 0 := by decide

variable [Fintype V] [Fintype E] {J : E → E → ZMod 2}

/-- The numbers of an arbitrary drawing over a field of characteristic two. -/
def crossOf (φ : ZMod 2 →+* 𝕜) (hJ : IsCrossingMatrix G J) : Cross 𝕜 G where
  I e f := if Independent G e f then φ (J e f) else 0
  J e f := φ (J e f)
  indep e f h := by
    by_cases hi : Independent G e f
    · exact (independent_iff e f).mp hi
    · exact absurd (ite_eq_right hi) h
  swap e f h := by
    by_cases hi : Independent G e f
    · have hi' : Independent G f e := (independent_iff f e).mpr fun v hf he => (independent_iff e f).mp hi v he hf
      rw [ite_eq_left hi, hJ.symm e f hi] at h
      rwa [ite_eq_left hi']
    · exact absurd (ite_eq_right hi) h
  apart e f h := (ite_eq_left ((independent_iff e f).mpr h)).symm

theorem crossOf_pairing (φ : ZMod 2 →+* 𝕜) (hJ : IsCrossingMatrix G J) : Fintype.card (crossOf φ hJ).Pairing = oddEntries G J := by
  unfold oddEntries
  rw [Set.ncard_eq_toFinset_card', Fintype.card_subtype]
  congr 1
  ext ⟨e, f⟩
  rw [mem_filter, Set.mem_toFinset]
  change (_ ∧ (if Independent G e f then φ (J e f) else 0) ≠ 0) ↔ Independent G e f ∧ J e f = 1
  by_cases hi : Independent G e f
  · rw [ite_eq_left hi]
    refine ⟨fun h => ⟨hi, ?_⟩, fun h => ⟨mem_univ _, ?_⟩⟩
    · by_contra h1
      exact h.2 (by rw [eq_zero_of_ne_one _ h1, map_zero])
    · rw [h.2, map_one]; exact one_ne_zero
  · rw [ite_eq_right hi]
    exact ⟨fun h => absurd rfl h.2, fun h => absurd h.1 hi⟩

theorem crossOf_adjacent (φ : ZMod 2 →+* 𝕜) (hJ : IsCrossingMatrix G J) (v : V) (e f : E) (he : At G v e) (hf : At G v f) (hfe : f ≠ e) :
    (crossOf φ hJ).J e f + (crossOf φ hJ).J f e = 1 := by
  have h1 := congrArg φ (hJ.adjacent e f (Ne.symm hfe) fun hi => (independent_iff e f).mp hi v he hf)
  rwa [map_add, map_one] at h1

/-- The tournament of the edges at a vertex. -/
theorem crossOf_zero_or_one (φ : ZMod 2 →+* 𝕜) (hJ : IsCrossingMatrix G J) (e f : E) :
    (crossOf φ hJ).J e f = 0 ∨ (crossOf φ hJ).J e f = 1 := by
  change φ (J e f) = 0 ∨ φ (J e f) = 1
  by_cases h : J e f = 1
  · right; rw [h, map_one]
  · left; rw [eq_zero_of_ne_one _ h, map_zero]

theorem cycle_sum (h2 : (2 : 𝕜) = 0) {z : E → 𝕜} (hz : ∀ v, boundary G z v = 0) (g : V → 𝕜) :
    ∑ e, (g (G.src e) + g (G.dst e)) * z e = 0 := by
  have h1 : ∑ v, g v * boundary G z v = ∑ e, (g (G.dst e) - g (G.src e)) * z e := by
    unfold boundary
    simp_rw [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    have h3 : ∀ v, g v * (z e * ((if G.dst e = v then 1 else 0) - if G.src e = v then 1 else 0)) =
        z e * ((if G.dst e = v then g v else 0) - if G.src e = v then g v else 0) := fun v => by split_ifs <;> ring
    simp_rw [h3]
    rw [← mul_sum, sum_sub_distrib, sum_ite_eq, sum_ite_eq, ite_eq_left (mem_univ _), ite_eq_left (mem_univ _), mul_comm]
  rw [sum_eq_zero fun v _ => by rw [hz v, mul_zero]] at h1
  rw [h1]
  refine sum_congr rfl fun e _ => ?_
  linear_combination (g (G.src e) * z e) * h2

/-- **The potentials.** For a cycle `z` the sum `∑ f, J e f * z f` is the difference of two numbers that belong to the endpoints of `e`. -/
theorem exists_potential (φ : ZMod 2 →+* 𝕜) (hJ : IsCrossingMatrix G J) : ∃ ω : V → ((E → 𝕜) →ₗ[𝕜] 𝕜),
    ∀ e, ∀ z ∈ cycles 𝕜 G, ∑ f, (crossOf φ hJ).J e f * z f = ω (G.dst e) z - ω (G.src e) z := by
  have h2 := two_eq_zero φ
  obtain ⟨ρ, ρ', hform⟩ := hJ.form
  refine ⟨fun v => ∑ f, φ (ρ v f) • LinearMap.proj f, fun e z hz => ?_⟩
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  have h3 := cycle_sum h2 (mem_cycles.mp hz) fun v => φ (ρ' v e)
  have h4 : ∑ f, (crossOf φ hJ).J e f * z f = ∑ f, φ (ρ (G.src e) f) * z f + ∑ f, φ (ρ (G.dst e) f) * z f + ∑ f, (φ (ρ' (G.src f) e) + φ (ρ' (G.dst f) e)) * z f := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun f _ => ?_
    change φ (J e f) * z f = _
    rw [hform, map_add, map_add, map_add]; ring
  rw [h4, h3, add_zero]
  linear_combination (∑ f, φ (ρ (G.src e) f) * z f) * h2

end OddCrossing
