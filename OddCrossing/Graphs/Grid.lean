module

public import OddCrossing.Graphs.Exchange

/-! Polynomial functions on the plane with bounded degree in each coordinate. The two coordinates belong to the two
classes of a bipartite graph. Most statements are for a coordinate `σ` and the other coordinate `!σ`. -/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
open Finset Module
open scoped BigOperators Classical

namespace OddCrossing.Grid

variable {𝕜 : Type} [Field 𝕜] [Infinite 𝕜]

open OddCrossing.Lines (Pol Pol_le Pol_mul Pol_zero Pol_zero_of_finite)

/-- Functions of a point in the plane over the field `𝕜`. -/
abbrev Fun (𝕜 : Type) := (Bool → 𝕜) → 𝕜

/-- The point with the coordinate `s` in the direction `σ` and the coordinate `u` in the other direction. -/
def mk (σ : Bool) (s u : 𝕜) : Bool → 𝕜 := fun ρ => if ρ = σ then s else u

theorem mk_self (σ : Bool) (s u : 𝕜) : mk σ s u σ = s := by simp [mk]

theorem mk_other (σ : Bool) (s u : 𝕜) : mk σ s u (!σ) = u := by simp [mk]

theorem mk_not (σ : Bool) (s u : 𝕜) : mk (!σ) u s = mk σ s u := by
  funext ρ; cases σ <;> cases ρ <;> simp [mk]

theorem mk_eta (σ : Bool) (P : Bool → 𝕜) : mk σ (P σ) (P (!σ)) = P := by
  funext ρ; cases σ <;> cases ρ <;> simp [mk]

/-- The linear function `s - P σ`. -/
def ell (σ : Bool) (s : 𝕜) : (Fun 𝕜) := fun P => s - P σ

variable (𝕜) in
/-- The space spanned by the functions `ell σ s`. -/
def L (σ : Bool) : Submodule 𝕜 (Fun 𝕜) := Submodule.span 𝕜 (Set.range (ell σ))

variable (𝕜) in
/-- The polynomials of degree at most `a` in the coordinate `σ` and at most `b` in the other coordinate. -/
def Gr (σ : Bool) (a b : ℕ) : Submodule 𝕜 (Fun 𝕜) := L 𝕜 σ ^ a * L 𝕜 (!σ) ^ b

theorem Gr_not (σ : Bool) (a b : ℕ) : Gr 𝕜 (!σ) b a = Gr 𝕜 σ a b := by
  unfold Gr; rw [Bool.not_not, mul_comm]

theorem ell_mem (σ : Bool) (s : 𝕜) : ell σ s ∈ L 𝕜 σ := Submodule.subset_span ⟨s, rfl⟩

theorem ell_lagrange (σ : Bool) {a b : 𝕜} (hab : a ≠ b) (s : 𝕜) :
    ell σ s = ((s - b) / (a - b)) • ell σ a + ((s - a) / (b - a)) • ell σ b := by
  have h1 : a - b ≠ 0 := sub_ne_zero.mpr hab
  have h2 : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  funext P
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ell]
  field_simp
  ring

theorem L_le_span (σ : Bool) {a b : 𝕜} (hab : a ≠ b) : L 𝕜 σ ≤ Submodule.span 𝕜 {ell σ a, ell σ b} := by
  apply Submodule.span_le.mpr
  rintro _ ⟨s, rfl⟩
  rw [SetLike.mem_coe, ell_lagrange σ hab s]
  refine Submodule.add_mem _ ?_ ?_ <;> exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

theorem one_mem_L (σ : Bool) : (1 : (Fun 𝕜)) ∈ L 𝕜 σ := by
  have h : (1 : (Fun 𝕜)) = ell σ 1 - ell σ 0 := by funext P; simp [ell]
  rw [h]; exact Submodule.sub_mem _ (ell_mem _ _) (ell_mem _ _)

theorem Gr_le (σ : Bool) {a b a' b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') : Gr 𝕜 σ a b ≤ Gr 𝕜 σ a' b' := by
  unfold Gr
  apply mul_le_mul'
  · exact pow_le_pow_right (Submodule.one_le.mpr (one_mem_L _)) ha
  · exact pow_le_pow_right (Submodule.one_le.mpr (one_mem_L _)) hb

theorem mul_mem (σ : Bool) {a b a' b' : ℕ} {f g : (Fun 𝕜)} (hf : f ∈ Gr 𝕜 σ a b) (hg : g ∈ Gr 𝕜 σ a' b') :
    f * g ∈ Gr 𝕜 σ (a + a') (b + b') := by
  have h := Submodule.mul_mem_mul hf hg
  have e : Gr 𝕜 σ a b * Gr 𝕜 σ a' b' = Gr 𝕜 σ (a + a') (b + b') := by
    unfold Gr; rw [pow_add, pow_add]; ring
  rwa [e] at h

theorem ell_mem_self (σ : Bool) (s : 𝕜) : ell σ s ∈ Gr 𝕜 σ 1 0 := by
  unfold Gr; rw [pow_one, pow_zero, mul_one]; exact ell_mem σ s

theorem ell_mem_other (σ : Bool) (s : 𝕜) : ell (!σ) s ∈ Gr 𝕜 σ 0 1 := by
  rw [← Gr_not]; exact ell_mem_self _ s

theorem ell_mul_self (σ : Bool) {a b : ℕ} {f : (Fun 𝕜)} (s : 𝕜) (hf : f ∈ Gr 𝕜 σ a b) : ell σ s * f ∈ Gr 𝕜 σ (a + 1) b := by
  have h := mul_mem σ (ell_mem_self σ s) hf
  rwa [add_comm 1 a, zero_add] at h

theorem ell_mul_other (σ : Bool) {a b : ℕ} {f : (Fun 𝕜)} (s : 𝕜) (hf : f ∈ Gr 𝕜 σ a b) :
    ell (!σ) s * f ∈ Gr 𝕜 σ a (b + 1) := by
  have h := mul_mem σ (ell_mem_other σ s) hf
  rwa [add_comm 1 b, zero_add] at h

theorem one_mem (σ : Bool) (a b : ℕ) : (1 : (Fun 𝕜)) ∈ Gr 𝕜 σ a b := by
  have h : (1 : (Fun 𝕜)) ∈ Gr 𝕜 σ 0 0 := by
    unfold Gr; rw [pow_zero, pow_zero, mul_one]; exact Submodule.one_le.mp le_rfl
  exact Gr_le σ (Nat.zero_le _) (Nat.zero_le _) h

/-- Induction in the other coordinate. -/
theorem Gr_succ_le (σ : Bool) {a b : ℕ} {s s' : 𝕜} (hs : s ≠ s') (p : Submodule 𝕜 (Fun 𝕜))
    (h1 : ∀ g ∈ Gr 𝕜 σ a b, ell (!σ) s * g ∈ p) (h2 : ∀ g ∈ Gr 𝕜 σ a b, ell (!σ) s' * g ∈ p) : Gr 𝕜 σ a (b + 1) ≤ p := by
  have e : Gr 𝕜 σ a (b + 1) = L 𝕜 (!σ) * Gr 𝕜 σ a b := by unfold Gr; rw [pow_succ]; ring
  rw [e]
  apply Submodule.mul_le.mpr
  intro l hl g hg
  have h3 : Submodule.span 𝕜 {ell (!σ) s, ell (!σ) s'} ≤ p.comap (LinearMap.mulRight 𝕜 g) := by
    apply Submodule.span_le.mpr
    rintro f (rfl | rfl)
    · exact h1 g hg
    · exact h2 g hg
  exact h3 (L_le_span _ hs hl)

/-- Induction in the first coordinate. -/
theorem Gr_succ_le' (σ : Bool) {a b : ℕ} {s s' : 𝕜} (hs : s ≠ s') (p : Submodule 𝕜 (Fun 𝕜))
    (h1 : ∀ g ∈ Gr 𝕜 σ a b, ell σ s * g ∈ p) (h2 : ∀ g ∈ Gr 𝕜 σ a b, ell σ s' * g ∈ p) : Gr 𝕜 σ (a + 1) b ≤ p := by
  rw [← Gr_not]
  apply Gr_succ_le (!σ) hs p
  · intro g hg; rw [Bool.not_not]; exact h1 g (by rwa [Gr_not] at hg)
  · intro g hg; rw [Bool.not_not]; exact h2 g (by rwa [Gr_not] at hg)

theorem mem_zero {f : (Fun 𝕜)} {σ : Bool} (hf : f ∈ Gr 𝕜 σ 0 0) : ∃ c : 𝕜, f = c • (1 : (Fun 𝕜)) := by
  unfold Gr at hf
  rw [pow_zero, pow_zero, mul_one, Submodule.mem_one] at hf
  obtain ⟨c, rfl⟩ := hf
  exact ⟨c, Algebra.algebraMap_eq_smul_one c⟩

/-- A function of degree zero in the coordinate `σ` does not depend on it. -/
theorem indep_self {σ : Bool} {b : ℕ} {f : (Fun 𝕜)} (hf : f ∈ Gr 𝕜 σ 0 b) (s s' u : 𝕜) :
    f (mk σ s u) = f (mk σ s' u) := by
  induction b generalizing f with
  | zero => obtain ⟨c, rfl⟩ := mem_zero hf; rfl
  | succ b ih =>
    let p : Submodule 𝕜 (Fun 𝕜) :=
      { carrier := {f | f (mk σ s u) = f (mk σ s' u)}
        zero_mem' := rfl
        add_mem' := by
          intro f g hf hg
          change f _ + g _ = f _ + g _
          rw [show f (mk σ s u) = f (mk σ s' u) from hf, show g (mk σ s u) = g (mk σ s' u) from hg]
        smul_mem' := by
          intro c f hf
          change c * f _ = c * f _
          rw [show f (mk σ s u) = f (mk σ s' u) from hf] }
    have key : ∀ w : 𝕜, ∀ g ∈ Gr 𝕜 σ 0 b, ell (!σ) w * g ∈ p := by
      intro w g hg
      change (w - mk σ s u (!σ)) * g _ = (w - mk σ s' u (!σ)) * g _
      rw [mk_other, mk_other, ih hg]
    exact Gr_succ_le σ (s := 0) (s' := 1) (by norm_num) p (key 0) (key 1) hf

theorem other_mem {σ : Bool} {a b : ℕ} {f : (Fun 𝕜)} (hf : f ∈ Gr 𝕜 σ a b) (s : 𝕜) : (fun u => f (mk σ s u)) ∈ Pol 𝕜 b := by
  -- the map to functions of one variable
  let T : (Fun 𝕜) →ₗ[𝕜] (𝕜 → 𝕜) := { toFun := fun f u => f (mk σ s u), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have h0 : ∀ a, Gr 𝕜 σ a 0 ≤ (Pol 𝕜 0).comap T := by
    intro a
    induction a with
    | zero =>
      intro f hf
      obtain ⟨c, rfl⟩ := mem_zero hf
      exact ⟨Polynomial.C c, by simp, fun u => by simp [T]⟩
    | succ a ih =>
      have key : ∀ w : 𝕜, ∀ g ∈ Gr 𝕜 σ a 0, ell σ w * g ∈ (Pol 𝕜 0).comap T := by
        intro w g hg
        have h1 : T (ell σ w * g) = (w - s) • T g := by
          funext u
          change (w - mk σ s u σ) * g _ = (w - s) * g _
          rw [mk_self]
        rw [Submodule.mem_comap, h1]
        exact Submodule.smul_mem _ _ (ih hg)
      exact Gr_succ_le' σ (s := 0) (s' := 1) (by norm_num) _ (key 0) (key 1)
  have h1 : ∀ b, Gr 𝕜 σ a b ≤ (Pol 𝕜 b).comap T := by
    intro b
    induction b with
    | zero => exact h0 a
    | succ b ih =>
      have key : ∀ w : 𝕜, ∀ g ∈ Gr 𝕜 σ a b, ell (!σ) w * g ∈ (Pol 𝕜 (b + 1)).comap T := by
        intro w g hg
        have h2 : (fun u => w - u) ∈ Pol 𝕜 1 := ⟨Polynomial.C w - Polynomial.X, by
          refine (Polynomial.natDegree_sub_le _ _).trans ?_
          simp, fun u => by simp⟩
        have h3 := Pol_mul h2 (ih hg)
        rw [add_comm] at h3
        have h4 : T (ell (!σ) w * g) = (fun u => w - u) * T g := by
          funext u
          change (w - mk σ s u (!σ)) * g _ = (w - u) * g _
          rw [mk_other]
        rw [Submodule.mem_comap, h4]
        exact h3
      exact Gr_succ_le σ (s := 0) (s' := 1) (by norm_num) _ (key 0) (key 1)
  exact h1 b hf

theorem self_mem {σ : Bool} {a b : ℕ} {f : (Fun 𝕜)} (hf : f ∈ Gr 𝕜 σ a b) (u : 𝕜) : (fun s => f (mk σ s u)) ∈ Pol 𝕜 a := by
  rw [← Gr_not] at hf
  have h := other_mem hf u
  simp_rw [mk_not] at h
  exact h

theorem prod_ell_mem {ι : Type*} (σ : Bool) (S : Finset ι) (x : ι → 𝕜) : ∏ i ∈ S, ell (!σ) (x i) ∈ Gr 𝕜 σ 0 S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using one_mem σ 0 0
  | insert i S hi ih => rw [prod_insert hi, card_insert_of_notMem hi]; exact ell_mul_other σ _ ih

/-- `Gr 𝕜 σ a b` is spanned by the multiples of products of `b` different functions `ell (!σ) s`. -/
theorem Gr_le_span (σ : Bool) (a b : ℕ) (N : Finset 𝕜) :
    Gr 𝕜 σ a b ≤ Submodule.span 𝕜 {g | ∃ S : Finset 𝕜, S.card = b ∧ Disjoint S N ∧ ∃ k ∈ Gr 𝕜 σ a 0,
      g = (∏ s ∈ S, ell (!σ) s) * k} := by
  induction b generalizing N with
  | zero => exact fun f hf => Submodule.subset_span ⟨∅, rfl, by simp, f, hf, by simp⟩
  | succ b ih =>
    obtain ⟨T, hT, hc⟩ := (Set.infinite_univ (α := 𝕜)).sdiff (N.finite_toSet) |>.exists_subset_card_eq 2
    obtain ⟨w, w', hw, rfl⟩ := Finset.card_eq_two.mp hc
    have key : ∀ s ∈ ({w, w'} : Finset 𝕜), ∀ g ∈ Gr 𝕜 σ a b, ell (!σ) s * g ∈
        Submodule.span 𝕜 {g | ∃ S : Finset 𝕜, S.card = b + 1 ∧ Disjoint S N ∧ ∃ k ∈ Gr 𝕜 σ a 0,
          g = (∏ s ∈ S, ell (!σ) s) * k} := by
      intro s hs g hg
      have h1 := ih (insert s N) hg
      have h2 : Submodule.span 𝕜 {g | ∃ S : Finset 𝕜, S.card = b ∧ Disjoint S (insert s N) ∧ ∃ k ∈ Gr 𝕜 σ a 0,
          g = (∏ s ∈ S, ell (!σ) s) * k} ≤ (Submodule.span 𝕜 {g | ∃ S : Finset 𝕜, S.card = b + 1 ∧ Disjoint S N ∧
          ∃ k ∈ Gr 𝕜 σ a 0, g = (∏ s ∈ S, ell (!σ) s) * k}).comap (LinearMap.mulLeft 𝕜 (ell (!σ) s)) := by
        apply Submodule.span_le.mpr
        rintro _ ⟨S, hS, hd, k, hk, rfl⟩
        apply Submodule.subset_span
        have hsS : s ∉ S := fun h => Finset.disjoint_left.mp hd h (mem_insert_self _ _)
        refine ⟨insert s S, by rw [card_insert_of_notMem hsS, hS], ?_, k, hk, by
          rw [prod_insert hsS, mul_assoc]; rfl⟩
        rw [disjoint_insert_left]
        constructor
        · have := hT (Finset.mem_coe.mpr hs)
          simpa using this
        · exact Disjoint.mono_right (subset_insert _ _) hd
      exact h2 h1
    exact Gr_succ_le σ hw _ (key w (by simp)) (key w' (by simp))

/-- The zero-counting lemma. -/
theorem zero_count (σ : Bool) {a b : ℕ} (ρ : (Fun 𝕜) →ₗ[𝕜] (𝕜 → 𝕜)) (hdeg : ∀ g ∈ Gr 𝕜 σ a (b + 1), ρ g ∈ Pol 𝕜 b)
    (h0 : ∀ u, ∀ h ∈ Gr 𝕜 σ a b, ρ (ell (!σ) u * h) u = 0) : ∀ g ∈ Gr 𝕜 σ a (b + 1), ρ g = 0 := by
  have h1 : Gr 𝕜 σ a (b + 1) ≤ LinearMap.ker ρ := by
    refine (Gr_le_span σ a (b + 1) ∅).trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨S, hS, -, k, hk, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    have hm : ∀ S' : Finset 𝕜, (∏ s ∈ S', ell (!σ) s) * k ∈ Gr 𝕜 σ a S'.card := by
      intro S'
      have := mul_mem σ (prod_ell_mem σ S' (fun s => s)) hk
      rwa [zero_add, add_zero] at this
    apply Pol_zero (hdeg _ (by have := hm S; rwa [hS] at this)) S (by omega)
    intro s hs
    rw [← mul_prod_erase S _ hs, mul_assoc]
    apply h0
    have := hm (S.erase s)
    rwa [card_erase_of_mem hs, hS, Nat.add_sub_cancel] at this
  exact fun g hg => h1 hg

/-- Division by `ell σ s`. -/
theorem exists_div (σ : Bool) (s : 𝕜) {a b : ℕ} {f : (Fun 𝕜)} (hf : f ∈ Gr 𝕜 σ (a + 1) b) (h : ∀ u, f (mk σ s u) = 0) :
    ∃ f' ∈ Gr 𝕜 σ a b, f = ell σ s * f' := by
  -- every function is a function of the other coordinate plus a multiple of `ell σ s`
  let p : ℕ → Submodule 𝕜 (Fun 𝕜) := fun a =>
    { carrier := {f | ∃ G ∈ Gr 𝕜 σ 0 b, ∃ f' ∈ Gr 𝕜 σ a b, f = G + ell σ s * f'}
      zero_mem' := ⟨0, Submodule.zero_mem _, 0, Submodule.zero_mem _, by simp⟩
      add_mem' := by
        rintro _ _ ⟨G, hG, f', hf', rfl⟩ ⟨G', hG', g', hg', rfl⟩
        exact ⟨G + G', Submodule.add_mem _ hG hG', f' + g', Submodule.add_mem _ hf' hg', by ring⟩
      smul_mem' := by
        rintro c _ ⟨G, hG, f', hf', rfl⟩
        exact ⟨c • G, Submodule.smul_mem _ _ hG, c • f', Submodule.smul_mem _ _ hf', by
          rw [smul_add, mul_smul_comm]⟩ }
  have hell : ∀ w, ell σ w = (w - s) • (1 : (Fun 𝕜)) + ell σ s := by
    intro w; funext P; simp only [ell, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]; ring
  have hp : ∀ a, Gr 𝕜 σ (a + 1) b ≤ p a := by
    intro a
    induction a with
    | zero =>
      have key : ∀ w : 𝕜, ∀ g ∈ Gr 𝕜 σ 0 b, ell σ w * g ∈ p 0 := by
        intro w g hg
        exact ⟨(w - s) • g, Submodule.smul_mem _ _ hg, g, hg, by rw [hell w, add_mul, smul_mul_assoc, one_mul]⟩
      exact Gr_succ_le' σ (s := 0) (s' := 1) (by norm_num) _ (key 0) (key 1)
    | succ a ih =>
      have key : ∀ w : 𝕜, ∀ g ∈ Gr 𝕜 σ (a + 1) b, ell σ w * g ∈ p (a + 1) := by
        intro w g hg
        obtain ⟨G, hG, f', hf', hg'⟩ := ih hg
        refine ⟨(w - s) • G, Submodule.smul_mem _ _ hG, (w - s) • f' + g,
          Submodule.add_mem _ (Submodule.smul_mem _ _ (Gr_le σ (Nat.le_succ a) le_rfl hf')) hg, ?_⟩
        rw [hell w, add_mul, smul_mul_assoc, one_mul, mul_add, mul_smul_comm]
        nth_rewrite 1 [hg']
        rw [smul_add]; ring
      exact Gr_succ_le' σ (s := 0) (s' := 1) (by norm_num) _ (key 0) (key 1)
  obtain ⟨G, hG, f', hf', rfl⟩ := hp a hf
  refine ⟨f', hf', ?_⟩
  have hG0 : G = 0 := by
    funext P
    rw [← mk_eta σ P, indep_self hG (P σ) s]
    have := h (P (!σ))
    simp only [Pi.add_apply, Pi.mul_apply, ell, mk_self, sub_self, zero_mul, add_zero] at this
    exact this
  rw [hG0, zero_add]

theorem eq_zero_of_zero (σ : Bool) (s : 𝕜) {b : ℕ} {f : (Fun 𝕜)} (hf : f ∈ Gr 𝕜 σ 0 b) (h : ∀ u, f (mk σ s u) = 0) :
    f = 0 := by
  funext P
  rw [← mk_eta σ P, indep_self hf (P σ) s]
  exact h _

theorem L_fg (σ : Bool) : (L 𝕜 σ).FG := by
  have h : L 𝕜 σ = Submodule.span 𝕜 {ell σ 0, ell σ 1} := by
    refine le_antisymm (L_le_span σ (by norm_num)) (Submodule.span_le.mpr ?_)
    rintro f (rfl | rfl) <;> exact ell_mem _ _
  rw [h]
  exact Submodule.fg_span (Set.toFinite _)

instance finite_Gr (σ : Bool) (a b : ℕ) : Module.Finite 𝕜 (Gr 𝕜 σ a b) :=
  Module.Finite.iff_fg.mpr (((L_fg σ).pow a).mul ((L_fg (!σ)).pow b))

end OddCrossing.Grid
