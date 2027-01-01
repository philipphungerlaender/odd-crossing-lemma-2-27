module

public import OddCrossing.Graphs.GridLocal

/-!
Arbitrary graphs without an order of the edges at a vertex: the argument at a vertex, for functions of any degree. We assume that the forms of the
tournaments at the vertices are nondegenerate.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
open Finset Module
open scoped BigOperators Classical
open ConjectureD (Low radical)

open OAI.Paper170

namespace OddCrossing.Lines

variable {𝕜 : Type} [Field 𝕜] [Infinite 𝕜]

/-- A linear functional on `Sy 𝕜 (n + 1)` that is zero on the multiples of `ell a` and of `ell b` is a multiple of the evaluation at `(a, b)`. -/
theorem eval_of_zero {a b : 𝕜} (hab : a ≠ b) {n : ℕ} (A : (Fun 𝕜) →ₗ[𝕜] 𝕜) (ha : ∀ k ∈ Sy 𝕜 n, A (ell a * k) = 0)
    (hb : ∀ k ∈ Sy 𝕜 n, A (ell b * k) = 0) : ∀ g ∈ Sy 𝕜 (n + 1), A g = A 1 * g a b := by
  obtain ⟨s, hs⟩ := Infinite.exists_notMem_finset ({a, b} : Finset 𝕜)
  have hsa : s ≠ a := fun h => hs (by simp [h])
  have hsb : s ≠ b := fun h => hs (by simp [h])
  have hs0 : ell s a b ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hsa) (sub_ne_zero.mpr hsb)
  let c := A (ell s ^ (n + 1)) / ell s a b ^ (n + 1)
  let B : (Fun 𝕜) →ₗ[𝕜] 𝕜 := A - c • ((LinearMap.proj (R := 𝕜) (φ := fun _ : 𝕜 => 𝕜) b).comp (LinearMap.proj (R := 𝕜) (φ := fun _ : 𝕜 => 𝕜 → 𝕜) a))
  have hB : ∀ g, B g = A g - c * g a b := fun _ => rfl
  have hBa : ∀ k ∈ Sy 𝕜 n, B (ell a * k) = 0 := fun k hk => by rw [hB, ha k hk]; simp [ell]
  have hBb : ∀ k ∈ Sy 𝕜 n, B (ell b * k) = 0 := fun k hk => by rw [hB, hb k hk]; simp [ell]
  have hpow : ∀ j, ell s ^ j ∈ Sy 𝕜 j := fun j => Submodule.pow_mem_pow _ (ell_mem s) j
  have key : ∀ i j, j + i = n + 1 → ∀ k ∈ Sy 𝕜 i, B (ell s ^ j * k) = 0 := by
    intro i
    induction i with
    | zero =>
      intro j hj k hk
      obtain rfl : j = n + 1 := by omega
      unfold Sy at hk
      rw [pow_zero, Submodule.mem_one] at hk
      obtain ⟨d, rfl⟩ := hk
      have h1 : ell s ^ (n + 1) * algebraMap 𝕜 (Fun 𝕜) d = d • ell s ^ (n + 1) := by
        rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
      have h2 : (ell s ^ (n + 1)) a b = ell s a b ^ (n + 1) := rfl
      rw [h1, map_smul, hB, h2, div_mul_cancel₀ _ (pow_ne_zero _ hs0), sub_self, smul_zero]
    | succ i ih =>
      intro j hj k hk
      have hm : ∀ g ∈ Sy 𝕜 i, ell s ^ j * g ∈ Sy 𝕜 n := fun g hg => by
        have h1 := mul_mem (hpow j) hg
        rwa [show j + i = n by omega] at h1
      have h1 := Sy_succ_le (k := i) hab hsa.symm hsb.symm (LinearMap.ker (B.comp (LinearMap.mulLeft 𝕜 (ell s ^ j))))
        (fun g hg => by
          rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_left_comm]
          exact hBa _ (hm g hg))
        (fun g hg => by
          rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulLeft_apply, mul_left_comm]
          exact hBb _ (hm g hg))
        (fun g hg => by
          rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.mulLeft_apply, ← mul_assoc, ← pow_succ]
          exact ih (j + 1) (by omega) g hg)
      exact h1 hk
  have h1 : ∀ g ∈ Sy 𝕜 (n + 1), A g = c * g a b := fun g hg => by
    have h2 := key (n + 1) 0 (by omega) g hg
    rw [pow_zero, one_mul, hB] at h2
    exact sub_eq_zero.mp h2
  intro g hg
  rw [h1 g hg, h1 1 (one_mem _)]
  simp

/-- The powers of the second coordinate, if the first coordinate is `s`. -/
def power (s : 𝕜) (τ : ℕ) : Fun 𝕜 := (fun y v => y + v - s) ^ τ

theorem power_mem (s : 𝕜) (τ : ℕ) : power s τ ∈ Sy 𝕜 τ := by
  have h1 : (fun y v => y + v - s : (Fun 𝕜)) ∈ L 𝕜 := by
    have h : (fun y v => y + v - s : (Fun 𝕜)) = (ell 0 - ell 1) + (1 - s) • (1 : (Fun 𝕜)) := by
      funext y v
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ell, Pi.one_apply]; ring
    rw [h]
    exact Submodule.add_mem _ (Submodule.sub_mem _ (ell_mem _) (ell_mem _)) (Submodule.smul_mem _ _ one_mem_L)
  exact Submodule.pow_mem_pow _ h1 τ

omit [Infinite 𝕜] in
theorem power_self (s u : 𝕜) (τ : ℕ) : power s τ s u = u ^ τ := by
  change (s + u - s) ^ τ = u ^ τ
  rw [add_sub_cancel_left]

end OddCrossing.Lines

namespace OddCrossing

open OddCrossing.Lines

variable {𝕜 : Type} [Field 𝕜] [Infinite 𝕜] {V E : Type} {G : Graph V E} [Fintype V] [Fintype E]

/-- **The argument at a vertex.** The form of the tournament at `v` is nondegenerate for the polynomials of degree at most `m` in the first variable. -/
theorem local_zero_of_radical (C : Cross 𝕜 G) (h2 : (2 : 𝕜) = 0) (hJ : ∀ e f, C.J e f = 0 ∨ C.J e f = 1) {t : V → 𝕜} (ht : Function.Injective t)
    {ω : V → ((E → 𝕜) →ₗ[𝕜] 𝕜)} {Z : Submodule 𝕜 (E → 𝕜)} (hZ : ∀ z ∈ Z, ∀ v, boundary G z v = 0)
    (hω : ∀ e, ∀ z ∈ Z, ∑ f, C.J e f * z f = ω (G.dst e) z - ω (G.src e) z) {m : ℕ} {φ : E → (Fun 𝕜)} (h1 : ∀ f, φ f ∈ Sy 𝕜 m)
    (hchain : ∀ g ∈ Sy 𝕜 (m + 2), ∀ x u, chain G t φ g x u ∈ Z) (h3 : ∀ e f, C.I e f ≠ 0 → φ f (t (G.src e)) (t (G.dst e)) = 0)
    {W : (Fun 𝕜) →ₗ[𝕜] (Fun 𝕜)} (hW : ∀ g ∈ Sy 𝕜 (m + 2), W g ∈ Sy 𝕜 m)
    (h4 : ∀ v u, ∀ h ∈ Sy 𝕜 m, ω v (chain G t φ (ell (t v) * (ell u * h)) (t v) u) = W (ell (t v) * (ell u * h)) (t v) u) (v : V)
    (hd : m + 2 ≤ Fintype.card (G.IncidentEdge v))
    (hrad : radical (fun f : G.IncidentEdge v => t (other G v f.val)) (fun e f => C.J e.val f.val = 1) (m + 1)
      (Fintype.card (G.IncidentEdge v) - m - 2) = ⊥) :
    (∀ e, At G v e → ∀ u, φ e (t v) u = 0) ∧ ∀ g ∈ Sy 𝕜 (m + 2), ∀ u, ω v (chain G t φ g (t v) u) = W g (t v) u := by
  let x : G.IncidentEdge v → 𝕜 := fun f => t (other G v f.val)
  have hx : Function.Injective x := fun e f h => Subtype.ext (other_inj e.property f.property (ht h))
  let M : 𝕜 → (Fun 𝕜) →ₗ[𝕜] (E → 𝕜) := fun u => chainL G t φ (t v) u
  have hM : ∀ u g f, M u g f = ev G t g f * φ f (t v) u := fun _ _ _ => rfl
  have hMZ : ∀ u, ∀ g ∈ Sy 𝕜 (m + 2), M u g ∈ Z := fun u g hg => hchain g hg _ _
  have hMz : ∀ u w k, ∀ f, At G w f → M u (ell (t w) * k) f = 0 := fun u w k f hf => by rw [hM, ev_ell_mul hf, zero_mul]
  -- the equation at the vertex
  have hstar : ∀ e, At G v e → ∃ s, ∀ g ∈ Sy 𝕜 (m + 2),
      ω v (M (t (other G v e)) g) - W g (t v) (t (other G v e)) + ∑ f, (if At G v f ∧ f ≠ e then C.J e f * M (t (other G v e)) g f else 0) =
        s * ev G t g e := by
    intro e he
    let w := other G v e
    let A : (Fun 𝕜) →ₗ[𝕜] 𝕜 := (ω v).comp (M (t w)) - (LinearMap.proj (R := 𝕜) (φ := fun _ : 𝕜 => 𝕜) (t w)).comp
      ((LinearMap.proj (R := 𝕜) (φ := fun _ : 𝕜 => 𝕜 → 𝕜) (t v)).comp W) +
        ∑ f, (if At G v f ∧ f ≠ e then C.J e f else 0) • (LinearMap.proj (R := 𝕜) (φ := fun _ : E => 𝕜) f).comp (M (t w))
    have hA : ∀ g, A g = ω v (M (t w) g) - W g (t v) (t w) + ∑ f, (if At G v f ∧ f ≠ e then C.J e f * M (t w) g f else 0) := by
      intro g
      simp only [A, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply,
        smul_eq_mul, ite_mul, zero_mul]
    have hne : t v ≠ t w := fun h => other_ne v e (ht h).symm
    have hcross : ∀ f, C.I e f ≠ 0 → φ f (t v) (t w) = 0 := by
      intro f hI
      have h5 := h3 e f hI
      rcases he with h | h
      · have h6 : w = G.dst e := by simp only [w]; unfold other; rw [ite_eq_left h]
        rw [h6, ← h]; exact h5
      · have h6 : w = G.src e := by simp only [w]; unfold other; rw [ite_eq_right (fun h' => G.loopless e (h'.trans h.symm))]
        rw [h6, ← h, symm_of_mem (h1 f)]; exact h5
    have key := eval_of_zero hne (n := m + 1) A (fun k hk => by
        have h5 : ω v (M (t w) (ell (t v) * k)) = W (ell (t v) * k) (t v) (t w) := potential_factor h1 hW h4 v (t w) hk
        rw [hA, h5, sub_self, zero_add]
        refine sum_eq_zero fun f _ => ?_
        split_ifs with hf
        · rw [hMz _ v k f hf.1, mul_zero]
        · rfl) (fun k hk => by
        have h5 := C.cut h2 hω he (hMZ (t w) _ (ell_mul_mem (t w) hk)) (fun f hI => by rw [hM, hcross f hI, mul_zero]) (hMz (t w) w k)
        have h6 := potential_factor h1 hW h4 w (t v) hk
        have h7 : chain G t φ (ell (t w) * k) (t w) (t v) = M (t w) (ell (t w) * k) := by
          funext f; rw [hM]; simp only [chain]; rw [symm_of_mem (h1 f)]
        rw [h7, symm_of_mem (hW _ (ell_mul_mem _ hk))] at h6
        change _ = ω w _ at h5
        rw [h6] at h5
        rw [hA]
        linear_combination h5)
    refine ⟨A 1, fun g hg => ?_⟩
    rw [ev_at hg he, ← key g hg, hA]
  choose! s hs using hstar
  -- the polynomials
  have hΛ : ∀ g ∈ Sy 𝕜 (m + 2), (fun u => ω v (M u g) - W g (t v) u) ∈ Pol 𝕜 m := fun g hg =>
    Submodule.sub_mem _ (functional_mem h1 (ω v) g (t v)) (right_mem (hW g hg) (t v))
  have hpow : ∀ τ ≤ m + 2, power (t v) τ ∈ Sy 𝕜 (m + 2) := fun τ hτ => Sy_le hτ (power_mem _ τ)
  have hev : ∀ τ ≤ m + 2, ∀ e, At G v e → ev G t (power (t v) τ) e = t (other G v e) ^ τ := fun τ hτ e he => by
    rw [ev_at (hpow τ hτ) he, power_self]
  have hΛ' : ∀ τ, ∃ p : Polynomial 𝕜, τ ≤ m + 2 → Low (m + 1) p ∧ ∀ u, ω v (M u (power (t v) τ)) - W (power (t v) τ) (t v) u = p.eval u := fun τ => by
    by_cases hτ : τ ≤ m + 2
    · obtain ⟨p, hp, h⟩ := Grid.low_of_pol (hΛ _ (hpow τ hτ))
      exact ⟨p, fun _ => ⟨hp, h⟩⟩
    · exact ⟨0, fun h => absurd h hτ⟩
  choose Λ hΛ' using hΛ'
  choose ζ hζ hζ' using fun f : G.IncidentEdge v => Grid.low_of_pol (right_mem (h1 f.val) (t v))
  have hsub : ∀ F : E → 𝕜, ∑ f with At G v f, F f = ∑ f : G.IncidentEdge v, F f.val := fun F =>
    sum_subtype _ (fun f => by simp only [mem_filter, mem_univ, true_and]; rfl) F
  have hz : ∀ f, ζ f = 0 := by
    refine Star.local_solution hx (J := fun e f => C.J e.val f.val) (fun e f => hJ _ _) hd hrad hζ (fun τ hτ => ?_)
      (Λ := Λ) (fun τ hτ => (hΛ' τ (by omega)).1) (s := fun e => s e.val) (fun e τ hτ => ?_)
    · refine Polynomial.funext fun u => ?_
      have h5 := sum_at h2 (hZ _ (hMZ u _ (hpow τ (by omega))) v)
      rw [hsub] at h5
      rw [Polynomial.eval_finsetSum, Polynomial.eval_zero, ← h5]
      refine sum_congr rfl fun f _ => ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, ← hζ', hM, hev τ (by omega) _ f.property]
    · have h5 := hs e.val e.property _ (hpow τ (by omega))
      rw [hev τ (by omega) _ e.property] at h5
      rw [← h5, (hΛ' τ (by omega)).2]
      congr 1
      have h6 : ∑ f, (if At G v f ∧ f ≠ e.val then C.J e.val f * M (t (other G v e.val)) (power (t v) τ) f else 0) =
          ∑ f with At G v f, (if f ≠ e.val then C.J e.val f * M (t (other G v e.val)) (power (t v) τ) f else 0) := by
        rw [sum_filter]
        exact sum_congr rfl fun f _ => by by_cases h7 : At G v f <;> by_cases h8 : f = e.val <;> simp [h7, h8]
      rw [h6, hsub]
      refine sum_congr rfl fun f _ => ?_
      by_cases h7 : f = e
      · subst h7; simp
      · rw [ite_eq_left h7, ite_eq_left (fun h => h7 (Subtype.ext h)), hM, hev τ (by omega) _ f.property, ← hζ']
  have hall : ∀ e, At G v e → ∀ u, φ e (t v) u = 0 := fun e he u => by
    have h5 := hζ' ⟨e, he⟩ u
    rw [hz, Polynomial.eval_zero] at h5
    exact h5
  refine ⟨hall, ?_⟩
  have hs' : ∀ e, At G v e → ∀ g ∈ Sy 𝕜 (m + 2),
      ω v (M (t (other G v e)) g) - W g (t v) (t (other G v e)) = s e * ev G t g e := fun e he g hg => by
    rw [← hs e he g hg, sum_eq_zero, add_zero]
    intro f _
    split_ifs with h5
    · rw [hM, hall f h5.1, mul_zero, mul_zero]
    · rfl
  have hcard : (univ.image x).card = Fintype.card (G.IncidentEdge v) := by rw [card_image_of_injective _ hx, card_univ]
  have h0 : ∀ τ ≤ m + 1, Λ τ = 0 := by
    refine ConjectureD.shift_zero Λ (fun τ hτ => ?_) (hΛ' (m + 1) (by omega)).1
    have h5 : Low (m + 2) (Λ (τ + 1) - Polynomial.X * Λ τ) := ((hΛ' (τ + 1) (by omega)).1.mono (by omega)).sub (hΛ' τ (by omega)).1.X_mul
    refine sub_eq_zero.mp (h5.eq_zero_of_roots (univ.image x) (by rw [hcard]; exact hd) fun u hu => ?_)
    obtain ⟨e, -, rfl⟩ := mem_image.mp hu
    have h6 := hs' e.val e.property _ (hpow τ (by omega))
    have h7 := hs' e.val e.property _ (hpow (τ + 1) (by omega))
    rw [(hΛ' τ (by omega)).2, hev τ (by omega) _ e.property] at h6
    rw [(hΛ' (τ + 1) (by omega)).2, hev (τ + 1) (by omega) _ e.property] at h7
    rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
    change (Λ (τ + 1)).eval (t (other G v e.val)) - t (other G v e.val) * (Λ τ).eval (t (other G v e.val)) = 0
    rw [h6, h7]; ring
  have hs0 : ∀ e, At G v e → s e = 0 := fun e he => by
    have h5 := hs' e he _ (hpow 0 (by omega))
    rw [(hΛ' 0 (by omega)).2, h0 0 (by omega), hev 0 (by omega) _ he, Polynomial.eval_zero, pow_zero, mul_one] at h5
    exact h5.symm
  intro g hg u
  have h5 := Pol_zero (hΛ g hg) (univ.image x) (by rw [hcard]; omega) fun u hu => by
    obtain ⟨e, -, rfl⟩ := mem_image.mp hu
    exact (hs' e.val e.property g hg).trans (by rw [hs0 _ e.property, zero_mul])
  exact sub_eq_zero.mp (congrFun h5 u)

/-- **The kernel.** If the forms of the tournaments at the vertices are nondegenerate, then a family that vanishes at all crossings and has trivial motions
is zero. -/
theorem kernel_of_radical (C : Cross 𝕜 G) (h2 : (2 : 𝕜) = 0) (hJ : ∀ e f, C.J e f = 0 ∨ C.J e f = 1) {t : V → 𝕜} (ht : Function.Injective t)
    {ω : V → ((E → 𝕜) →ₗ[𝕜] 𝕜)} {Z : Submodule 𝕜 (E → 𝕜)} (hZ : ∀ z ∈ Z, ∀ v, boundary G z v = 0)
    (hω : ∀ e, ∀ z ∈ Z, ∑ f, C.J e f * z f = ω (G.dst e) z - ω (G.src e) z) (m : ℕ) (hd : ∀ v, m + 2 ≤ Fintype.card (G.IncidentEdge v))
    (hrad : ∀ k ≤ m, ∀ v, radical (fun f : G.IncidentEdge v => t (other G v f.val)) (fun e f => C.J e.val f.val = 1) (k + 1)
      (Fintype.card (G.IncidentEdge v) - k - 2) = ⊥) :
    ∀ φ : E → (Fun 𝕜), (∀ f, φ f ∈ Sy 𝕜 m) → (∀ g ∈ Sy 𝕜 (m + 2), ∀ x u, chain G t φ g x u ∈ Z) →
    (∀ e f, C.I e f ≠ 0 → φ f (t (G.src e)) (t (G.dst e)) = 0) →
    (∃ H : (Fun 𝕜) →ₗ[𝕜] (Fun 𝕜), (∀ h ∈ Sy 𝕜 m, H h ∈ Sy 𝕜 (m + 2)) ∧ ∀ v u, ∀ h ∈ Sy 𝕜 m,
      ω v (chain G t φ (ell (t v) * (ell u * h)) (t v) u) = H h (t v) u) → ∀ f, φ f = 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro φ h1 hchain h3 h4
    obtain ⟨H, hH, h4⟩ := h4
    obtain ⟨W, hW, hWH⟩ := exchange_surj H hH
    have h4' : ∀ v u, ∀ h ∈ Sy 𝕜 m, ω v (chain G t φ (ell (t v) * (ell u * h)) (t v) u) =
        W (ell (t v) * (ell u * h)) (t v) u := fun v u h hh => by rw [h4 v u h hh, hWH _ _ h hh]
    have hv : ∀ v, (∀ e, At G v e → ∀ u, φ e (t v) u = 0) ∧ ∀ g ∈ Sy 𝕜 (m + 2), ∀ u, ω v (chain G t φ g (t v) u) = W g (t v) u :=
      fun v => local_zero_of_radical C h2 hJ ht hZ hω h1 hchain h3 hW h4' v (hd v) (hrad m le_rfl v)
    have hne : ∀ f, t (G.src f) ≠ t (G.dst f) := fun f h => G.loopless f (ht h)
    have ha : ∀ f v, φ f (t (G.src f)) v = 0 := fun f v => (hv _).1 f (Or.inl rfl) v
    have hb : ∀ f v, φ f (t (G.dst f)) v = 0 := fun f v => (hv _).1 f (Or.inr rfl) v
    match m, ih, h1, hchain, h3, hd, hrad, hW, hv with
    | 0, _, h1, _, _, _, _, _, _ => exact fun f => eq_zero_of_zero (h1 f) (ha f)
    | 1, _, h1, _, _, _, _, _, _ => exact fun f => zero_of_two (hne f) (h1 f) (ha f) (hb f)
    | m + 2, ih, h1, hchain, h3, hd, hrad, hW, hv =>
      choose φ' hφ' hq using fun f => exists_div_two (hne f) (h1 f) (ha f) (hb f)
      have hle : Sy 𝕜 m ≤ Sy 𝕜 (m + 2 + 2) := Sy_le (by omega)
      have h0 := ih m (by omega) (fun v => by have := hd v; omega) (fun k hk v => hrad k (by omega) v) φ' hφ' (by
        intro g hg x u
        -- a linear functional that is zero on `Z`
        refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff Z _).mp fun ℓ hℓ => ?_
        let W' : (Fun 𝕜) →ₗ[𝕜] (Fun 𝕜) := LinearMap.pi fun x => LinearMap.pi fun u => ℓ.comp (chainL G t φ' x u)
        have hW' : ∀ g x u, W' g x u = ℓ (chain G t φ' g x u) := fun _ _ _ => rfl
        have h5 := exchange_inj W' (by
          intro g _
          have h6 : W' g = ∑ f, (ev G t g f * ℓ (fun j => if f = j then 1 else 0)) • φ' f := by
            funext x u
            rw [hW', LinearMap.pi_apply_eq_sum_univ ℓ, Finset.sum_apply, Finset.sum_apply]
            apply sum_congr rfl; intro f _
            simp only [chain, Pi.smul_apply, smul_eq_mul]; ring
          rw [h6]
          exact Submodule.sum_mem _ fun f _ => Submodule.smul_mem _ _ (hφ' f)) (by
          intro x u h hh
          rw [hW', chain_quotient hq]
          exact (Submodule.mem_dualAnnihilator ℓ).mp hℓ _ (hchain h (hle hh) x u)) g hg
        rw [← hW', h5]; rfl) (by
        intro e f hI
        have h5 := h3 e f hI
        have h6 := C.indep e f hI
        rw [hq f] at h5
        simp only [Pi.mul_apply] at h5
        have h7 : ∀ a b, At G a f → At G b e → t a - t b ≠ 0 := by
          intro a b h8 h9 h10
          have : a = b := ht (sub_eq_zero.mp h10)
          subst this
          exact h6 a h9 h8
        have h8 : ∀ a, At G a f → ell (t a) (t (G.src e)) (t (G.dst e)) ≠ 0 := fun a h9 =>
          mul_ne_zero (h7 _ _ h9 (Or.inl rfl)) (h7 _ _ h9 (Or.inr rfl))
        exact ((mul_eq_zero.mp ((mul_eq_zero.mp h5).resolve_left (h8 _ (Or.inl rfl)))).resolve_left
          (h8 _ (Or.inr rfl))))
        ⟨W, fun h hh => hW h (hle hh), fun v u h hh => by
          rw [chain_quotient hq]
          exact (hv v).2 h (hle hh) u⟩
      intro f
      rw [hq f, h0 f, mul_zero, mul_zero]

end OddCrossing
