module

public import OddCrossing.Graphs.Cross
public import OddCrossing.Graphs.GridKernel
public import OddCrossing.Graphs.Star

/-!
Bipartite graphs without an order of the edges at a vertex: the argument at a vertex of the second class, for functions of any degree in the coordinate of
the first class. We assume that the forms of the tournaments at the vertices of the second class are nondegenerate.
-/

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section
open Finset Module
open scoped BigOperators Classical

open OAI.Paper170

namespace OddCrossing.Grid

open OddCrossing.Lines (Pol Pol_zero)
open ConjectureD (Low radical)

variable {𝕜 : Type} [Field 𝕜] [Infinite 𝕜]

/-- A linear functional on `Gr 𝕜 true (a + 1) (q + 1)` that is zero on the multiples of `ell true r` and of `ell false s` is a multiple of the evaluation
at the point with the coordinates `r` and `s`. -/
theorem eval_of_zero {a q : ℕ} {r s : 𝕜} (A : (Fun 𝕜) →ₗ[𝕜] 𝕜) (hr : ∀ k ∈ Gr 𝕜 true a (q + 1), A (ell true r * k) = 0)
    (hs : ∀ k ∈ Gr 𝕜 true (a + 1) q, A (ell false s * k) = 0) : ∀ g ∈ Gr 𝕜 true (a + 1) (q + 1), A g = A 1 * g (mk true r s) := by
  let B : (Fun 𝕜) →ₗ[𝕜] 𝕜 := A - A 1 • LinearMap.proj (R := 𝕜) (φ := fun _ : Bool → 𝕜 => 𝕜) (mk true r s)
  have hB : ∀ g, B g = A g - A 1 * g (mk true r s) := fun _ => rfl
  have hBr : ∀ k ∈ Gr 𝕜 true a (q + 1), ell true r * k ∈ LinearMap.ker B := fun k hk => by
    rw [LinearMap.mem_ker, hB, hr k hk, Pi.mul_apply, ell, mk_self]; ring
  have hBs : ∀ k ∈ Gr 𝕜 true (a + 1) q, ell false s * k ∈ LinearMap.ker B := fun k hk => by
    have h1 : mk true r s false = s := mk_other true r s
    rw [LinearMap.mem_ker, hB, hs k hk, Pi.mul_apply, ell, h1]; ring
  have hshift : ∀ (σ : Bool) (w : 𝕜) (g : Fun 𝕜), ell σ (w + 1) * g = ell σ w * g + g := fun σ w g => by
    funext P; simp only [Pi.mul_apply, Pi.add_apply, ell]; ring
  have h0 : ∀ b ≤ q + 1, Gr 𝕜 true 0 b ≤ LinearMap.ker B := by
    intro b
    induction b with
    | zero =>
      intro _ g hg
      obtain ⟨c, rfl⟩ := mem_zero hg
      rw [LinearMap.mem_ker, map_smul, hB, Pi.one_apply, mul_one, sub_self, smul_zero]
    | succ b ih =>
      intro hb
      have h1 : ∀ g ∈ Gr 𝕜 true 0 b, ell false s * g ∈ LinearMap.ker B := fun g hg => hBs g (Gr_le true (by omega) (by omega) hg)
      refine Gr_succ_le true (s := s) (s' := s + 1) (by simp) _ h1 fun g hg => ?_
      change ell false (s + 1) * g ∈ _
      rw [hshift]
      exact Submodule.add_mem _ (h1 g hg) (ih (by omega) hg)
  have h1 : ∀ a' ≤ a + 1, Gr 𝕜 true a' (q + 1) ≤ LinearMap.ker B := by
    intro a'
    induction a' with
    | zero => exact fun _ => h0 _ le_rfl
    | succ a' ih =>
      intro ha
      have h2 : ∀ g ∈ Gr 𝕜 true a' (q + 1), ell true r * g ∈ LinearMap.ker B := fun g hg => hBr g (Gr_le true (by omega) le_rfl hg)
      exact Gr_succ_le' true (s := r) (s' := r + 1) (by simp) (LinearMap.ker B) h2
        fun g hg => by rw [hshift]; exact Submodule.add_mem _ (h2 g hg) (ih (by omega) hg)
  intro g hg
  have h2 := h1 _ le_rfl hg
  rw [LinearMap.mem_ker, hB] at h2
  exact sub_eq_zero.mp h2

/-- The powers of the first coordinate. -/
def mono (𝕜 : Type) [Field 𝕜] (τ : ℕ) : Fun 𝕜 := fun P => P true ^ τ

theorem mono_mem (τ : ℕ) : mono 𝕜 τ ∈ Gr 𝕜 true τ 0 := by
  induction τ with
  | zero =>
    have h : mono 𝕜 0 = 1 := by funext P; simp [mono]
    rw [h]; exact one_mem true _ _
  | succ τ ih =>
    have h : mono 𝕜 (τ + 1) = -(ell true 0 * mono 𝕜 τ) := by funext P; simp [mono, ell]; ring
    rw [h]
    exact Submodule.neg_mem _ (ell_mul_self true 0 ih)

omit [Infinite 𝕜] in
theorem low_of_pol {k : ℕ} {f : 𝕜 → 𝕜} (hf : f ∈ Pol 𝕜 k) : ∃ p : Polynomial 𝕜, Low (k + 1) p ∧ ∀ u, f u = p.eval u := by
  obtain ⟨p, hp, h⟩ := hf
  exact ⟨p, fun m hm => Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), h⟩

variable {V E : Type} {G : Graph V E} [Fintype V] [Fintype E]

/-- **The argument at a vertex `b` of the second class.** -/
theorem local_zero_of_radical (C : Cross 𝕜 G) (h2 : (2 : 𝕜) = 0) (hJ : ∀ e f, C.J e f = 0 ∨ C.J e f = 1) {t : V → 𝕜} (ht : Function.Injective t)
    {ω : V → ((E → 𝕜) →ₗ[𝕜] 𝕜)} {Z : Submodule 𝕜 (E → 𝕜)} (hZ : ∀ z ∈ Z, ∀ v, boundary G z v = 0)
    (hω : ∀ e, ∀ z ∈ Z, ∑ f, C.J e f * z f = ω (G.dst e) z - ω (G.src e) z) {c : V → Bool} (hc : ∀ e, c (G.src e) ≠ c (G.dst e)) {a q : ℕ}
    {φ : E → (Fun 𝕜)} (h1 : ∀ f, φ f ∈ Gr 𝕜 true a q) (hchain : ∀ g ∈ Gr 𝕜 true (a + 1) (q + 1), ∀ P, chain G c t φ g P ∈ Z)
    (h3 : ∀ e f, C.I e f ≠ 0 → φ f (pt G c t e) = 0) {W : (Fun 𝕜) →ₗ[𝕜] (Fun 𝕜)} (hW : ∀ g ∈ Gr 𝕜 true (a + 1) (q + 1), W g ∈ Gr 𝕜 true a q)
    (h4 : ∀ v u, ∀ h ∈ Gr 𝕜 true a q,
      ω v (chain G c t φ (ell true (mk (c v) (t v) u true) * (ell false (mk (c v) (t v) u false) * h)) (mk (c v) (t v) u)) =
      W (ell true (mk (c v) (t v) u true) * (ell false (mk (c v) (t v) u false) * h)) (mk (c v) (t v) u)) (b : V) (hb : c b = false)
    (hd : a + 2 ≤ Fintype.card (G.IncidentEdge b))
    (hrad : radical (fun f : G.IncidentEdge b => t (other G b f.val)) (fun e f => C.J e.val f.val = 1) (a + 1)
      (Fintype.card (G.IncidentEdge b) - a - 2) = ⊥) :
    (∀ e, At G b e → ∀ x, φ e (mk false (t b) x) = 0) ∧
      ∀ g ∈ Gr 𝕜 true (a + 1) (q + 1), ∀ x, ω b (chain G c t φ g (mk false (t b) x)) = W g (mk false (t b) x) := by
  have e1 : ∀ a b, Gr 𝕜 false b a = Gr 𝕜 true a b := fun a b => Gr_not true a b
  have h1' : ∀ f, φ f ∈ Gr 𝕜 false q a := fun f => by rw [e1]; exact h1 f
  let x : G.IncidentEdge b → 𝕜 := fun f => t (other G b f.val)
  have hx : Function.Injective x := fun e f h => Subtype.ext (other_inj e.property f.property (ht h))
  let M : 𝕜 → (Fun 𝕜) →ₗ[𝕜] (E → 𝕜) := fun u => chainL G c t φ (mk false (t b) u)
  have hM : ∀ u g f, M u g f = g (pt G c t f) * φ f (mk false (t b) u) := fun _ _ _ => rfl
  have hMZ : ∀ u, ∀ g ∈ Gr 𝕜 true (a + 1) (q + 1), M u g ∈ Z := fun u g hg => hchain g hg _
  have hMz : ∀ u v k, ∀ f, At G v f → M u (ell (c v) (t v) * k) f = 0 := fun u v k f hf => chain_ell hc t φ _ hf k
  have hpt : ∀ e, At G b e → pt G c t e = mk false (t b) (t (other G b e)) := fun e he => by rw [pt_at hc t he, hb]
  -- the equation at the vertex
  have hstar : ∀ e, At G b e → ∃ s, ∀ g ∈ Gr 𝕜 true (a + 1) (q + 1),
      ω b (M (t (other G b e)) g) - W g (mk false (t b) (t (other G b e))) +
      ∑ f, (if At G b f ∧ f ≠ e then C.J e f * M (t (other G b e)) g f else 0) = s * g (pt G c t e) := by
    intro e he
    have ha : c (other G b e) = true := by rw [other_class hc he, hb]; rfl
    let u := t (other G b e)
    let A : (Fun 𝕜) →ₗ[𝕜] 𝕜 := (ω b).comp (M u) - (LinearMap.proj (R := 𝕜) (φ := fun _ : Bool → 𝕜 => 𝕜) (mk false (t b) u)).comp W +
      ∑ f, (if At G b f ∧ f ≠ e then C.J e f else 0) • (LinearMap.proj (R := 𝕜) (φ := fun _ : E => 𝕜) f).comp (M u)
    have hA : ∀ g, A g = ω b (M u g) - W g (mk false (t b) u) + ∑ f, (if At G b f ∧ f ≠ e then C.J e f * M u g f else 0) := by
      intro g
      simp only [A, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.proj_apply,
        smul_eq_mul, ite_mul, zero_mul]
    have key := eval_of_zero (a := a) (q := q) (r := u) (s := t b) A (fun k hk => by
        have h5 := C.cut h2 hω he (hMZ u _ (ell_mul_self true u hk)) (fun f hI => by
          have h6 := h3 e f hI
          rw [hpt e he] at h6
          rw [hM, h6, mul_zero]) (fun f hf => by have := hMz u (other G b e) k f hf; rwa [ha] at this)
        have h6 := potential_true h1 hW h4 (other G b e) ha (t b) k hk
        have h7 : mk true (t (other G b e)) (t b) = mk false (t b) u := (mk_not true _ _).symm
        rw [h7] at h6
        have h8 : ω (other G b e) (M u (ell true u * k)) = W (ell true u * k) (mk false (t b) u) := h6
        rw [h8] at h5
        rw [hA]
        linear_combination h5) (fun k hk => by
        have h5 : ω b (M u (ell false (t b) * k)) = W (ell false (t b) * k) (mk false (t b) u) :=
          potential_false h1 hW h4 b hb u k (by rw [e1]; exact hk)
        rw [hA, h5, sub_self, zero_add]
        refine sum_eq_zero fun f _ => ?_
        split_ifs with hf
        · have h6 := hMz u b k f hf.1
          rw [hb] at h6
          rw [h6, mul_zero]
        · rfl)
    refine ⟨A 1, fun g hg => ?_⟩
    have h5 : pt G c t e = mk true u (t b) := (hpt e he).trans (mk_not true _ _)
    rw [h5, ← key g hg, hA]
  choose! s hs using hstar
  -- the polynomials
  have hΛ : ∀ g ∈ Gr 𝕜 true (a + 1) (q + 1), (fun u => ω b (M u g) - W g (mk false (t b) u)) ∈ Pol 𝕜 a := fun g hg =>
    Submodule.sub_mem _ (functional_mem h1' (ω b) g (t b)) (other_mem (by rw [e1]; exact hW g hg) (t b))
  have hmono : ∀ τ ≤ a + 1, mono 𝕜 τ ∈ Gr 𝕜 true (a + 1) (q + 1) := fun τ hτ => Gr_le true hτ (by omega) (mono_mem τ)
  have hmpt : ∀ τ e, At G b e → mono 𝕜 τ (pt G c t e) = t (other G b e) ^ τ := fun τ e he => by
    rw [hpt e he]; exact congrArg (· ^ τ) (mk_other false _ _)
  have hΛ' : ∀ τ, ∃ p : Polynomial 𝕜, τ ≤ a + 1 → Low (a + 1) p ∧ ∀ u, ω b (M u (mono 𝕜 τ)) - W (mono 𝕜 τ) (mk false (t b) u) = p.eval u := fun τ => by
    by_cases hτ : τ ≤ a + 1
    · obtain ⟨p, hp, h⟩ := low_of_pol (hΛ _ (hmono τ hτ))
      exact ⟨p, fun _ => ⟨hp, h⟩⟩
    · exact ⟨0, fun h => absurd h hτ⟩
  choose Λ hΛ' using hΛ'
  choose ζ hζ hζ' using fun f : G.IncidentEdge b => low_of_pol (other_mem (h1' f.val) (t b))
  have hsub : ∀ F : E → 𝕜, ∑ f with At G b f, F f = ∑ f : G.IncidentEdge b, F f.val := fun F =>
    sum_subtype _ (fun f => by simp only [mem_filter, mem_univ, true_and]; rfl) F
  have hz : ∀ f, ζ f = 0 := by
    refine Star.local_solution hx (J := fun e f => C.J e.val f.val) (fun e f => hJ _ _) hd hrad hζ (fun τ hτ => ?_)
      (fun τ hτ => (hΛ' τ hτ).1) (s := fun e => s e.val) (fun e τ hτ => ?_)
    · refine Polynomial.funext fun u => ?_
      have h5 := sum_at h2 (hZ _ (hMZ u _ (hmono τ hτ)) b)
      rw [hsub] at h5
      rw [Polynomial.eval_finsetSum, Polynomial.eval_zero, ← h5]
      refine sum_congr rfl fun f _ => ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, ← hζ', hM, hmpt τ _ f.property]
    · have h5 := hs e.val e.property _ (hmono τ hτ)
      rw [hmpt τ _ e.property] at h5
      rw [← h5, (hΛ' τ hτ).2]
      congr 1
      have h6 : ∑ f, (if At G b f ∧ f ≠ e.val then C.J e.val f * M (t (other G b e.val)) (mono 𝕜 τ) f else 0) =
          ∑ f with At G b f, (if f ≠ e.val then C.J e.val f * M (t (other G b e.val)) (mono 𝕜 τ) f else 0) := by
        rw [sum_filter]
        exact sum_congr rfl fun f _ => by by_cases h7 : At G b f <;> by_cases h8 : f = e.val <;> simp [h7, h8]
      rw [h6, hsub]
      refine sum_congr rfl fun f _ => ?_
      by_cases h7 : f = e
      · subst h7; simp
      · rw [ite_eq_left h7, ite_eq_left (fun h => h7 (Subtype.ext h)), hM, hmpt τ _ f.property, ← hζ']
  have hall : ∀ e, At G b e → ∀ u, φ e (mk false (t b) u) = 0 := fun e he u => by
    have h5 := hζ' ⟨e, he⟩ u
    rw [hz, Polynomial.eval_zero] at h5
    exact h5
  refine ⟨hall, ?_⟩
  have hs' : ∀ e, At G b e → ∀ g ∈ Gr 𝕜 true (a + 1) (q + 1),
      ω b (M (t (other G b e)) g) - W g (mk false (t b) (t (other G b e))) = s e * g (pt G c t e) := fun e he g hg => by
    rw [← hs e he g hg, sum_eq_zero, add_zero]
    intro f _
    split_ifs with h5
    · rw [hM, hall f h5.1, mul_zero, mul_zero]
    · rfl
  have hcard : (univ.image x).card = Fintype.card (G.IncidentEdge b) := by rw [card_image_of_injective _ hx, card_univ]
  have h0 : ∀ τ ≤ a + 1, Λ τ = 0 := by
    refine ConjectureD.shift_zero Λ (fun τ hτ => ?_) (hΛ' (a + 1) le_rfl).1
    have h5 : Low (a + 2) (Λ (τ + 1) - Polynomial.X * Λ τ) := ((hΛ' (τ + 1) (by omega)).1.mono (by omega)).sub (hΛ' τ (by omega)).1.X_mul
    refine sub_eq_zero.mp (h5.eq_zero_of_roots (univ.image x) (by rw [hcard]; exact hd) fun u hu => ?_)
    obtain ⟨e, -, rfl⟩ := mem_image.mp hu
    have h6 := hs' e.val e.property _ (hmono τ (by omega))
    have h7 := hs' e.val e.property _ (hmono (τ + 1) (by omega))
    rw [(hΛ' τ (by omega)).2, hmpt τ _ e.property] at h6
    rw [(hΛ' (τ + 1) (by omega)).2, hmpt (τ + 1) _ e.property] at h7
    rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
    change (Λ (τ + 1)).eval (t (other G b e.val)) - t (other G b e.val) * (Λ τ).eval (t (other G b e.val)) = 0
    rw [h6, h7]; ring
  have hs0 : ∀ e, At G b e → s e = 0 := fun e he => by
    have h5 := hs' e he _ (hmono 0 (by omega))
    rw [(hΛ' 0 (by omega)).2, h0 0 (by omega), hmpt 0 _ he, Polynomial.eval_zero, pow_zero, mul_one] at h5
    exact h5.symm
  intro g hg u
  have h5 := Pol_zero (hΛ g hg) (univ.image x) (by rw [hcard]; omega) fun u hu => by
    obtain ⟨e, -, rfl⟩ := mem_image.mp hu
    exact (hs' e.val e.property g hg).trans (by rw [hs0 _ e.property, zero_mul])
  exact sub_eq_zero.mp (congrFun h5 u)

/-- **The kernel.** If the forms of the tournaments at the vertices of the second class are nondegenerate, then a family that vanishes at all crossings and
has trivial motions is zero. -/
theorem kernel_of_radical (C : Cross 𝕜 G) (h2 : (2 : 𝕜) = 0) (hJ : ∀ e f, C.J e f = 0 ∨ C.J e f = 1) {t : V → 𝕜} (ht : Function.Injective t)
    {ω : V → ((E → 𝕜) →ₗ[𝕜] 𝕜)} {Z : Submodule 𝕜 (E → 𝕜)} (hZ : ∀ z ∈ Z, ∀ v, boundary G z v = 0)
    (hω : ∀ e, ∀ z ∈ Z, ∑ f, C.J e f * z f = ω (G.dst e) z - ω (G.src e) z) {c : V → Bool} (hc : ∀ e, c (G.src e) ≠ c (G.dst e)) {a : ℕ}
    (hd : ∀ b, c b = false → a + 2 ≤ Fintype.card (G.IncidentEdge b))
    (hrad : ∀ b, c b = false → radical (fun f : G.IncidentEdge b => t (other G b f.val)) (fun e f => C.J e.val f.val = 1) (a + 1)
      (Fintype.card (G.IncidentEdge b) - a - 2) = ⊥) :
    ∀ q, ∀ φ : E → (Fun 𝕜), (∀ f, φ f ∈ Gr 𝕜 true a q) → (∀ g ∈ Gr 𝕜 true (a + 1) (q + 1), ∀ P, chain G c t φ g P ∈ Z) →
    (∀ e f, C.I e f ≠ 0 → φ f (pt G c t e) = 0) →
    (∃ H : (Fun 𝕜) →ₗ[𝕜] (Fun 𝕜), (∀ h ∈ Gr 𝕜 true a q, H h ∈ Gr 𝕜 true (a + 1) (q + 1)) ∧ ∀ v u, ∀ h ∈ Gr 𝕜 true a q,
      ω v (chain G c t φ (ell true (mk (c v) (t v) u true) * (ell false (mk (c v) (t v) u false) * h)) (mk (c v) (t v) u)) =
        H h (mk (c v) (t v) u)) → ∀ f, φ f = 0 := by
  have main : ∀ q, ∀ φ : E → (Fun 𝕜), (∀ f, φ f ∈ Gr 𝕜 true a q) → (∀ g ∈ Gr 𝕜 true (a + 1) (q + 1), ∀ P, chain G c t φ g P ∈ Z) →
      (∀ e f, C.I e f ≠ 0 → φ f (pt G c t e) = 0) →
      (∃ H : (Fun 𝕜) →ₗ[𝕜] (Fun 𝕜), (∀ h ∈ Gr 𝕜 true a q, H h ∈ Gr 𝕜 true (a + 1) (q + 1)) ∧ ∀ v u, ∀ h ∈ Gr 𝕜 true a q,
        ω v (chain G c t φ (ell true (mk (c v) (t v) u true) * (ell false (mk (c v) (t v) u false) * h)) (mk (c v) (t v) u)) =
          H h (mk (c v) (t v) u)) →
      ∃ W : (Fun 𝕜) →ₗ[𝕜] (Fun 𝕜), (∀ g ∈ Gr 𝕜 true (a + 1) (q + 1), W g ∈ Gr 𝕜 true a q) ∧
        (∀ v, c v = true → ∀ u, ∀ k ∈ Gr 𝕜 true a (q + 1),
          ω v (chain G c t φ (ell true (t v) * k) (mk true (t v) u)) = W (ell true (t v) * k) (mk true (t v) u)) ∧
        ∀ b, c b = false → (∀ e, At G b e → ∀ x, φ e (mk false (t b) x) = 0) ∧
          ∀ g ∈ Gr 𝕜 true (a + 1) (q + 1), ∀ x, ω b (chain G c t φ g (mk false (t b) x)) = W g (mk false (t b) x) := by
    intro q φ h1 hchain h3 h4
    obtain ⟨H, hH, h4⟩ := h4
    obtain ⟨W, hW, hWH⟩ := exchange_surj true H hH
    have h4' : ∀ v u, ∀ h ∈ Gr 𝕜 true a q,
        ω v (chain G c t φ (ell true (mk (c v) (t v) u true) * (ell false (mk (c v) (t v) u false) * h)) (mk (c v) (t v) u)) =
        W (ell true (mk (c v) (t v) u true) * (ell false (mk (c v) (t v) u false) * h)) (mk (c v) (t v) u) := fun v u h hh => by
      rw [h4 v u h hh]; exact (hWH (mk (c v) (t v) u) h hh).symm
    exact ⟨W, hW, potential_true h1 hW h4', fun b hb => local_zero_of_radical C h2 hJ ht hZ hω hc h1 hchain h3 hW h4' b hb (hd b hb) (hrad b hb)⟩
  have e1 : ∀ a b, Gr 𝕜 false b a = Gr 𝕜 true a b := fun a b => Gr_not true a b
  intro q
  induction q with
  | zero =>
    intro φ h1 hchain h3 h4 f
    obtain ⟨W, hW, hT, hF⟩ := main 0 φ h1 hchain h3 h4
    exact eq_zero_of_zero false (t (ea G c f false)) (by rw [e1]; exact h1 f) ((hF _ (ea_class hc f false)).1 f (ea_at c f false))
  | succ q ih =>
    intro φ h1 hchain h3 h4
    obtain ⟨W, hW, hT, hF⟩ := main (q + 1) φ h1 hchain h3 h4
    choose φ' hφ' hq using fun f => exists_div false (t (ea G c f false)) (a := q) (b := a) (f := φ f) (by rw [e1]; exact h1 f)
      ((hF _ (ea_class hc f false)).1 f (ea_at c f false))
    have hφ1 : ∀ f, φ' f ∈ Gr 𝕜 true a q := fun f => by rw [← e1]; exact hφ' f
    have hquot : ∀ (h' : Fun 𝕜) (P : Bool → 𝕜), chain G c t φ' (ell false (P false) * h') P = chain G c t φ h' P := by
      intro h' P
      funext f
      simp only [chain, hq f, Pi.mul_apply, ell]
      rw [pt_ea hc t f false]
      linear_combination ((P false - t (ea G c f false)) * h' (pt G c t f) * φ' f P) * h2
    have h0 := ih φ' hφ1 (by
      intro g hg P
      -- a linear functional that is zero on `Z`
      refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff Z _).mp fun ℓ hℓ => ?_
      let ρ : (Fun 𝕜) →ₗ[𝕜] (𝕜 → 𝕜) := LinearMap.pi fun u => ℓ.comp (chainL G c t φ' (mk true (P true) u))
      have hρ : ∀ g u, ρ g u = ℓ (chain G c t φ' g (mk true (P true) u)) := fun _ _ => rfl
      have h5 := zero_count true (a := a + 1) (b := q) ρ (fun g _ => functional_mem hφ1 ℓ g (P true)) (fun u h hh => by
        have h6 := hquot h (mk true (P true) u)
        rw [show mk true (P true) u false = u from mk_other true _ _] at h6
        change ℓ (chain G c t φ' (ell false u * h) (mk true (P true) u)) = 0
        rw [h6]
        exact (Submodule.mem_dualAnnihilator ℓ).mp hℓ _ (hchain h (Gr_le true le_rfl (by omega) hh) _)) g hg
      have h6 := congrFun h5 (P false)
      rw [hρ, show mk true (P true) (P false) = P from mk_eta true P] at h6
      exact h6) (by
      intro e f hI
      have h5 := h3 e f hI
      rw [hq f] at h5
      simp only [Pi.mul_apply, ell, pt_ea hc] at h5
      refine (mul_eq_zero.mp h5).resolve_left fun h6 => ?_
      have h7 : ea G c f false = ea G c e false := ht (sub_eq_zero.mp h6)
      exact C.indep e f hI _ (ea_at c e false) (h7 ▸ ea_at c f false)) (by
      -- the motions are trivial
      let y : Fun 𝕜 := mono 𝕜 1
      have hy : ∀ h ∈ Gr 𝕜 true a q, y * h ∈ Gr 𝕜 true (a + 1) q := fun h hh => by
        have := mul_mem true (mono_mem (𝕜 := 𝕜) 1) hh
        rwa [add_comm 1 a, zero_add] at this
      let H' : (Fun 𝕜) →ₗ[𝕜] (Fun 𝕜) := (LinearMap.mulLeft 𝕜 y).comp W - W.comp (LinearMap.mulLeft 𝕜 y)
      have hH' : ∀ h P, H' h P = W (ell true (P true) * h) P := by
        intro h P
        have h5 : ell true (P true) * h = P true • h - y * h := by
          funext Q; simp only [Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ell, y, mono, pow_one]; ring
        rw [h5, map_sub, map_smul]
        change P true ^ 1 * W h P - W (y * h) P = P true * W h P - W (y * h) P
        rw [pow_one]
      refine ⟨H', fun h hh => ?_, fun v u h hh => ?_⟩
      · have h5 : W h ∈ Gr 𝕜 true a (q + 1) := hW h (Gr_le true (by omega) (by omega) hh)
        have h6 : W (y * h) ∈ Gr 𝕜 true a (q + 1) := hW _ (Gr_le true le_rfl (by omega) (hy h hh))
        have h7 : y * W h ∈ Gr 𝕜 true (a + 1) (q + 1) := by
          have := mul_mem true (mono_mem (𝕜 := 𝕜) 1) h5
          rwa [add_comm 1 a, zero_add] at this
        exact Submodule.sub_mem _ h7 (Gr_le true (by omega) le_rfl h6)
      · rw [mul_left_comm, hquot, hH']
        cases hv : c v with
        | true =>
          rw [mk_self]
          exact hT v hv u h (Gr_le true le_rfl (by omega) hh)
        | false =>
          exact (hF v hv).2 _ (ell_mul_self true _ (Gr_le true le_rfl (by omega) hh)) u)
    intro f
    rw [hq f, h0 f, mul_zero]

end OddCrossing.Grid
