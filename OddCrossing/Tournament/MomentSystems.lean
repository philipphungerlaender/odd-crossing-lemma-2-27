import OddCrossing.LinearAlgebra
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! **Systems of moment equations.** We look at families of vectors `u j` in given subspaces of a space `E` with `∑ x j ^ d • u j = 0` for all
`d < k`. For a sequence of different numbers and all words that assign a type to every number, the dimensions of the solution spaces satisfy
an exact recursion, and an average over all words bounds them. -/

set_option linter.unusedSectionVars false

noncomputable section
open Finset Module
open scoped Classical BigOperators

namespace OddCrossing

section Counts

variable {P : Type} [Fintype P]

/-- The bound for the average. It is a polynomial of degree two in the degree `a`, and it satisfies the recursion with equality. -/
def boundFun (N m a₀ σ r : ℝ) (l : ℕ) (a : ℝ) : ℝ :=
  N * ((a - a₀ / m * l) ^ 2 + a₀ / m * (1 - a₀ / m) * l + r ^ 2) / (2 * r) + σ * l / m

theorem boundFun_step {N m a₀ σ r : ℝ} (hm : m ≠ 0) (hr : r ≠ 0) (l : ℕ) (a : ℝ) :
    (m - a₀) * boundFun N m a₀ σ r l (a + 1) + a₀ * boundFun N m a₀ σ r l a + σ = m * boundFun N m a₀ σ r (l + 1) (a + 1) := by
  unfold boundFun
  push_cast
  field_simp
  ring

theorem boundFun_nonneg {N m a₀ σ r : ℝ} (hN : 0 ≤ N) (hm : 0 < m) (ha₀ : 0 ≤ a₀) (ha₀m : a₀ ≤ m) (hσ : 0 ≤ σ) (hr : 0 < r) (l : ℕ) (a : ℝ) :
    0 ≤ boundFun N m a₀ σ r l a := by
  have h1 : 0 ≤ a₀ / m := div_nonneg ha₀ hm.le
  have h2 : 0 ≤ 1 - a₀ / m := sub_nonneg.mpr ((div_le_one hm).mpr ha₀m)
  unfold boundFun
  positivity

theorem sum_snoc {l : ℕ} (f : (Fin (l + 1) → P) → ℝ) :
    ∑ w, f w = ∑ w : Fin l → P, ∑ p, f (Fin.snoc (α := fun _ => P) w p) := by
  rw [← (Fin.snocEquiv fun _ : Fin (l + 1) => P).sum_comp, Fintype.sum_prod_type, sum_comm]
  rfl

/-- The number of points with a given type. -/
def typeCount {l : ℕ} (w : Fin l → P) (p : P) : ℕ := ∑ i, if w i = p then 1 else 0

theorem typeCount_snoc {l : ℕ} (w : Fin l → P) (q p : P) :
    typeCount (Fin.snoc (α := fun _ => P) w q) p = typeCount w p + if q = p then 1 else 0 := by
  unfold typeCount
  rw [Fin.sum_univ_castSucc, Fin.snoc_last]
  congr 1
  exact sum_congr rfl fun i _ => by rw [Fin.snoc_castSucc]

/-- **Most assignments have about the same number of points for every type.** -/
theorem sum_typeCount (hm : 0 < (Fintype.card P : ℝ)) (l : ℕ) :
    ∑ w : Fin l → P, ∑ p, ((typeCount w p : ℝ) - l / Fintype.card P) ^ 2 ≤ (Fintype.card P : ℝ) ^ l * l := by
  induction l with
  | zero =>
    refine le_of_eq ?_
    rw [Nat.cast_zero, mul_zero]
    refine sum_eq_zero fun w _ => sum_eq_zero fun p _ => ?_
    have h1 : typeCount w p = 0 := by unfold typeCount; rw [univ_eq_empty, sum_empty]
    rw [h1]; simp
  | succ l ih =>
    rw [sum_snoc]
    set m : ℝ := (Fintype.card P : ℝ) with hmdef
    have h1 : ∀ w : Fin l → P, ∑ q, ∑ p, ((typeCount (Fin.snoc (α := fun _ => P) w q) p : ℝ) - ((l + 1 : ℕ) : ℝ) / m) ^ 2 =
        m * ∑ p, ((typeCount w p : ℝ) - l / m) ^ 2 + (m - 1) := by
      intro w
      rw [sum_comm, mul_sum]
      have h2 : ∀ p : P, ∑ q, ((typeCount (Fin.snoc (α := fun _ => P) w q) p : ℝ) - ((l + 1 : ℕ) : ℝ) / m) ^ 2 =
          m * ((typeCount w p : ℝ) - l / m) ^ 2 + (1 - 1 / m) := by
        intro p
        have h3 : ∀ q : P, ((typeCount (Fin.snoc (α := fun _ => P) w q) p : ℝ) - ((l + 1 : ℕ) : ℝ) / m) ^ 2 =
            ((typeCount w p : ℝ) - ((l + 1 : ℕ) : ℝ) / m) ^ 2 + if q = p then 2 * ((typeCount w p : ℝ) - ((l + 1 : ℕ) : ℝ) / m) + 1 else 0 := by
          intro q
          rw [typeCount_snoc]
          split_ifs
          · push_cast; ring
          · push_cast; ring
        rw [sum_congr rfl fun q _ => h3 q, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← hmdef, sum_ite_eq' univ p]
        rw [ite_eq_left (mem_univ p)]
        push_cast
        field_simp
        ring
      rw [sum_congr rfl fun p _ => h2 p, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← hmdef]
      congr 1
      field_simp
    rw [sum_congr rfl fun w _ => h1 w, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [← hmdef]
    have h4 := mul_le_mul_of_nonneg_left ih hm.le
    have h5 : 0 < m ^ l := pow_pos hm l
    rw [pow_succ]
    nlinarith

end Counts

section Basic

variable {K E J : Type} [Field K] [AddCommGroup E] [Module K E] [Fintype J]

/-- The moment of order `d`. -/
def moment (x : J → K) (d : ℕ) : (J → E) →ₗ[K] E := ∑ j, x j ^ d • LinearMap.proj (R := K) (φ := fun _ : J => E) j

theorem moment_apply (x : J → K) (d : ℕ) (u : J → E) : moment x d u = ∑ j, x j ^ d • u j := by
  rw [moment, LinearMap.sum_apply]; rfl

/-- The families of vectors in the subspaces `G j` whose moments of order `d < m` lie in `C d`. -/
def momSol (x : J → K) (G : J → Submodule K E) (C : ℕ → Submodule K E) (m : ℕ) : Submodule K (J → E) :=
  (⨅ j, (G j).comap (LinearMap.proj j)) ⊓ ⨅ d : Fin m, (C d).comap (moment x d)

theorem mem_momSol {x : J → K} {G : J → Submodule K E} {C : ℕ → Submodule K E} {m : ℕ} {u : J → E} :
    u ∈ momSol x G C m ↔ (∀ j, u j ∈ G j) ∧ ∀ d < m, ∑ j, x j ^ d • u j ∈ C d := by
  rw [momSol, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_iInf]
  refine and_congr Iff.rfl ⟨fun h d hd => ?_, fun h d => ?_⟩
  · have := h ⟨d, hd⟩; rwa [Submodule.mem_comap, moment_apply] at this
  · rw [Submodule.mem_comap, moment_apply]; exact h d d.isLt

theorem momSol_mono (x : J → K) {G G' : J → Submodule K E} {C C' : ℕ → Submodule K E} {m m' : ℕ} (hG : ∀ j, G j ≤ G' j) (hm : m' ≤ m)
    (hC : ∀ d < m', C d ≤ C' d) : momSol x G C m ≤ momSol x G' C' m' := fun u hu => by
  rw [mem_momSol] at hu ⊢
  exact ⟨fun j => hG j (hu.1 j), fun d hd => hC d hd (hu.2 d (hd.trans_le hm))⟩

/-- **The lower bound for the dimension.** We count the conditions for families in a subspace `L`. -/
theorem sum_finrank_le_momSol [FiniteDimensional K E] (x : J → K) (G : J → Submodule K E) (C : ℕ → Submodule K E) (m : ℕ) (L : Submodule K E) :
    ∑ j, finrank K (L ⊓ G j : Submodule K E) ≤
      finrank K (momSol x (fun j => L ⊓ G j) C m) + ∑ d ∈ range m, (finrank K L - finrank K (L ⊓ C d : Submodule K E)) := by
  let S : Submodule K (J → E) := ⨅ j, (L ⊓ G j).comap (LinearMap.proj j)
  let f : (J → E) →ₗ[K] (∀ d : Fin m, E ⧸ C d) := LinearMap.pi fun d => (C d).mkQ.comp (moment x d)
  have h1 := finrank_inf_ker_add S f
  have h2 : S ⊓ LinearMap.ker f = momSol x (fun j => L ⊓ G j) C m := by
    ext u
    rw [Submodule.mem_inf, LinearMap.mem_ker, momSol, Submodule.mem_inf, Submodule.mem_iInf (fun d : Fin m => (C d).comap (moment x d))]
    refine and_congr Iff.rfl ⟨fun h d => ?_, fun h => funext fun d => ?_⟩
    · have h3 := congrFun h d
      exact (Submodule.Quotient.mk_eq_zero (C d)).mp h3
    · exact (Submodule.Quotient.mk_eq_zero (C d)).mpr (h d)
  have h3 : finrank K S = ∑ j, finrank K (L ⊓ G j : Submodule K E) := finrank_iInf_comap_proj fun j => L ⊓ G j
  have h4 : finrank K (S.map f) ≤ ∑ d ∈ range m, (finrank K L - finrank K (L ⊓ C d : Submodule K E)) := by
    have h5 : S.map f ≤ ⨅ d : Fin m, (L.map (C d).mkQ).comap (LinearMap.proj d) := by
      rintro _ ⟨u, hu, rfl⟩
      rw [Submodule.mem_iInf]
      intro d
      refine Submodule.mem_map.mpr ⟨moment x d u, ?_, rfl⟩
      rw [moment_apply]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ((Submodule.mem_iInf _).mp hu j).1
    refine (Submodule.finrank_mono h5).trans (le_of_eq ?_)
    rw [finrank_iInf_comap_proj, ← Fin.sum_univ_eq_sum_range (fun d => finrank K L - finrank K (L ⊓ C d : Submodule K E))]
    refine sum_congr rfl fun d _ => ?_
    have h6 := finrank_inf_ker_add L (C d).mkQ
    rw [Submodule.ker_mkQ] at h6
    omega
  rw [h2] at h1
  omega

/-- The lower bound for equations. -/
theorem sum_finrank_le_momSol_bot [FiniteDimensional K E] (x : J → K) (G : J → Submodule K E) (k : ℕ) (L : Submodule K E) :
    ∑ j, finrank K (L ⊓ G j : Submodule K E) ≤ finrank K (momSol x G (fun _ => ⊥) k) + k * finrank K L := by
  have h1 := sum_finrank_le_momSol x G (fun _ => ⊥) k L
  have h2 : finrank K (momSol x (fun j => L ⊓ G j) (fun _ => ⊥) k) ≤ finrank K (momSol x G (fun _ => ⊥) k) :=
    Submodule.finrank_mono (momSol_mono x (fun _ => inf_le_right) le_rfl fun _ _ => le_rfl)
  have h3 : ∑ d ∈ range k, (finrank K L - finrank K (L ⊓ (⊥ : Submodule K E) : Submodule K E)) = k * finrank K L := by
    rw [inf_bot_eq, finrank_bot, Nat.sub_zero, sum_const, card_range, smul_eq_mul]
  omega

end Basic

section Words

variable {K E I : Type} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E]

/-- The solutions for a word: the `j`-th vector lies in the subspace of the type `w j`, and it has the number `t j`. -/
def wordSol (t : ℕ → K) (G : I → Submodule K E) (k : ℕ) {l : ℕ} (w : Fin l → I) : Submodule K (Fin l → E) :=
  momSol (fun j : Fin l => t j) (fun j => G (w j)) (fun _ => ⊥) k

theorem mem_wordSol {t : ℕ → K} {G : I → Submodule K E} {k l : ℕ} {w : Fin l → I} {u : Fin l → E} :
    u ∈ wordSol t G k w ↔ (∀ j, u j ∈ G (w j)) ∧ ∀ d < k, ∑ j : Fin l, t j ^ d • u j = 0 := mem_momSol

/-- The vectors that solve the equations at the next number. -/
def valSpace (t : ℕ → K) (G : I → Submodule K E) (k : ℕ) {l : ℕ} (w : Fin l → I) : Submodule K E where
  carrier := {y | ∃ u : Fin l → E, (∀ j, u j ∈ G (w j)) ∧ ∀ d < k, ∑ j : Fin l, t j ^ d • u j = t l ^ d • y}
  zero_mem' := ⟨0, fun j => Submodule.zero_mem _, fun d _ => by simp⟩
  add_mem' := by
    rintro y y' ⟨u, hu, h⟩ ⟨u', hu', h'⟩
    refine ⟨u + u', fun j => Submodule.add_mem _ (hu j) (hu' j), fun d hd => ?_⟩
    rw [smul_add, ← h d hd, ← h' d hd, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => smul_add _ _ _
  smul_mem' := by
    rintro c y ⟨u, hu, h⟩
    refine ⟨c • u, fun j => Submodule.smul_mem _ _ (hu j), fun d hd => ?_⟩
    rw [smul_comm, ← h d hd, smul_sum]
    exact sum_congr rfl fun j _ => smul_comm _ _ _

theorem mem_valSpace {t : ℕ → K} {G : I → Submodule K E} {k l : ℕ} {w : Fin l → I} {y : E} :
    y ∈ valSpace t G k w ↔ ∃ u : Fin l → E, (∀ j, u j ∈ G (w j)) ∧ ∀ d < k, ∑ j : Fin l, t j ^ d • u j = t l ^ d • y := Iff.rfl

theorem valSpace_zero (t : ℕ → K) (G : I → Submodule K E) {l : ℕ} (w : Fin l → I) : valSpace t G 0 w = ⊤ := by
  rw [eq_top_iff]
  exact fun y _ => ⟨0, fun j => Submodule.zero_mem _, fun d hd => absurd hd (Nat.not_lt_zero d)⟩

theorem finrank_wordSol_zero (t : ℕ → K) (G : I → Submodule K E) {l : ℕ} (w : Fin l → I) :
    finrank K (wordSol t G 0 w) = ∑ j, finrank K (G (w j)) := by
  have h1 : wordSol t G 0 w = ⨅ j, (G (w j)).comap (LinearMap.proj j) := by
    ext u
    rw [mem_wordSol, Submodule.mem_iInf]
    exact ⟨fun h => h.1, fun h => ⟨h, fun d hd => absurd hd (Nat.not_lt_zero d)⟩⟩
  rw [h1]
  exact finrank_iInf_comap_proj fun j => G (w j)

/-- **One more number.** -/
theorem finrank_wordSol_snoc (t : ℕ → K) (G : I → Submodule K E) (k : ℕ) {l : ℕ} (w : Fin l → I) (p : I) :
    finrank K (wordSol t G k (Fin.snoc (α := fun _ => I) w p)) = finrank K (wordSol t G k w) + finrank K (valSpace t G k w ⊓ G p : Submodule K E) := by
  set S := wordSol t G k (Fin.snoc (α := fun _ => I) w p) with hS
  have hmem : ∀ u : Fin (l + 1) → E, u ∈ S ↔ ((∀ j : Fin l, u j.castSucc ∈ G (w j)) ∧ u (Fin.last l) ∈ G p) ∧
      ∀ d < k, ∑ j : Fin l, t j ^ d • u j.castSucc + t l ^ d • u (Fin.last l) = 0 := by
    intro u
    rw [hS, mem_wordSol]
    refine and_congr ⟨fun h => ⟨fun j => ?_, ?_⟩, fun h j => ?_⟩ (forall₂_congr fun d _ => ?_)
    · have := h j.castSucc; rwa [Fin.snoc_castSucc] at this
    · have := h (Fin.last l); rwa [Fin.snoc_last] at this
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · rw [Fin.snoc_last]; exact h.2
      · rw [Fin.snoc_castSucc]; exact h.1 j
    · rw [Fin.sum_univ_castSucc]; rfl
  let f : (Fin (l + 1) → E) →ₗ[K] E := LinearMap.proj (Fin.last l)
  let ρ : (Fin (l + 1) → E) →ₗ[K] (Fin l → E) := LinearMap.funLeft K E Fin.castSucc
  have h1 := finrank_inf_ker_add S f
  have h2 := finrank_inf_ker_add (S ⊓ LinearMap.ker f) ρ
  have h3 : S ⊓ LinearMap.ker f ⊓ LinearMap.ker ρ = ⊥ := by
    rw [eq_bot_iff]
    rintro u ⟨⟨_, h4⟩, h5⟩
    refine (Submodule.mem_bot K).mpr (funext fun j => ?_)
    refine Fin.lastCases ?_ (fun j => ?_) j
    · exact h4
    · exact congrFun (LinearMap.mem_ker.mp h5) j
  have h4 : (S ⊓ LinearMap.ker f).map ρ = wordSol t G k w := by
    ext v
    rw [Submodule.mem_map, mem_wordSol]
    constructor
    · rintro ⟨u, ⟨h5, h6⟩, rfl⟩
      have h7 := (hmem u).mp h5
      refine ⟨h7.1.1, fun d hd => ?_⟩
      have h8 := h7.2 d hd
      rw [show u (Fin.last l) = 0 from h6, smul_zero, add_zero] at h8
      exact h8
    · rintro ⟨h5, h6⟩
      refine ⟨Fin.snoc (α := fun _ => E) v 0, ⟨(hmem _).mpr ⟨⟨fun j => ?_, ?_⟩, fun d hd => ?_⟩, ?_⟩, funext fun j => ?_⟩
      · rw [Fin.snoc_castSucc]; exact h5 j
      · rw [Fin.snoc_last]; exact Submodule.zero_mem _
      · rw [Fin.snoc_last, smul_zero, add_zero, ← h6 d hd]
        exact sum_congr rfl fun j _ => by rw [Fin.snoc_castSucc]
      · exact LinearMap.mem_ker.mpr (Fin.snoc_last (α := fun _ => E) _ _)
      · exact Fin.snoc_castSucc (α := fun _ => E) _ _ _
  have h5 : S.map f = valSpace t G k w ⊓ G p := by
    ext y
    rw [Submodule.mem_map, Submodule.mem_inf, mem_valSpace]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have h6 := (hmem u).mp hu
      refine ⟨⟨fun j => -u j.castSucc, fun j => Submodule.neg_mem _ (h6.1.1 j), fun d hd => ?_⟩, h6.1.2⟩
      have h7 := eq_neg_of_add_eq_zero_right (h6.2 d hd)
      change _ = t l ^ d • u (Fin.last l)
      rw [h7, ← sum_neg_distrib]
      exact sum_congr rfl fun j _ => smul_neg _ _
    · rintro ⟨⟨v, h6, h7⟩, h8⟩
      refine ⟨Fin.snoc (α := fun _ => E) (fun j => -v j) y, (hmem _).mpr ⟨⟨fun j => ?_, ?_⟩, fun d hd => ?_⟩, ?_⟩
      · rw [Fin.snoc_castSucc]; exact Submodule.neg_mem _ (h6 j)
      · rw [Fin.snoc_last]; exact h8
      · rw [Fin.snoc_last, ← h7 d hd, ← sum_add_distrib]
        exact sum_eq_zero fun j _ => by rw [Fin.snoc_castSucc, smul_neg, neg_add_cancel]
      · change Fin.snoc (α := fun _ => E) (fun j => -v j) y (Fin.last l) = y
        exact Fin.snoc_last _ _
  rw [h3, finrank_bot, h4, zero_add] at h2
  rw [h5, ← h2] at h1
  exact h1.symm

/-- **One more equation.** -/
theorem finrank_wordSol_succ_add {t : ℕ → K} (ht : Function.Injective t) (G : I → Submodule K E) (k : ℕ) {l : ℕ} (w : Fin l → I) :
    finrank K (wordSol t G (k + 1) w) + finrank K (valSpace t G (k + 1) w) = finrank K (wordSol t G k w) := by
  have hne : ∀ j : Fin l, t j - t l ≠ 0 := fun j => sub_ne_zero.mpr fun h => absurd (ht h) (by have := j.isLt; omega)
  let D : (Fin l → E) →ₗ[K] (Fin l → E) := LinearMap.pi fun j => (t j - t l) • LinearMap.proj j
  have hD : ∀ u j, D u j = (t j - t l) • u j := fun _ _ => rfl
  have hDi : Function.Injective D := fun u v h => funext fun j => by
    have h1 := congrFun h j
    rw [hD, hD] at h1
    exact smul_right_injective E (hne j) h1
  let D' : (Fin l → E) →ₗ[K] (Fin l → E) := LinearMap.pi fun j => (t j - t l)⁻¹ • LinearMap.proj j
  have hD' : ∀ u j, D' u j = (t j - t l)⁻¹ • u j := fun _ _ => rfl
  have hDD : ∀ u, D (D' u) = u := fun u => funext fun j => by rw [hD, hD', smul_smul, mul_inv_cancel₀ (hne j), one_smul]
  set Z : Submodule K (Fin l → E) := (wordSol t G k w).map D' with hZ
  let f : (Fin l → E) →ₗ[K] E := ∑ j, LinearMap.proj j
  have hf : ∀ u, f u = ∑ j, u j := fun u => by
    change (∑ j, LinearMap.proj (R := K) (φ := fun _ : Fin l => E) j) u = _
    rw [LinearMap.sum_apply]; rfl
  -- the solutions of the scaled equations
  have hZmem : ∀ u, u ∈ Z ↔ (∀ j, u j ∈ G (w j)) ∧ ∀ d < k + 1, ∑ j : Fin l, t j ^ d • u j = t l ^ d • f u := by
    intro u
    rw [hZ, Submodule.mem_map]
    constructor
    · rintro ⟨v, hv, rfl⟩
      have h1 := mem_wordSol.mp hv
      refine ⟨fun j => Submodule.smul_mem _ _ (h1.1 j), fun d => ?_⟩
      induction d with
      | zero => intro _; rw [hf]; simp
      | succ d ih =>
        intro hd
        have h2 := ih (by omega)
        have h3 := h1.2 d (by omega)
        have h4 : ∀ j : Fin l, t j ^ (d + 1) • D' v j = t j ^ d • v j + t l • t j ^ d • D' v j := by
          intro j
          have h5 : v j = (t j - t l) • D' v j := by rw [← hD, hDD]
          rw [h5, smul_smul, smul_smul, ← add_smul]
          congr 1; ring
        rw [sum_congr rfl fun j _ => h4 j, sum_add_distrib, h3, zero_add, ← smul_sum, h2, smul_smul, pow_succ, mul_comm]
    · rintro ⟨h1, h2⟩
      refine ⟨D u, mem_wordSol.mpr ⟨fun j => Submodule.smul_mem _ _ (h1 j), fun d hd => ?_⟩, hDi (hDD _)⟩
      have h3 := h2 (d + 1) (by omega)
      have h4 := h2 d (by omega)
      have h5 : ∀ j : Fin l, t j ^ d • D u j = t j ^ (d + 1) • u j - t l • t j ^ d • u j := by
        intro j
        rw [hD, smul_smul, smul_smul, ← sub_smul]
        congr 1; ring
      rw [sum_congr rfl fun j _ => h5 j, sum_sub_distrib, ← smul_sum, h3, h4, smul_smul, pow_succ, mul_comm, sub_self]
  have h1 := finrank_inf_ker_add Z f
  have h2 : Z ⊓ LinearMap.ker f = wordSol t G (k + 1) w := by
    ext u
    rw [Submodule.mem_inf, hZmem, mem_wordSol, LinearMap.mem_ker]
    constructor
    · rintro ⟨⟨h3, h4⟩, h5⟩
      exact ⟨h3, fun d hd => by rw [h4 d hd, h5, smul_zero]⟩
    · rintro ⟨h3, h4⟩
      have h5 : f u = 0 := by
        have h6 := h4 0 (by omega)
        rw [hf, ← h6]
        exact sum_congr rfl fun j _ => by rw [pow_zero, one_smul]
      exact ⟨⟨h3, fun d hd => by rw [h4 d hd, h5, smul_zero]⟩, h5⟩
  have h3 : Z.map f = valSpace t G (k + 1) w := by
    ext y
    rw [Submodule.mem_map, mem_valSpace]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u, (hZmem u).mp hu⟩
    · rintro ⟨u, h4, h5⟩
      have h6 : f u = y := by
        have h7 := h5 0 (by omega)
        rw [pow_zero, one_smul] at h7
        rw [hf, ← h7]
        exact sum_congr rfl fun j _ => by rw [pow_zero, one_smul]
      exact ⟨u, (hZmem u).mpr ⟨h4, fun d hd => by rw [h5 d hd, h6]⟩, h6⟩
  have h4 : finrank K Z = finrank K (wordSol t G k w) := by
    have h5 : Function.Injective D' := fun u v h => by rw [← hDD u, ← hDD v, h]
    exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective D' h5 _)).symm
  rw [h2, h3, h4] at h1
  exact h1

end Words

section Average

variable {K E I : Type} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E] [Fintype I]

/-- How much the dimensions of the intersections with the subspaces `G i` exceed the multiple `a₀` of the dimension. -/
def excess (G : I → Submodule K E) (a₀ : ℝ) (W : Submodule K E) : ℝ :=
  ∑ i, (finrank K (W ⊓ G i : Submodule K E) : ℝ) - a₀ * finrank K W

theorem sum_words (g : I → ℝ) (l : ℕ) :
    (Fintype.card I : ℝ) * ∑ w : Fin l → I, ∑ j, g (w j) = (Fintype.card I : ℝ) ^ l * l * ∑ i, g i := by
  induction l with
  | zero => simp
  | succ l ih =>
    have h1 : ∀ w : Fin l → I, ∑ i, ∑ j, g (Fin.snoc (α := fun _ => I) w i j) = Fintype.card I * ∑ j, g (w j) + ∑ i, g i := by
      intro w
      rw [← nsmul_eq_mul, ← card_univ, ← sum_const, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [Fin.sum_univ_castSucc, Fin.snoc_last]
      congr 1
      exact sum_congr rfl fun j _ => by rw [Fin.snoc_castSucc]
    rw [sum_snoc, sum_congr rfl fun w _ => h1 w, sum_add_distrib, ← mul_sum, ih, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring

/-- The sum over all words without equations. -/
theorem sum_wordSol_zero {t : ℕ → K} {G : I → Submodule K E} (l : ℕ) :
    (Fintype.card I : ℝ) * ∑ w : Fin l → I, (finrank K (wordSol t G 0 w) : ℝ) =
      (Fintype.card I : ℝ) ^ l * l * ∑ i, (finrank K (G i) : ℝ) := by
  rw [← sum_words]
  congr 1
  refine sum_congr rfl fun w _ => ?_
  rw [finrank_wordSol_zero]
  push_cast
  rfl

/-- **The bound for the sum over all words.** Only the spaces of the vectors at the next number are used. -/
theorem sum_wordSol_bound {t : ℕ → K} (ht : Function.Injective t) {G : I → Submodule K E} {a₀ σ r : ℝ} (hm : 0 < (Fintype.card I : ℝ))
    (ha₀ : 0 ≤ a₀) (ha₀m : a₀ ≤ Fintype.card I) (hσ : 0 ≤ σ) (hr : 0 < r) :
    ∀ l k : ℕ, (∀ l' < l, ∀ w : Fin l' → I, ∀ k' ≤ k, excess G a₀ (valSpace t G k' w) ≤ σ) →
      ∑ w : Fin l → I, (finrank K (wordSol t G k w) : ℝ) ≤
        (Fintype.card I : ℝ) ^ l * boundFun (finrank K E) (Fintype.card I) a₀ σ r l k := by
  have hD : (0 : ℝ) ≤ finrank K E := Nat.cast_nonneg _
  set m : ℝ := (Fintype.card I : ℝ) with hmdef
  have hp0 : 0 ≤ a₀ / m := div_nonneg ha₀ hm.le
  have hp1 : 0 ≤ 1 - a₀ / m := sub_nonneg.mpr ((div_le_one hm).mpr ha₀m)
  -- without equations
  have h0 : ∀ l : ℕ, (∀ l' < l, ∀ w : Fin l' → I, ∀ k' ≤ 0, excess G a₀ (valSpace t G k' w) ≤ σ) →
      ∑ w : Fin l → I, (finrank K (wordSol t G 0 w) : ℝ) ≤ m ^ l * boundFun (finrank K E) m a₀ σ r l 0 := by
    intro l h
    have h1 := sum_wordSol_zero (t := t) (G := G) l
    rw [← hmdef] at h1
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · rw [Nat.cast_zero, mul_zero, zero_mul] at h1
      rw [(mul_eq_zero.mp h1).resolve_left hm.ne']
      exact mul_nonneg (pow_nonneg hm.le _) (boundFun_nonneg hD hm ha₀ ha₀m hσ hr _ _)
    · obtain ⟨w⟩ : Nonempty (Fin 0 → I) := ⟨Fin.elim0⟩
      have h2 := h 0 hl w 0 le_rfl
      rw [excess, valSpace_zero, finrank_top] at h2
      have h2' : ∀ i, (finrank K (⊤ ⊓ G i : Submodule K E) : ℝ) = finrank K (G i) := fun i => by rw [top_inf_eq]
      rw [sum_congr rfl fun i _ => h2' i] at h2
      have h3 : (l : ℝ) * ∑ i, (finrank K (G i) : ℝ) ≤ m * boundFun (finrank K E) m a₀ σ r l 0 := by
        have h4 : ((finrank K E : ℝ)) * (a₀ / m * l) ≤
            finrank K E * (((0 : ℝ) - a₀ / m * l) ^ 2 + a₀ / m * (1 - a₀ / m) * l + r ^ 2) / (2 * r) := by
          rw [le_div_iff₀ (by positivity)]
          have h5 : 0 ≤ a₀ / m * (1 - a₀ / m) * l := by positivity
          have h6 : a₀ / m * l * (2 * r) ≤ ((0 : ℝ) - a₀ / m * l) ^ 2 + a₀ / m * (1 - a₀ / m) * l + r ^ 2 := by
            nlinarith [sq_nonneg (a₀ / m * l - r)]
          calc _ = (finrank K E : ℝ) * (a₀ / m * l * (2 * r)) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left h6 hD
        have h5 : m * ((finrank K E : ℝ) * (a₀ / m * l) + σ * l / m) = l * (a₀ * finrank K E + σ) := by field_simp
        calc (l : ℝ) * ∑ i, (finrank K (G i) : ℝ) ≤ l * (a₀ * finrank K E + σ) := by
              refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _); linarith
          _ = m * ((finrank K E : ℝ) * (a₀ / m * l) + σ * l / m) := h5.symm
          _ ≤ _ := by
            refine mul_le_mul_of_nonneg_left ?_ hm.le
            unfold boundFun
            linarith
      have h4 : m * ∑ w : Fin l → I, (finrank K (wordSol t G 0 w) : ℝ) ≤ m * (m ^ l * boundFun (finrank K E) m a₀ σ r l 0) := by
        rw [h1, mul_assoc]
        calc _ ≤ m ^ l * (m * boundFun (finrank K E) m a₀ σ r l 0) := mul_le_mul_of_nonneg_left h3 (pow_nonneg hm.le _)
          _ = _ := by ring
      exact le_of_mul_le_mul_left h4 hm
  intro l
  induction l with
  | zero =>
    intro k _
    have h1 : ∀ w : Fin 0 → I, finrank K (wordSol t G k w) = 0 := fun w =>
      Module.finrank_zero_of_subsingleton
    rw [sum_eq_zero fun w _ => by rw [h1 w, Nat.cast_zero]]
    exact mul_nonneg (pow_nonneg hm.le _) (boundFun_nonneg hD hm ha₀ ha₀m hσ hr _ _)
  | succ l ih =>
    intro k h
    rcases k with _ | k
    · exact_mod_cast h0 (l + 1) h
    · have h1 := ih (k + 1) fun l' hl' w k' hk' => h l' (by omega) w k' hk'
      have h2 := ih k fun l' hl' w k' hk' => h l' (by omega) w k' (by omega)
      have h3 := boundFun_step (N := (finrank K E : ℝ)) (a₀ := a₀) (σ := σ) hm.ne' hr.ne' l (k : ℝ)
      have h4 : ∀ w : Fin l → I, ∑ i, (finrank K (wordSol t G (k + 1) (Fin.snoc (α := fun _ => I) w i)) : ℝ) ≤
          (m - a₀) * finrank K (wordSol t G (k + 1) w) + a₀ * finrank K (wordSol t G k w) + σ := by
        intro w
        have h5 := h l (Nat.lt_succ_self l) w (k + 1) le_rfl
        rw [excess] at h5
        have h6 : (finrank K (wordSol t G (k + 1) w) : ℝ) + finrank K (valSpace t G (k + 1) w) = finrank K (wordSol t G k w) := by
          exact_mod_cast finrank_wordSol_succ_add ht G k w
        have h7 : ∑ i, (finrank K (wordSol t G (k + 1) (Fin.snoc (α := fun _ => I) w i)) : ℝ) =
            m * finrank K (wordSol t G (k + 1) w) + ∑ i, (finrank K (valSpace t G (k + 1) w ⊓ G i : Submodule K E) : ℝ) := by
          rw [hmdef, ← nsmul_eq_mul, ← card_univ, ← sum_const, ← sum_add_distrib]
          exact sum_congr rfl fun i _ => by rw [finrank_wordSol_snoc]; push_cast; ring
        rw [h7, ← h6]
        linarith
      rw [sum_snoc]
      refine (sum_le_sum fun w _ => h4 w).trans ?_
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
      push_cast at h1 h2 ⊢
      rw [← hmdef]
      have h5 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr ha₀m)
      have h6 := mul_le_mul_of_nonneg_left h2 ha₀
      calc _ ≤ m ^ l * ((m - a₀) * boundFun (finrank K E) m a₀ σ r l (k + 1) + a₀ * boundFun (finrank K E) m a₀ σ r l k + σ) := by linarith
        _ = _ := by rw [h3]; ring

/-- The bound at the balanced degree. -/
theorem boundFun_balanced {N m a₀ σ r : ℝ} (hN : 0 ≤ N) (hm : 0 < m) (ha₀ : 0 ≤ a₀) (ha₀m : a₀ ≤ m) (hr : 0 < r) {l k : ℕ}
    (hk : a₀ * l = m * k) : boundFun N m a₀ σ r l k ≤ N * (l + r ^ 2) / (2 * r) + σ * l / m := by
  have h1 : (k : ℝ) - a₀ / m * l = 0 := by
    rw [div_mul_eq_mul_div, hk]; field_simp; ring
  have h2 : 0 ≤ a₀ / m := div_nonneg ha₀ hm.le
  have h3 : a₀ / m ≤ 1 := (div_le_one hm).mpr ha₀m
  have h4 : a₀ / m * (1 - a₀ / m) ≤ 1 := by nlinarith
  unfold boundFun
  rw [h1]
  have h5 : N * ((0 : ℝ) ^ 2 + a₀ / m * (1 - a₀ / m) * l + r ^ 2) ≤ N * (l + r ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ hN
    nlinarith [Nat.cast_nonneg (α := ℝ) l, mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (α := ℝ) l)]
  have h6 := div_le_div_of_nonneg_right h5 (by positivity : (0 : ℝ) ≤ 2 * r)
  linarith

/-- **Every excess is almost reached by a space of vectors at the next number.** -/
theorem excess_le_of_valSpace {t : ℕ → K} (ht : Function.Injective t) {G : I → Submodule K E} {a₀ σ r : ℝ} (hm : 0 < (Fintype.card I : ℝ))
    (ha₀ : 0 ≤ a₀) (ha₀m : a₀ ≤ Fintype.card I) (hσ : 0 ≤ σ) (hr : 0 < r) {l k : ℕ} (hk : a₀ * l = Fintype.card I * k)
    (h : ∀ l' < l, ∀ w : Fin l' → I, ∀ k' ≤ k, excess G a₀ (valSpace t G k' w) ≤ σ) (W : Submodule K E) :
    excess G a₀ W * l ≤ σ * l + Fintype.card I * (finrank K E * (l + r ^ 2) / (2 * r)) := by
  have h1 := sum_wordSol_bound ht hm ha₀ ha₀m hσ hr l k h
  have h2 := boundFun_balanced (σ := σ) (Nat.cast_nonneg (α := ℝ) (finrank K E)) hm ha₀ ha₀m hr hk
  set m : ℝ := (Fintype.card I : ℝ) with hmdef
  have hpow : 0 < m ^ l := pow_pos hm l
  have h3 : ∀ w : Fin l → I, ∑ j, (finrank K (W ⊓ G (w j) : Submodule K E) : ℝ) - k * finrank K W ≤ finrank K (wordSol t G k w) := by
    intro w
    have h4 : ∑ j, finrank K (W ⊓ G (w j) : Submodule K E) ≤ finrank K (wordSol t G k w) + k * finrank K W :=
      sum_finrank_le_momSol_bot (fun j : Fin l => t j) (fun j => G (w j)) k W
    have h5 : ((∑ j, finrank K (W ⊓ G (w j) : Submodule K E) : ℕ) : ℝ) ≤ ((finrank K (wordSol t G k w) + k * finrank K W : ℕ) : ℝ) := by
      exact_mod_cast h4
    push_cast at h5
    linarith
  have h4 := sum_le_sum fun (w : Fin l → I) (_ : w ∈ univ) => h3 w
  rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul] at h4
  have h5 := sum_words (fun i => (finrank K (W ⊓ G i : Submodule K E) : ℝ)) l
  push_cast at h4
  rw [← hmdef] at h4 h5
  have h6 : excess G a₀ W = ∑ i, (finrank K (W ⊓ G i : Submodule K E) : ℝ) - a₀ * finrank K W := rfl
  have h7 : m * (∑ w : Fin l → I, ∑ j, (finrank K (W ⊓ G (w j) : Submodule K E) : ℝ) - m ^ l * (k * finrank K W)) = m ^ l * (excess G a₀ W * l) := by
    rw [mul_sub, h5, h6]
    have : m * (m ^ l * (k * finrank K W)) = m ^ l * ((m * k) * finrank K W) := by ring
    rw [this, ← hk]; ring
  have h8 : m * (m ^ l * (finrank K E * (l + r ^ 2) / (2 * r) + σ * l / m)) =
      m ^ l * (σ * l + m * (finrank K E * (l + r ^ 2) / (2 * r))) := by field_simp; ring
  have h9 := mul_le_mul_of_nonneg_left (h4.trans (h1.trans (mul_le_mul_of_nonneg_left h2 hpow.le))) hm.le
  rw [h7, h8] at h9
  exact le_of_mul_le_mul_left h9 hpow

end Average

section Nodes

variable {K V : Type} [Field K] [Fintype V]

/-- The number of the positions with a given type. -/
theorem typeCount_eq_card {l : ℕ} (w : Fin l → V) (p : V) : typeCount w p = #{j | w j = p} := by
  rw [typeCount, card_filter]

theorem sum_eq_sum_typeCount {l : ℕ} (w : Fin l → V) (g : V → ℕ) : ∑ j, g (w j) = ∑ p, typeCount w p * g p := by
  unfold typeCount
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_eq_single (w j)]
  · rw [ite_eq_left rfl, one_mul]
  · intro p _ hp; rw [ite_eq_right (Ne.symm hp), zero_mul]
  · exact fun h => absurd (mem_univ _) h

/-- **From a word to the same number of points for every type.** -/
theorem exists_nodes_of_word {t : ℕ → K} (ht : Function.Injective t) {l : ℕ} (w : Fin l → V) (n : ℕ) :
    ∃ x : Fin n × V → K, Function.Injective x ∧ ∀ (E : Type) [AddCommGroup E] [Module K E] [FiniteDimensional K E] (Γ : V → Submodule K E) (k : ℕ),
      finrank K (momSol x (fun v => Γ v.2) (fun _ => ⊥) k) ≤ finrank K (wordSol t Γ k w) + (∑ p, (n - typeCount w p)) * finrank K E := by
  let J : V → Finset (Fin l) := fun p => {j | w j = p}
  have hJ : ∀ p, (J p).card = typeCount w p := fun p => (typeCount_eq_card w p).symm
  let φ : ∀ p, Fin (J p).card ↪o Fin l := fun p => (J p).orderEmbOfFin rfl
  have hφ : ∀ p i, w (φ p i) = p := fun p i => by
    have := (J p).orderEmbOfFin_mem rfl i
    exact (mem_filter.mp this).2
  let Old : Fin n × V → Prop := fun v => (v.1 : ℕ) < (J v.2).card
  let ν : Fin n × V → ℕ := fun v => if h : (v.1 : ℕ) < (J v.2).card then (φ v.2 ⟨v.1, h⟩ : ℕ) else l + (Fintype.equivFin (Fin n × V) v : ℕ)
  have hold : ∀ v (h : Old v), ν v = (φ v.2 ⟨v.1, h⟩ : ℕ) := fun v h => dite_eq_left h
  have hnew : ∀ v, ¬Old v → ν v = l + (Fintype.equivFin (Fin n × V) v : ℕ) := fun v h => dite_eq_right h
  have hlt : ∀ v, Old v → ν v < l := fun v h => by rw [hold v h]; exact (φ v.2 ⟨v.1, h⟩).isLt
  have htype : ∀ v (h : Old v), w ⟨ν v, hlt v h⟩ = v.2 := fun v h => by
    have h1 : (⟨ν v, hlt v h⟩ : Fin l) = φ v.2 ⟨v.1, h⟩ := Fin.ext (hold v h)
    rw [h1, hφ]
  have hν : Function.Injective ν := by
    intro v v' h
    by_cases h1 : Old v <;> by_cases h2 : Old v'
    · have h3 : v.2 = v'.2 := by
        rw [← htype v h1, ← htype v' h2]
        exact congrArg w (Fin.ext h)
      obtain ⟨i, p⟩ := v
      obtain ⟨i', p'⟩ := v'
      obtain rfl : p = p' := h3
      rw [hold _ h1, hold _ h2] at h
      have h4 := (φ p).injective (Fin.ext h)
      have h5 : (i : ℕ) = i' := by
        have h6 := congrArg (Fin.val (n := (J p).card)) h4
        exact h6
      rw [Fin.ext h5]
    · have h3 := hlt v h1
      rw [h, hnew v' h2] at h3; omega
    · have h3 := hlt v' h2
      rw [← h, hnew v h1] at h3; omega
    · rw [hnew v h1, hnew v' h2] at h
      exact (Fintype.equivFin _).injective (Fin.ext (by omega))
  refine ⟨fun v => t (ν v), ht.comp hν, ?_⟩
  intro E _ _ _ Γ k
  set S := momSol (fun v => t (ν v)) (fun v : Fin n × V => Γ v.2) (fun _ => ⊥) k with hS
  let f : (Fin n × V → E) →ₗ[K] ({v // ¬Old v} → E) := LinearMap.funLeft K E Subtype.val
  let g : (Fin n × V → E) →ₗ[K] (Fin l → E) := LinearMap.pi fun j => ∑ v, if Old v ∧ ν v = j then LinearMap.proj v else 0
  have hg : ∀ u j, g u j = ∑ v, if Old v ∧ ν v = j then u v else 0 := by
    intro u j
    change (∑ v, if Old v ∧ ν v = j then LinearMap.proj (R := K) (φ := fun _ : Fin n × V => E) v else 0) u = _
    rw [LinearMap.sum_apply]
    refine sum_congr rfl fun v _ => ?_
    split_ifs <;> rfl
  have h1 := finrank_inf_ker_add S f
  have h2 := finrank_inf_ker_add (S ⊓ LinearMap.ker f) g
  have hker : ∀ u ∈ LinearMap.ker f, ∀ v, ¬Old v → u v = 0 := fun u hu v hv => congrFun (LinearMap.mem_ker.mp hu) ⟨v, hv⟩
  have h3 : S ⊓ LinearMap.ker f ⊓ LinearMap.ker g = ⊥ := by
    rw [eq_bot_iff]
    rintro u ⟨⟨_, h4⟩, h5⟩
    refine (Submodule.mem_bot K).mpr (funext fun v => ?_)
    by_cases hv : Old v
    · have h6 := congrFun (LinearMap.mem_ker.mp h5) ⟨ν v, hlt v hv⟩
      rw [hg, sum_eq_single v, ite_eq_left ⟨hv, rfl⟩] at h6
      · exact h6
      · intro v' _ hv'
        exact ite_eq_right fun h => hv' (hν h.2)
      · exact fun h => absurd (mem_univ _) h
    · exact hker u h4 v hv
  have h4 : (S ⊓ LinearMap.ker f).map g ≤ wordSol t Γ k w := by
    rintro _ ⟨u, ⟨h5, h6⟩, rfl⟩
    have h7 := mem_momSol.mp h5
    refine mem_wordSol.mpr ⟨fun j => ?_, fun d hd => ?_⟩
    · rw [hg]
      refine Submodule.sum_mem _ fun v _ => ?_
      split_ifs with h8
      · have h9 := htype v h8.1
        have h10 : (⟨ν v, hlt v h8.1⟩ : Fin l) = j := Fin.ext h8.2
        rw [h10] at h9
        rw [h9]; exact h7.1 v
      · exact Submodule.zero_mem _
    · have h8 := (Submodule.mem_bot K).mp (h7.2 d hd)
      rw [← h8, sum_congr rfl fun j _ => by rw [hg, smul_sum], sum_comm]
      refine sum_congr rfl fun v _ => ?_
      by_cases hv : Old v
      · rw [sum_eq_single ⟨ν v, hlt v hv⟩]
        · rw [ite_eq_left ⟨hv, rfl⟩]
        · intro j _ hj
          rw [ite_eq_right fun h => hj (Fin.ext h.2).symm, smul_zero]
        · exact fun h => absurd (mem_univ _) h
      · rw [hker u h6 v hv, smul_zero]
        refine sum_eq_zero fun j _ => ?_
        rw [ite_self, smul_zero]
  have h5 : finrank K (S.map f) ≤ (∑ p, (n - typeCount w p)) * finrank K E := by
    refine (Submodule.finrank_le _).trans (le_of_eq ?_)
    rw [Module.finrank_pi_fintype, sum_const, card_univ, smul_eq_mul]
    congr 1
    rw [Fintype.card_subtype, card_eq_sum_ones, sum_filter, Fintype.sum_prod_type_right]
    refine sum_congr rfl fun p _ => ?_
    rw [← hJ p, ← sum_filter, ← card_eq_sum_ones]
    have h6 : ({i : Fin n | ¬Old (i, p)} : Finset (Fin n)) = ({i : Fin n | ¬(i : ℕ) < (J p).card} : Finset (Fin n)) := rfl
    rw [h6]
    have h7 : #{i : Fin n | ¬(i : ℕ) < (J p).card} = #((range n).filter fun i => ¬i < (J p).card) := by
      rw [← card_map Fin.valEmbedding]
      congr 1
      ext i
      simp only [mem_map, mem_filter, mem_univ, true_and, mem_range, Fin.valEmbedding_apply]
      constructor
      · rintro ⟨a, h8, rfl⟩; exact ⟨a.isLt, h8⟩
      · rintro ⟨h8, h9⟩; exact ⟨⟨i, h8⟩, h9, rfl⟩
    rw [h7]
    have h8 : ((range n).filter fun i => ¬i < (J p).card) = Ico (J p).card n := by
      ext i; rw [mem_filter, mem_range, mem_Ico]; omega
    rw [h8, Nat.card_Ico]
  have h6 := Submodule.finrank_mono h4
  rw [h3, finrank_bot, zero_add] at h2
  omega

/-- A function with integer values and an upper bound has a maximum. -/
theorem exists_max_int {α : Type} [Nonempty α] (f : α → ℤ) (B : ℤ) (h : ∀ a, f a ≤ B) : ∃ a, ∀ a', f a' ≤ f a := by
  obtain ⟨a₀⟩ := ‹Nonempty α›
  obtain ⟨m, ⟨a, ha⟩, hm⟩ := Int.exists_greatest_of_bdd (P := fun z => ∃ a, f a = z) ⟨B, by rintro z ⟨a, rfl⟩; exact h a⟩ ⟨f a₀, a₀, rfl⟩
  exact ⟨a, fun a' => by rw [ha]; exact hm _ ⟨a', rfl⟩⟩

/-- A space with a subspace for every type. -/
structure SubspaceSystem (K V : Type) [Field K] where
  E : Type
  [addCommGroup : AddCommGroup E]
  [module : Module K E]
  [finiteDimensional : FiniteDimensional K E]
  Γ : V → Submodule K E

attribute [instance] SubspaceSystem.addCommGroup SubspaceSystem.module SubspaceSystem.finiteDimensional

/-- **Points for which finitely many systems have almost the expected dimensions.** The bound is uniform in the degrees `k i`. -/
theorem exists_nodes {K V ι : Type} [Field K] [Infinite K] [Fintype V] [Nonempty V] [Fintype ι] (S : ι → SubspaceSystem K V) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ k : ι → ℕ, (∀ i, k i ≤ n * Fintype.card V) → ∃ x : Fin n × V → K, Function.Injective x ∧
      ∀ i, ∃ L : Submodule K (S i).E, (finrank K (momSol x (fun v => (S i).Γ v.2) (fun _ => ⊥) (k i)) : ℝ) ≤
        n * ∑ p, (finrank K (L ⊓ (S i).Γ p : Submodule K (S i).E) : ℝ) - k i * finrank K L + ε * n := by
  set N : ℝ := (Fintype.card V : ℝ) with hNdef
  have hN : 0 < N := by rw [hNdef]; exact_mod_cast Fintype.card_pos
  set C : ℝ := ∑ i, (finrank K (S i).E : ℝ) with hC
  have hC0 : 0 ≤ C := sum_nonneg fun i _ => Nat.cast_nonneg _
  -- the parameters
  set δ : ℝ := ε / (C * (1 + N) + 1) with hδdef
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (2 * C * N / (δ * ε))
  refine ⟨n₀ + 1, fun n hn k hk => ?_⟩
  have hn0 : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn0
  have hn1 : 2 * C * N / (δ * ε) ≤ n := hn₀.trans (by exact_mod_cast (by omega : n₀ ≤ n))
  obtain ⟨t⟩ : Nonempty (ℕ ↪ K) := ⟨Infinite.natEmbedding K⟩
  -- the best subspaces
  have hmax : ∀ i, ∃ L : Submodule K (S i).E, ∀ L' : Submodule K (S i).E,
      (n : ℝ) * ∑ p, (finrank K (L' ⊓ (S i).Γ p : Submodule K (S i).E) : ℝ) - k i * finrank K L' ≤
        n * ∑ p, (finrank K (L ⊓ (S i).Γ p : Submodule K (S i).E) : ℝ) - k i * finrank K L := by
    intro i
    obtain ⟨L, hL⟩ := exists_max_int (fun L : Submodule K (S i).E =>
      (n : ℤ) * ∑ p, (finrank K (L ⊓ (S i).Γ p : Submodule K (S i).E) : ℤ) - k i * finrank K L)
      (n * ∑ _p : V, (finrank K (S i).E : ℤ)) (fun L => by
        have h1 : ∑ p, (finrank K (L ⊓ (S i).Γ p : Submodule K (S i).E) : ℤ) ≤ ∑ _p : V, (finrank K (S i).E : ℤ) :=
          sum_le_sum fun p _ => by exact_mod_cast Submodule.finrank_le _
        have h2 : (0 : ℤ) ≤ k i * finrank K L := by positivity
        have h3 := mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg n)
        linarith)
    refine ⟨L, fun L' => ?_⟩
    have h1 := hL L'
    exact_mod_cast h1
  choose L₀ hL₀ using hmax
  let μ : ι → ℝ := fun i => n * ∑ p, (finrank K (L₀ i ⊓ (S i).Γ p : Submodule K (S i).E) : ℝ) - k i * finrank K (L₀ i)
  have hμ : ∀ i, μ i = n * ∑ p, (finrank K (L₀ i ⊓ (S i).Γ p : Submodule K (S i).E) : ℝ) - k i * finrank K (L₀ i) := fun _ => rfl
  have hμ0 : ∀ i, 0 ≤ μ i := fun i => by
    refine le_trans (le_of_eq ?_) (hL₀ i ⊥)
    have h1 : ∀ p, (finrank K (⊥ ⊓ (S i).Γ p : Submodule K (S i).E) : ℝ) = 0 := fun p => by rw [bot_inf_eq, finrank_bot, Nat.cast_zero]
    rw [sum_eq_zero fun p _ => h1 p, finrank_bot]; simp
  -- the words
  let l : ℕ := n * Fintype.card V
  have hl : (l : ℝ) = n * N := by push_cast [l]; rfl
  let sh : (Fin l → V) → ℕ := fun w => ∑ p, (n - typeCount w p)
  let r : ℝ := δ * n
  have hr : 0 < r := mul_pos hδ hn'
  have hpow : 0 < N ^ l := pow_pos hN l
  have h1 : ∀ i, ∑ w : Fin l → V, (finrank K (wordSol t (S i).Γ (k i) w) : ℝ) ≤ N ^ l * (finrank K (S i).E * (l + r ^ 2) / (2 * r) + μ i) := by
    intro i
    have hk' : (k i : ℝ) ≤ n * N := by rw [hNdef]; exact_mod_cast hk i
    have ha₀ : (0 : ℝ) ≤ k i / n := by positivity
    have ha₀m : (k i : ℝ) / n ≤ N := (div_le_iff₀ hn').mpr (by linarith)
    have h2 := sum_wordSol_bound (t := t) t.injective (G := (S i).Γ) (a₀ := k i / n) (σ := μ i / n) (r := r) hN ha₀ ha₀m
      (div_nonneg (hμ0 i) hn'.le) hr l (k i) (fun l' _ w k' _ => by
        rw [excess, le_div_iff₀ hn']
        have h3 := hL₀ i (valSpace t (S i).Γ k' w)
        calc _ = (n : ℝ) * ∑ p, (finrank K (valSpace t (S i).Γ k' w ⊓ (S i).Γ p : Submodule K (S i).E) : ℝ) -
              k i * finrank K (valSpace t (S i).Γ k' w) := by field_simp
          _ ≤ _ := h3)
    have h3 := boundFun_balanced (N := (finrank K (S i).E : ℝ)) (σ := μ i / n) (Nat.cast_nonneg _) hN ha₀ ha₀m hr (l := l) (k := k i)
      (by rw [hl]; field_simp)
    refine h2.trans (mul_le_mul_of_nonneg_left (h3.trans (le_of_eq ?_)) hpow.le)
    rw [hl]; field_simp
  -- the numbers of the types
  have h2 : ∑ w : Fin l → V, (sh w : ℝ) ≤ N ^ l * ((l + N * r ^ 2) / (2 * r)) := by
    have h3 := sum_typeCount (P := V) hN l
    have h4 : (l : ℝ) / (Fintype.card V : ℝ) = n := by rw [hl, ← hNdef]; field_simp
    rw [h4, ← hNdef] at h3
    have h5 : ∀ w : Fin l → V, (sh w : ℝ) ≤ (∑ p, ((typeCount w p : ℝ) - n) ^ 2 + N * r ^ 2) / (2 * r) := by
      intro w
      have h6 : ∀ p, ((n - typeCount w p : ℕ) : ℝ) ≤ (((typeCount w p : ℝ) - n) ^ 2 + r ^ 2) / (2 * r) := by
        intro p
        rw [le_div_iff₀ (by positivity)]
        rcases Nat.le_total n (typeCount w p) with h7 | h7
        · rw [Nat.sub_eq_zero_of_le h7, Nat.cast_zero, zero_mul]; positivity
        · rw [Nat.cast_sub h7]
          nlinarith [sq_nonneg ((n : ℝ) - typeCount w p - r)]
      push_cast [sh]
      refine (sum_le_sum fun p _ => h6 p).trans (le_of_eq ?_)
      rw [← sum_div, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
    refine (sum_le_sum fun w _ => h5 w).trans ?_
    rw [← sum_div, sum_add_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    push_cast
    rw [← hNdef]
    linarith
  -- the defects are not negative
  let Δ : ι → (Fin l → V) → ℝ := fun i w => finrank K (wordSol t (S i).Γ (k i) w) + sh w * finrank K (S i).E - μ i
  have hΔ : ∀ i w, 0 ≤ Δ i w := by
    intro i w
    have h3 : ∑ j, finrank K (L₀ i ⊓ (S i).Γ (w j) : Submodule K (S i).E) ≤ finrank K (wordSol t (S i).Γ (k i) w) + k i * finrank K (L₀ i) :=
      sum_finrank_le_momSol_bot (fun j : Fin l => t j) (fun j => (S i).Γ (w j)) (k i) (L₀ i)
    rw [sum_eq_sum_typeCount w fun p => finrank K (L₀ i ⊓ (S i).Γ p : Submodule K (S i).E)] at h3
    have h4 : n * ∑ p, finrank K (L₀ i ⊓ (S i).Γ p : Submodule K (S i).E) ≤
        ∑ p, typeCount w p * finrank K (L₀ i ⊓ (S i).Γ p : Submodule K (S i).E) + sh w * finrank K (S i).E := by
      rw [mul_sum, sum_mul, ← sum_add_distrib]
      refine sum_le_sum fun p _ => ?_
      have h5 : finrank K (L₀ i ⊓ (S i).Γ p : Submodule K (S i).E) ≤ finrank K (S i).E := Submodule.finrank_le _
      have h6 : n ≤ typeCount w p + (n - typeCount w p) := by omega
      calc _ ≤ (typeCount w p + (n - typeCount w p)) * finrank K (L₀ i ⊓ (S i).Γ p : Submodule K (S i).E) := Nat.mul_le_mul_right _ h6
        _ = typeCount w p * finrank K (L₀ i ⊓ (S i).Γ p : Submodule K (S i).E) +
            (n - typeCount w p) * finrank K (L₀ i ⊓ (S i).Γ p : Submodule K (S i).E) := Nat.add_mul _ _ _
        _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ h5) _
    have h5 : ((n * ∑ p, finrank K (L₀ i ⊓ (S i).Γ p : Submodule K (S i).E) : ℕ) : ℝ) ≤
        ((finrank K (wordSol t (S i).Γ (k i) w) + k i * finrank K (L₀ i) + sh w * finrank K (S i).E : ℕ) : ℝ) := by
      exact_mod_cast h4.trans (Nat.add_le_add_right h3 _)
    push_cast at h5
    change (0 : ℝ) ≤ finrank K (wordSol t (S i).Γ (k i) w) + sh w * finrank K (S i).E - μ i
    rw [hμ i]
    linarith
  -- one good word
  have h3 : ∑ w : Fin l → V, ∑ i, Δ i w ≤ ∑ _w : Fin l → V, ε * n := by
    rw [sum_comm, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    have h4 : ∀ i, ∑ w, Δ i w ≤ N ^ l * (finrank K (S i).E * (N / δ + (1 + N) * (δ * n) / 2)) := by
      intro i
      have h5 : ∑ w, Δ i w = ∑ w : Fin l → V, (finrank K (wordSol t (S i).Γ (k i) w) : ℝ) + (∑ w : Fin l → V, (sh w : ℝ)) * finrank K (S i).E -
          N ^ l * μ i := by
        change ∑ w : Fin l → V, ((finrank K (wordSol t (S i).Γ (k i) w) : ℝ) + sh w * finrank K (S i).E - μ i) = _
        rw [sum_sub_distrib, sum_add_distrib, ← sum_mul, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
        push_cast; rfl
      rw [h5]
      have h6 := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) (finrank K (S i).E))
      have h7 : N ^ l * (finrank K (S i).E * (l + r ^ 2) / (2 * r) + μ i) + N ^ l * ((l + N * r ^ 2) / (2 * r)) * finrank K (S i).E - N ^ l * μ i =
          N ^ l * (finrank K (S i).E * (N / δ + (1 + N) * (δ * n) / 2)) := by
        rw [hl]
        have : r = δ * n := rfl
        rw [this]; field_simp; ring
      linarith [h1 i]
    refine (sum_le_sum fun i _ => h4 i).trans ?_
    rw [← mul_sum, ← sum_mul, ← hC]
    push_cast
    rw [← hNdef]
    refine mul_le_mul_of_nonneg_left ?_ hpow.le
    have h5 : C * (N / δ) ≤ ε * n / 2 := by
      rw [div_le_iff₀ (by positivity)] at hn1
      rw [mul_div_assoc', div_le_div_iff₀ hδ two_pos]
      nlinarith
    have h6 : C * ((1 + N) * (δ * n) / 2) ≤ ε * n / 2 := by
      have h7 : δ * (C * (1 + N) + 1) = ε := by rw [hδdef]; field_simp
      have h8 : C * (1 + N) * δ ≤ ε := by nlinarith
      calc _ = C * (1 + N) * δ * n / 2 := by ring
        _ ≤ _ := by gcongr
    rw [mul_add]; linarith
  obtain ⟨w, -, hw⟩ := exists_le_of_sum_le (univ_nonempty (α := Fin l → V)) h3
  obtain ⟨x, hx, h4⟩ := exists_nodes_of_word (t := t) t.injective w n
  refine ⟨x, hx, fun i => ⟨L₀ i, ?_⟩⟩
  have h5 := h4 (S i).E (S i).Γ (k i)
  have h6 : Δ i w ≤ ε * n := (single_le_sum (fun i _ => hΔ i w) (mem_univ i)).trans hw
  have h7 : (finrank K (momSol x (fun v => (S i).Γ v.2) (fun _ => ⊥) (k i)) : ℝ) ≤ finrank K (wordSol t (S i).Γ (k i) w) + sh w * finrank K (S i).E := by
    exact_mod_cast h5
  have h8 : Δ i w = finrank K (wordSol t (S i).Γ (k i) w) + sh w * finrank K (S i).E - μ i := rfl
  rw [← hμ i]
  linarith

end Nodes

end OddCrossing
