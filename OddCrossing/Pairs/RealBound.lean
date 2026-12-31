import OddCrossing.Pairs.IntegerBound
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Topology.Algebra.Order.Floor

/-! From integers `r` to real numbers `r` in the main inequality for a matrix `J`. Every vertex in the second class is
replaced by many twins. -/

noncomputable section
open Finset Module Filter
open scoped Classical BigOperators Topology

namespace OddCrossing

variable {A B E : Type} {a : E → A} {b : E → B} {J : E → E → ZMod 2} {c : E → ZMod 2} {I : E → Prop}

/-- The number of pairs with a common endpoint in the second class for twins. -/
theorem headCard_twin [Fintype E] (l : ℕ) :
    headCard (fun f : E × Fin l => a f.1) (fun f => (b f.1, f.2)) (fun f => I f.1) = l * headCard a b I := by
  unfold headCard
  rw [← Nat.card_fin l, ← Nat.card_prod, Nat.card_fin]
  apply Nat.card_congr
  exact
    { toFun := fun x => (x.val.1.2, ⟨(x.val.1.1, x.val.2.1), x.property.1, (Prod.mk.inj x.property.2.1).1, x.property.2.2⟩)
      invFun := fun x => ⟨((x.2.val.1, x.1), (x.2.val.2, x.1)), x.2.property.1, Prod.ext x.2.property.2.1 rfl, x.2.property.2.2⟩
      left_inv := fun x => Subtype.ext (Prod.ext rfl (Prod.ext rfl (Prod.mk.inj x.property.2.1).2))
      right_inv := fun x => rfl }

variable [Fintype A] [Fintype B] [Fintype E]

/-- The main inequality for all real numbers `r` with `0 < r ≤ |B|` and for all possible factors. The edges at every head are divided into two sets, and
only the pairs of edges in the same set count. -/
theorem real_bound_split {γ : ℕ} (hinj : ∀ f g, a f = a g → b f = b g → f = g) (hJ : BipartiteCrossingMatrix γ a b J) (hI : HeadSplit b J c I)
    {r α β : ℝ} (hr : 0 < r) (hrB : r ≤ Fintype.card B) (hα : RankFactors α β) :
    2 * α * r * (Fintype.card E - r * Fintype.card A) - 4 * β * r * (Fintype.card B - (1 - γ / 2) * r) ≤
      2 * oddCard a b J + headCard a b I := by
  -- the inequality for `l` twins and the integer `⌊r * l⌋`
  have key : ∀ᶠ l : ℕ in atTop, 2 * α * (⌊r * l⌋₊ / l) * (Fintype.card E - (⌊r * l⌋₊ / l) * Fintype.card A) -
      4 * β * (⌊r * l⌋₊ / l) * (Fintype.card B - (1 - γ / 2) * (⌊r * l⌋₊ / l)) ≤ 2 * oddCard a b J + headCard a b I + headCard a b I * (1 / (l : ℝ)) := by
    obtain ⟨l₀, hl₀⟩ := exists_nat_gt (1 / r)
    filter_upwards [eventually_ge_atTop (max l₀ 1)] with l hl
    have hl1 : 1 ≤ l := (le_max_right _ _).trans hl
    have hl2 : (0 : ℝ) < l := by exact_mod_cast hl1
    have hl3 : 1 ≤ r * l := by
      have h1 : (l₀ : ℝ) ≤ l := by exact_mod_cast (le_max_left _ _).trans hl
      have h2 : 1 / r ≤ l := hl₀.le.trans h1
      rw [div_le_iff₀ hr] at h2; linarith
    have hl4 : ⌊r * l⌋₊ ≤ Fintype.card (B × Fin l) := by
      rw [Fintype.card_prod, Fintype.card_fin]
      refine Nat.floor_le_of_le ?_
      push_cast
      exact mul_le_mul_of_nonneg_right hrB hl2.le
    have h1 := integer_bound (twin_injective hinj l) (crossingMatrix_twin hinj hJ c I l) (hI.twin l) (r := ⌊r * l⌋₊) (Nat.le_floor (by exact_mod_cast hl3)) hl4 hα
    have h2 : (2 * oddCard (fun f : E × Fin l => a f.1) (fun f => (b f.1, f.2)) (twinJ b J c I l) : ℝ) ≤
        (l : ℝ) ^ 2 * (2 * oddCard a b J + headCard a b I) := by exact_mod_cast oddCard_twin_le (a := a) hI l
    rw [headCard_twin, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin] at h1
    push_cast at h1
    generalize (⌊r * l⌋₊ : ℝ) = ϱ at h1 ⊢
    have h3 : 2 * α * (ϱ / l) * (Fintype.card E - (ϱ / l) * Fintype.card A) - 4 * β * (ϱ / l) * (Fintype.card B - (1 - γ / 2) * (ϱ / l)) =
        (2 * α * ϱ * (Fintype.card E * l - ϱ * Fintype.card A) - 4 * β * ϱ * (Fintype.card B * l - (1 - γ / 2) * ϱ)) / l ^ 2 := by
      field_simp
    have h4 : (2 * oddCard a b J + headCard a b I + headCard a b I * (1 / (l : ℝ)) : ℝ) =
        ((l : ℝ) ^ 2 * (2 * oddCard a b J + headCard a b I) + l * headCard a b I) / l ^ 2 := by
      field_simp
    rw [h3, h4]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith
  have h1 : Tendsto (fun l : ℕ => (⌊r * l⌋₊ / l : ℝ)) atTop (𝓝 r) :=
    (tendsto_nat_floor_mul_div_atTop hr.le).comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun l : ℕ => 2 * α * (⌊r * l⌋₊ / l : ℝ) * (Fintype.card E - (⌊r * l⌋₊ / l) * Fintype.card A) -
      4 * β * (⌊r * l⌋₊ / l) * (Fintype.card B - (1 - γ / 2) * (⌊r * l⌋₊ / l))) atTop
      (𝓝 (2 * α * r * (Fintype.card E - r * Fintype.card A) - 4 * β * r * (Fintype.card B - (1 - γ / 2) * r))) :=
    ((h1.const_mul _).mul (tendsto_const_nhds.sub (h1.mul_const _))).sub ((h1.const_mul _).mul (tendsto_const_nhds.sub (h1.const_mul _)))
  have h3 : Tendsto (fun l : ℕ => (2 * oddCard a b J + headCard a b I + headCard a b I * (1 / (l : ℝ)) : ℝ)) atTop
      (𝓝 (2 * oddCard a b J + headCard a b I + headCard a b I * 0)) :=
    tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat.const_mul _)
  rw [mul_zero, add_zero] at h3
  exact le_of_tendsto_of_tendsto h2 h3 key

/-- The main inequality for all possible factors, without a division of the edges at the heads. -/
theorem real_bound_factors {γ : ℕ} (hinj : ∀ f g, a f = a g → b f = b g → f = g) (hJ : BipartiteCrossingMatrix γ a b J) {r α β : ℝ} (hr : 0 < r)
    (hrB : r ≤ Fintype.card B) (hα : RankFactors α β) :
    2 * α * r * (Fintype.card E - r * Fintype.card A) - 4 * β * r * (Fintype.card B - (1 - γ / 2) * r) ≤ 2 * oddCard a b J + adjCard a b := by
  rw [← headCard_true]
  exact real_bound_split hinj hJ (HeadSplit.trivial b J) hr hrB hα

/-- **The main inequality** for all real numbers `r` with `0 < r ≤ |B|` and all real numbers `t ≥ 1 / 2`. -/
theorem real_bound {γ : ℕ} (hinj : ∀ f g, a f = a g → b f = b g → f = g) (hJ : BipartiteCrossingMatrix γ a b J) {r t : ℝ} (hr : 0 < r)
    (hrB : r ≤ Fintype.card B) (ht : 1 / 2 ≤ t) :
    2 * (2 * t - 1) * r * (Fintype.card E - r * Fintype.card A) - 4 * t ^ 2 * r * (Fintype.card B - (1 - γ / 2) * r) ≤
      2 * oddCard a b J + adjCard a b :=
  real_bound_factors hinj hJ hr hrB (Or.inl ⟨t, ht, rfl, rfl⟩)

/-- The number of the edges is at most the product of the numbers of the vertices in the two classes. -/
theorem card_edges_le_mul (hinj : ∀ f g, a f = a g → b f = b g → f = g) : (Fintype.card E : ℝ) ≤ Fintype.card A * Fintype.card B := by
  have h1 : Function.Injective fun f => (a f, b f) := fun f g h => hinj f g (Prod.mk.inj h).1 (Prod.mk.inj h).2
  have h2 := Fintype.card_le_of_injective _ h1
  rw [Fintype.card_prod] at h2
  exact_mod_cast h2

/-- The inequality without the term with `r` in the last factor. For a genus `γ ≤ 2` it is true for all real numbers `r > 0`. -/
theorem real_bound_weak {γ : ℕ} (hγ : γ ≤ 2) (hinj : ∀ f g, a f = a g → b f = b g → f = g) (hJ : BipartiteCrossingMatrix γ a b J)
    {r t : ℝ} (hr : 0 < r) (ht : 1 / 2 ≤ t) :
    2 * (2 * t - 1) * r * (Fintype.card E - r * Fintype.card A) - 4 * t ^ 2 * r * Fintype.card B ≤ 2 * oddCard a b J + adjCard a b := by
  have hA : (0 : ℝ) ≤ Fintype.card A := Nat.cast_nonneg _
  rcases le_or_gt r (Fintype.card B) with hrB | hrB
  · have h1 := real_bound hinj hJ hr hrB ht
    have h2 : 0 ≤ 4 * t ^ 2 * r * r := by positivity
    have h3 : (0 : ℝ) ≤ 1 - γ / 2 := by
      have h4 : (γ : ℝ) ≤ 2 := by exact_mod_cast hγ
      linarith
    have h4 := mul_nonneg h2 h3
    linarith
  · have h1 := card_edges_le_mul hinj
    have h3 : (Fintype.card E : ℝ) - r * Fintype.card A ≤ 0 := by
      have h4 := mul_le_mul_of_nonneg_left hrB.le hA
      linarith
    have h4 : 2 * (2 * t - 1) * r * (Fintype.card E - r * Fintype.card A) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) hr.le) h3
    have h5 : 0 ≤ 4 * t ^ 2 * r * Fintype.card B := by positivity
    have h6 : (0 : ℝ) ≤ 2 * oddCard a b J + adjCard a b := by positivity
    linarith

end OddCrossing
