import OddCrossing.Pairs.RealBound
import OddCrossing.Drawing.Matrix

/-! Random partitions of the vertices of a graph. The vertices of a given set `U` always belong to the first class, and
every other vertex belongs to it with probability `1 / 2`. -/

set_option linter.unusedSectionVars false

noncomputable section
open Finset Module OAI OAI.Paper170 OAI.Paper170Geometry
open scoped Classical BigOperators

namespace OddCrossing

theorem sum_sub {ι : Type} [Fintype ι] (p : ι → Prop) (F : ι → ℝ) :
    ∑ x : {x // p x}, F x.val = ∑ x, if p x then F x else 0 := by
  rw [← sum_filter]
  exact (sum_subtype (univ.filter p) (by simp) F).symm

section Mean

variable {V : Type} [Fintype V]

/-- The probability that `y` belongs to the first class. -/
def pr (U : Finset V) (y : V) : ℝ := if y ∈ U then 1 else 1 / 2

omit [Fintype V] in
theorem pr_nonneg (U : Finset V) (y : V) : 0 ≤ pr U y := by unfold pr; split_ifs <;> norm_num

omit [Fintype V] in
theorem pr_le_one (U : Finset V) (y : V) : pr U y ≤ 1 := by unfold pr; split_ifs <;> norm_num

/-- The mean of a function of the first class. -/
def mean (U : Finset V) (φ : Finset V → ℝ) : ℝ := ∑ T : Finset V, wt (1 / 2) (1 / 2) T * φ (T ∪ U)

theorem mean_mono (U : Finset V) {φ ψ : Finset V → ℝ} (h : ∀ S, φ S ≤ ψ S) : mean U φ ≤ mean U ψ :=
  sum_le_sum fun T _ => mul_le_mul_of_nonneg_left (h _) (wt_nonneg (by norm_num) (by norm_num) T)

theorem mean_congr (U : Finset V) {φ ψ : Finset V → ℝ} (h : ∀ S, φ S = ψ S) : mean U φ = mean U ψ := by
  rw [funext h]

theorem mean_add (U : Finset V) (φ ψ : Finset V → ℝ) : mean U (fun S => φ S + ψ S) = mean U φ + mean U ψ := by
  unfold mean; rw [← sum_add_distrib]; exact sum_congr rfl fun T _ => by ring

theorem mean_mul (U : Finset V) (c : ℝ) (φ : Finset V → ℝ) : mean U (fun S => c * φ S) = c * mean U φ := by
  unfold mean; rw [mul_sum]; exact sum_congr rfl fun T _ => by ring

theorem mean_const (U : Finset V) (c : ℝ) : mean U (fun _ => c) = c := by
  unfold mean; rw [← sum_mul, sum_wt_one (by norm_num), one_mul]

theorem mean_sum {ι : Type} (s : Finset ι) (U : Finset V) (φ : ι → Finset V → ℝ) :
    mean U (fun S => ∑ i ∈ s, φ i S) = ∑ i ∈ s, mean U (φ i) := by
  unfold mean; rw [sum_comm]; exact sum_congr rfl fun T _ => by rw [mul_sum]

/-- The probability that `P` is contained in the first class and `Q` in the second one. -/
theorem mean_event (U P Q : Finset V) (hPQ : Disjoint P Q) :
    mean U (fun S => if P ⊆ S ∧ Disjoint Q S then 1 else 0) =
      if Disjoint Q U then (∏ y ∈ P, pr U y) * (1 / 2) ^ #Q else 0 := by
  unfold mean
  split_ifs with hQ
  · have h1 : ∀ T : Finset V, wt (1 / 2) (1 / 2) T * (if P ⊆ T ∪ U ∧ Disjoint Q (T ∪ U) then (1 : ℝ) else 0) =
        if P \ U ⊆ T ∧ Disjoint Q T then wt (1 / 2) (1 / 2) T else 0 := by
      intro T
      have h2 : (P ⊆ T ∪ U ∧ Disjoint Q (T ∪ U)) ↔ (P \ U ⊆ T ∧ Disjoint Q T) := by
        have h3 : P ⊆ T ∪ U ↔ P \ U ⊆ T := by
          simp only [subset_iff, mem_union, mem_sdiff]
          exact forall_congr' fun y => by tauto
        rw [disjoint_union_right, h3]
        exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hQ⟩⟩
      simp only [h2, mul_ite, mul_one, mul_zero]
    rw [sum_congr rfl fun T _ => h1 T, sum_wt (by norm_num) _ _ (disjoint_of_subset_left sdiff_subset hPQ)]
    congr 1
    unfold pr
    rw [prod_ite, prod_const_one, one_mul, prod_const]
    congr 2
    ext y; simp
  · apply sum_eq_zero; intro T _
    have h1 : ¬(P ⊆ T ∪ U ∧ Disjoint Q (T ∪ U)) := fun h => hQ (disjoint_union_right.mp h.2).2
    simp only [h1, ite_false, mul_zero]

/-- One vertex in each class. -/
theorem mean_one (U : Finset V) {x y : V} (h : x ≠ y) :
    mean U (fun S => if x ∈ S ∧ y ∉ S then 1 else 0) = if y ∉ U then pr U x / 2 else 0 := by
  have h1 := mean_event U {x} {y} (by simpa using h)
  simpa [div_eq_mul_inv] using h1

/-- Two vertices in the first class and one vertex in the second class. -/
theorem mean_two (U : Finset V) {x x' y : V} (h : x ≠ x') (h1 : x ≠ y) (h2 : x' ≠ y) :
    mean U (fun S => if (x ∈ S ∧ y ∉ S) ∧ (x' ∈ S ∧ y ∉ S) then 1 else 0) =
      if y ∉ U then pr U x * pr U x' / 2 else 0 := by
  have h3 := mean_event U {x, x'} {y} (by simp [h1.symm, h2.symm])
  rw [prod_pair h] at h3
  simp only [insert_subset_iff, singleton_subset_iff, disjoint_singleton_left, card_singleton, pow_one] at h3
  have h4 : ∀ S : Finset V, ((x ∈ S ∧ y ∉ S) ∧ (x' ∈ S ∧ y ∉ S)) = ((x ∈ S ∧ x' ∈ S) ∧ y ∉ S) := by
    intro S; apply propext; tauto
  simp only [h4, h3]
  split_ifs <;> ring

/-- Two vertices in each class. -/
theorem mean_four (U : Finset V) {x x' y y' : V} (h1 : x ≠ x') (h2 : y ≠ y') (h3 : x ≠ y) (h4 : x ≠ y') (h5 : x' ≠ y)
    (h6 : x' ≠ y') :
    mean U (fun S => if (x ∈ S ∧ y ∉ S) ∧ (x' ∈ S ∧ y' ∉ S) then 1 else 0) =
      if y ∉ U ∧ y' ∉ U then pr U x * pr U x' / 4 else 0 := by
  have h7 := mean_event U {x, x'} {y, y'} (by
    rw [disjoint_left]; intro a ha hb
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with hb | hb
    · exact h3 hb
    · exact h4 hb
    · exact h5 hb
    · exact h6 hb)
  rw [prod_pair h1, card_pair h2] at h7
  simp only [insert_subset_iff, singleton_subset_iff, disjoint_insert_left, disjoint_singleton_left] at h7
  have h8 : ∀ S : Finset V, ((x ∈ S ∧ y ∉ S) ∧ (x' ∈ S ∧ y' ∉ S)) = ((x ∈ S ∧ x' ∈ S) ∧ y ∉ S ∧ y' ∉ S) := by
    intro S; apply propext; tauto
  simp only [h8, h7]
  split_ifs <;> ring

theorem mean_card (U : Finset V) : mean U (fun S => (#S : ℝ)) = (Fintype.card V + #U) / 2 := by
  have h1 : ∀ S : Finset V, (#S : ℝ) = ∑ x : V, if x ∈ S then 1 else 0 := by intro S; simp
  rw [mean_congr U h1, mean_sum]
  have h2 : ∀ x : V, mean U (fun S => if x ∈ S then (1 : ℝ) else 0) = pr U x := by
    intro x
    have h3 := mean_event U {x} ∅ (disjoint_empty_right _)
    simpa using h3
  rw [sum_congr rfl fun x _ => h2 x]
  unfold pr
  have h3 : ∀ x : V, (if x ∈ U then (1 : ℝ) else 1 / 2) = 1 / 2 + if x ∈ U then 1 / 2 else 0 := by
    intro x; split_ifs <;> norm_num
  rw [sum_congr rfl fun x _ => h3 x, sum_add_distrib, sum_const, card_univ, sum_ite_mem, univ_inter, sum_const]
  simp only [nsmul_eq_mul]
  ring

end Mean

section Cut

variable {V E : Type} [Fintype V] [Fintype E] {G : Graph V E}

/-- The edge of `f` is directed from the first class `S` to the second class. -/
def Out (G : Graph V E) (S : Finset V) (f : E × Bool) : Prop := dA G f ∈ S ∧ dB G f ∉ S

def outA (S : Finset V) (f : {f // Out G S f}) : {v // v ∈ S} := ⟨dA G f.val, f.property.1⟩

def outB (S : Finset V) (f : {f // Out G S f}) : {v // v ∉ S} := ⟨dB G f.val, f.property.2⟩

omit [Fintype V] [Fintype E] in
theorem out_ends (S : Finset V) : Ends G Subtype.val Subtype.val (fun f : {f // Out G S f} => f.val.1) (outA S) (outB S) := by
  rintro ⟨⟨e, s⟩, h⟩
  cases s
  · right; simp [outA, outB, dA, dB]
  · left; simp [outA, outB, dA, dB]

omit [Fintype V] [Fintype E] in
theorem out_edge_injective (S : Finset V) : Function.Injective fun f : {f // Out G S f} => f.val.1 := by
  rintro ⟨⟨e, s⟩, h⟩ ⟨⟨e', s'⟩, h'⟩ h1
  obtain rfl : e = e' := h1
  cases s <;> cases s'
  · rfl
  · simp only [Out, dA, dB, ite_true, Bool.false_eq_true, ite_false] at h h'; exact absurd h.1 h'.2
  · simp only [Out, dA, dB, ite_true, Bool.false_eq_true, ite_false] at h h'; exact absurd h'.1 h.2
  · rfl

omit [Fintype V] [Fintype E] in
theorem out_independent (S : Finset V) (f g : {f // Out G S f}) :
    Independent G f.val.1 g.val.1 ↔ outA S f ≠ outA S g ∧ outB S f ≠ outB S g :=
  (out_ends S).independent Subtype.val_injective Subtype.val_injective (fun i j h => j.property (h ▸ i.property)) f g

/-- The edge `e` is not inside `U`. -/
def Outer (G : Graph V E) (U : Finset V) (e : E) : Prop := ¬(G.src e ∈ U ∧ G.dst e ∈ U)

/-- The number of the edges that are not inside `U`. -/
def outerCard (G : Graph V E) (U : Finset V) : ℕ := #{e | Outer G U e}

/-- The number of ordered pairs of independent edges with entry one that are not inside `U`. -/
def outerOdd (G : Graph V E) (J : E → E → ZMod 2) (U : Finset V) : ℕ :=
  #{ef : E × E | (Independent G ef.1 ef.2 ∧ J ef.1 ef.2 = 1) ∧ Outer G U ef.1 ∧ Outer G U ef.2}

/-- The error term. -/
def adjSum (G : Graph V E) (U : Finset V) : ℝ :=
  ∑ f, ∑ g, if (dA G f ≠ dA G g ∧ dB G f = dB G g) ∧ dB G f ∉ U then pr U (dA G f) * pr U (dA G g) / 2 else 0

omit [Fintype V] [Fintype E] in
theorem sum_bool_outer (U : Finset V) (e : E) :
    (∑ s : Bool, if dB G (e, s) ∉ U then pr U (dA G (e, s)) else 0) = if Outer G U e then 1 else 0 := by
  unfold Outer pr
  simp only [Fintype.sum_bool, dA, dB, ite_true, Bool.false_eq_true, ite_false]
  by_cases h1 : G.src e ∈ U <;> by_cases h2 : G.dst e ∈ U <;> simp [h1, h2]
  norm_num

theorem mean_edges (U : Finset V) :
    mean U (fun S => ∑ f : E × Bool, if Out G S f then (1 : ℝ) else 0) = outerCard G U / 2 := by
  rw [mean_sum]
  have h1 : ∀ f : E × Bool, mean U (fun S => if Out G S f then (1 : ℝ) else 0) =
      (if dB G f ∉ U then pr U (dA G f) else 0) / 2 := by
    intro f
    rw [mean_congr U fun S => show (if Out G S f then (1 : ℝ) else 0) = if dA G f ∈ S ∧ dB G f ∉ S then 1 else 0 by
      unfold Out; congr, mean_one U (dA_ne_dB f)]
    split_ifs <;> simp
  rw [sum_congr rfl fun f _ => h1 f, ← Finset.sum_div, Fintype.sum_prod_type, sum_congr rfl fun e _ => sum_bool_outer U e]
  unfold outerCard
  rw [card_filter]; push_cast; rfl

theorem mean_odd {J : E → E → ZMod 2} (U : Finset V) :
    mean U (fun S => ∑ f : E × Bool, ∑ g : E × Bool, if (Out G S f ∧ Out G S g) ∧ Independent G f.1 g.1 ∧
      J f.1 g.1 = 1 then (1 : ℝ) else 0) = outerOdd G J U / 4 := by
  rw [mean_sum]
  simp only [mean_sum]
  have h1 : ∀ f g : E × Bool, mean U (fun S => if (Out G S f ∧ Out G S g) ∧ Independent G f.1 g.1 ∧
      J f.1 g.1 = 1 then (1 : ℝ) else 0) =
      (if Independent G f.1 g.1 ∧ J f.1 g.1 = 1 then 1 / 4 else 0) *
        ((if dB G f ∉ U then pr U (dA G f) else 0) * if dB G g ∉ U then pr U (dA G g) else 0) := by
    intro f g
    by_cases hi : Independent G f.1 g.1 ∧ J f.1 g.1 = 1
    · simp only [hi, and_true, ite_true]
      obtain ⟨c1, c2, c3, c4⟩ := hi.1
      have h2 : dA G f ≠ dA G g ∧ dB G f ≠ dB G g ∧ dA G f ≠ dB G g ∧ dA G g ≠ dB G f := by
        obtain ⟨e, s⟩ := f
        obtain ⟨e', s'⟩ := g
        cases s <;> cases s' <;> simp only [dA, dB, ite_true, Bool.false_eq_true, ite_false] <;>
          simp only [] at c1 c2 c3 c4 <;> simp [c1, c2, c3, c4, c1.symm, c2.symm, c3.symm, c4.symm]
      rw [mean_congr U fun S => show (if Out G S f ∧ Out G S g then (1 : ℝ) else 0) =
        if (dA G f ∈ S ∧ dB G f ∉ S) ∧ (dA G g ∈ S ∧ dB G g ∉ S) then 1 else 0 by unfold Out; congr,
        mean_four U h2.1 h2.2.1 (dA_ne_dB f) h2.2.2.1 h2.2.2.2 (dA_ne_dB g)]
      by_cases e1 : dB G f ∈ U <;> by_cases e2 : dB G g ∈ U <;> simp [e1, e2]
      ring
    · simp only [hi, and_false, ite_false, zero_mul]
      exact mean_const U 0
  simp only [h1]
  rw [Fintype.sum_prod_type]
  have h3 : ∀ e : E, (∑ s : Bool, ∑ g : E × Bool, (if Independent G e g.1 ∧ J e g.1 = 1 then (1 : ℝ) / 4 else 0) *
      ((if dB G (e, s) ∉ U then pr U (dA G (e, s)) else 0) * if dB G g ∉ U then pr U (dA G g) else 0)) =
      ∑ e' : E, (if Independent G e e' ∧ J e e' = 1 then (1 : ℝ) / 4 else 0) *
        ((if Outer G U e then 1 else 0) * if Outer G U e' then 1 else 0) := by
    intro e
    rw [← sum_bool_outer U e]
    simp only [Fintype.sum_prod_type]
    rw [sum_comm]
    apply sum_congr rfl; intro e' _
    rw [← sum_bool_outer U e', sum_mul, mul_sum]
    apply sum_congr rfl; intro s _
    rw [mul_sum, mul_sum]
  simp only [h3]
  unfold outerOdd
  rw [card_filter, Fintype.sum_prod_type]
  push_cast
  rw [Finset.sum_div]
  apply sum_congr rfl; intro e _
  rw [Finset.sum_div]
  apply sum_congr rfl; intro e' _
  by_cases c1 : Independent G e e' ∧ J e e' = 1 <;> by_cases c2 : Outer G U e <;>
    by_cases c3 : Outer G U e' <;> simp [c1, c2, c3]

theorem mean_adj (U : Finset V) :
    mean U (fun S => ∑ f : E × Bool, ∑ g : E × Bool, if (Out G S f ∧ Out G S g) ∧ dA G f ≠ dA G g ∧
      dB G f = dB G g then (1 : ℝ) else 0) = adjSum G U := by
  rw [mean_sum]
  simp only [mean_sum]
  unfold adjSum
  apply sum_congr rfl; intro f _
  apply sum_congr rfl; intro g _
  by_cases h : dA G f ≠ dA G g ∧ dB G f = dB G g
  · have h1 := mean_two U h.1 (h.2 ▸ dA_ne_dB f) (dA_ne_dB g)
    rw [mean_congr U fun S => show (if (Out G S f ∧ Out G S g) ∧ dA G f ≠ dA G g ∧ dB G f = dB G g then (1 : ℝ) else 0) =
      if (dA G f ∈ S ∧ dB G g ∉ S) ∧ (dA G g ∈ S ∧ dB G g ∉ S) then 1 else 0 by
        unfold Out; rw [h.2]; simp only [h.1, ne_eq, not_false_iff, and_self, and_true], h1]
    simp only [h.1, h.2, ne_eq, not_false_iff, and_self, true_and]
  · simp only [h, and_false, false_and, ite_false]
    exact mean_const U 0

/-- The number of the edges between the two classes. -/
theorem card_out (S : Finset V) : (Fintype.card {f // Out G S f} : ℝ) = ∑ f : E × Bool, if Out G S f then (1 : ℝ) else 0 := by
  rw [Fintype.card_subtype, card_filter]; push_cast; rfl

/-- The number of the vertices in the second class. -/
theorem card_second (S : Finset V) : (Fintype.card {v // v ∉ S} : ℝ) = Fintype.card V - #S := by
  rw [card_notMem, card_compl, Nat.cast_sub (card_le_univ S)]

/-- The number of the odd pairs between the two classes. -/
theorem oddCard_out {J : E → E → ZMod 2} (S : Finset V) :
    (oddCard (outA (G := G) S) (outB (G := G) S) (fun f g => J f.val.1 g.val.1) : ℝ) =
    ∑ f : E × Bool, ∑ g : E × Bool, if (Out G S f ∧ Out G S g) ∧ Independent G f.1 g.1 ∧
      J f.1 g.1 = 1 then (1 : ℝ) else 0 := by
  unfold oddCard
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, Fintype.sum_prod_type]
  push_cast
  have h2 : ∀ f : {f // Out G S f}, (∑ g : {f // Out G S f}, if outA S f ≠ outA S g ∧ outB S f ≠ outB S g ∧
      J f.val.1 g.val.1 = 1 then (1 : ℝ) else 0) =
      ∑ g : E × Bool, if Out G S g then (if Independent G f.val.1 g.1 ∧ J f.val.1 g.1 = 1 then 1 else 0) else 0 := by
    intro f
    rw [← sum_sub]
    apply sum_congr rfl; intro g _
    have h3 := out_independent S f g
    by_cases c1 : outA S f ≠ outA S g <;> by_cases c2 : outB S f ≠ outB S g <;> simp [h3, c1, c2]
  rw [sum_congr rfl fun f _ => h2 f, sum_sub (Out G S) (fun f => ∑ g : E × Bool, if Out G S g then
    (if Independent G f.1 g.1 ∧ J f.1 g.1 = 1 then 1 else 0) else 0)]
  apply sum_congr rfl; intro f _
  by_cases c1 : Out G S f <;> simp [c1, ite_and]

/-- The number of the pairs with a common endpoint in the second class. -/
theorem adjCard_out (S : Finset V) : (adjCard (outA (G := G) S) (outB (G := G) S) : ℝ) =
    ∑ f : E × Bool, ∑ g : E × Bool, if (Out G S f ∧ Out G S g) ∧ dA G f ≠ dA G g ∧ dB G f = dB G g then (1 : ℝ) else 0 := by
  unfold adjCard
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, Fintype.sum_prod_type]
  push_cast
  have h2 : ∀ f : {f // Out G S f}, (∑ g : {f // Out G S f}, if outA S f ≠ outA S g ∧ outB S f = outB S g
      then (1 : ℝ) else 0) =
      ∑ g : E × Bool, if Out G S g then (if dA G f.val ≠ dA G g ∧ dB G f.val = dB G g then 1 else 0) else 0 := by
    intro f
    rw [← sum_sub]
    apply sum_congr rfl; intro g _
    simp only [outA, outB, ne_eq, Subtype.mk.injEq]
  rw [sum_congr rfl fun f _ => h2 f, sum_sub (Out G S) (fun f => ∑ g : E × Bool, if Out G S g then
    (if dA G f ≠ dA G g ∧ dB G f = dB G g then 1 else 0) else 0)]
  apply sum_congr rfl; intro f _
  by_cases c1 : Out G S f <;> simp [c1, ite_and]

/-- The inequality for a random partition of the vertices, where the vertices in `U` always belong to the first class. -/
theorem partition_bound {γ : ℕ} (hγ : γ ≤ 2) {J : E → E → ZMod 2} (hJ : IsCrossingMatrix G γ J) (U : Finset V) {r t : ℝ} (hr : 0 < r) (ht : 1 / 2 ≤ t) :
    (2 * t - 1) * r * (outerCard G U - r * (Fintype.card V + #U)) - 2 * t ^ 2 * r * (Fintype.card V - #U) ≤
      (outerOdd G J U : ℝ) / 2 + adjSum G U := by
  -- the inequality for one partition
  have key : ∀ S : Finset V, 2 * (2 * t - 1) * r * (∑ f : E × Bool, if Out G S f then (1 : ℝ) else 0) +
      (-(2 * (2 * t - 1) * r * r) + 4 * t ^ 2 * r) * #S + -(4 * t ^ 2 * r * Fintype.card V) ≤
      2 * (∑ f : E × Bool, ∑ g : E × Bool, if (Out G S f ∧ Out G S g) ∧ Independent G f.1 g.1 ∧
        J f.1 g.1 = 1 then (1 : ℝ) else 0) +
      ∑ f : E × Bool, ∑ g : E × Bool, if (Out G S f ∧ Out G S g) ∧ dA G f ≠ dA G g ∧ dB G f = dB G g then (1 : ℝ) else 0 := by
    intro S
    have h1 := real_bound_weak hγ (a := outA (G := G) S) (b := outB (G := G) S)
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

/-- The sharper inequality for a random partition of all vertices. -/
theorem partition_bound_parameter {γ : ℕ} {J : E → E → ZMod 2} (hJ : IsCrossingMatrix G γ J) {s : ℝ} (hs : 1 ≤ s) (hsn : 2 * s + 1 ≤ Fintype.card V) :
    (2 * s - 1) * s * (outerCard G ∅ - s * Fintype.card V) - 2 * s ^ 3 * (Fintype.card V - (2 - γ) * s) ≤
      (outerOdd G J ∅ : ℝ) / 2 + adjSum G ∅ := by
  -- the inequality for one partition
  have key : ∀ S : Finset V, 2 * (2 * s - 1) * s * (∑ f : E × Bool, if Out G S f then (1 : ℝ) else 0) +
      (-(2 * (2 * s - 1) * s * s) + 4 * s ^ 2 * s) * #S + -(4 * s ^ 2 * s * (Fintype.card V - (1 - γ / 2) * s)) ≤
      2 * (∑ f : E × Bool, ∑ g : E × Bool, if (Out G S f ∧ Out G S g) ∧ Independent G f.1 g.1 ∧
        J f.1 g.1 = 1 then (1 : ℝ) else 0) +
      ∑ f : E × Bool, ∑ g : E × Bool, if (Out G S f ∧ Out G S g) ∧ dA G f ≠ dA G g ∧ dB G f = dB G g then (1 : ℝ) else 0 := by
    intro S
    have hinj : ∀ f g : {f // Out G S f}, outA S f = outA S g → outB S f = outB S g → f = g :=
      fun f g h1 h2 => Subtype.ext (double_injective f.val g.val (congrArg Subtype.val h1) (congrArg Subtype.val h2))
    rcases le_or_gt s (Fintype.card {v // v ∉ S}) with hsB | hsB
    · have h1 := real_bound (a := outA (G := G) S) (b := outB (G := G) S)
        (J := fun f g => J f.val.1 g.val.1) (r := s) (t := s) hinj
        (crossingMatrix_of_ends (out_ends S) Subtype.val_injective Subtype.val_injective
          (fun i j h' => j.property (h' ▸ i.property)) (out_edge_injective S) hJ) (by linarith) hsB (by linarith)
      rw [card_out, card_second, oddCard_out, adjCard_out, card_mem] at h1
      linarith
    · -- the second class is small, and the left-hand side is not positive
      have h1 := card_edges_le_mul hinj
      have h2 : (0 : ℝ) ≤ 2 * oddCard (outA (G := G) S) (outB (G := G) S) (fun f g => J f.val.1 g.val.1) +
        adjCard (outA (G := G) S) (outB (G := G) S) := by positivity
      rw [oddCard_out, adjCard_out] at h2
      refine le_trans ?_ h2
      rw [card_out, card_mem] at h1
      rw [card_second] at h1 hsB
      generalize (∑ f : E × Bool, if Out G S f then (1 : ℝ) else 0) = e' at h1 ⊢
      generalize (#S : ℝ) = m at h1 hsB ⊢
      generalize (Fintype.card V : ℝ) = n at h1 hsB hsn ⊢
      have h3 : 0 ≤ (2 * s - 1) * s := by nlinarith
      have h4 : (2 * s - 1) * s * e' ≤ (2 * s - 1) * s * (m * (n - m)) := mul_le_mul_of_nonneg_left h1 h3
      have h5 : 0 ≤ (2 * s - 1) * m - 2 * s ^ 2 := by nlinarith
      have h6 : 0 ≤ s * ((s - (n - m)) * ((2 * s - 1) * m - 2 * s ^ 2)) := by
        have : 0 ≤ s - (n - m) := by linarith
        positivity
      have h7 : 0 ≤ (γ : ℝ) * s ^ 4 := by positivity
      have h8 : 2 * (2 * s - 1) * s * e' + (-(2 * (2 * s - 1) * s * s) + 4 * s ^ 2 * s) * m + -(4 * s ^ 2 * s * (n - s)) ≤ 0 := by nlinarith
      linarith
  have h1 := mean_mono ∅ key
  simp only [mean_add, mean_mul, mean_const] at h1
  rw [mean_edges, mean_odd, mean_adj, mean_card, card_empty] at h1
  push_cast at h1
  linarith

end Cut

end OddCrossing
