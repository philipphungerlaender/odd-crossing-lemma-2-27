import OddCrossing.Tournament.Semistable

/-! **The theorem on tournaments for the subspaces of `C ⊕ A / C`.** A linear map to the dual space, which contains the interpolation weights of the
points, reduces it to the dual form. -/

noncomputable section
open Finset Module
open scoped Classical BigOperators

namespace OddCrossing

/-- **The subspaces of a tournament are semistable up to a small error.** -/
theorem exists_semistable_points {K V : Type} [Field K] [Infinite K] [CharP K 2] [Fintype V] {T : V → V → Prop} (hT : IsTournament T) {b : ℕ}
    (hb : 1 ≤ b) (hbV : b < Fintype.card V) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → ∃ x : V × Fin n → K, Function.Injective x ∧
      ∀ F : Submodule K (polynomialVectors x (n * b) × ((V × Fin n → K) ⧸ polynomialVectors x (n * b))),
        ∑ q, ((finrank K ↥(F ⊓ rowSpace (polynomialVectors x (n * b)) {p | p ≠ q ∧ T p q}) : ℝ) +
          finrank K ↥(F ⊓ rowSpace (polynomialVectors x (n * b)) {p | p = q ∨ T p q})) ≤ 2 * b * finrank K F + ε * n := by
  let L : V → V → Prop := fun q p => T p q
  have hL : IsTournament L := fun p q hpq => hT q p hpq.symm
  obtain ⟨b', hb'⟩ : ∃ b', b' = Fintype.card V - b := ⟨_, rfl⟩
  have hV : Fintype.card V = b' + b := by omega
  obtain ⟨n₀, hn₀⟩ := exists_dual_points (K := K) CharTwo.two_eq_zero hV (by omega) hb hL hε
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨y, hy, hS⟩ := hn₀ n hn
  obtain ⟨l, hl0, hl⟩ := exists_weights hy
  let x : V × Fin n → K := fun j => y (j.2, j.1)
  refine ⟨x, fun i j h => ?_, ?_⟩
  · have h1 := Prod.mk.inj (hy h)
    exact Prod.ext h1.2 h1.1
  obtain ⟨C, hC⟩ : ∃ C, C = polynomialVectors x (n * b) := ⟨_, rfl⟩
  rw [← hC]
  intro F
  -- the moments with the weights
  let M : (V × Fin n → K) →ₗ[K] (Fin (n * b') → K) := LinearMap.pi fun d => ∑ i : Fin n × V, (y i ^ (d : ℕ) * l i) • LinearMap.proj (i.2, i.1)
  have hMa : ∀ a d, M a d = ∑ i : Fin n × V, y i ^ (d : ℕ) * l i * a (i.2, i.1) := fun a d => by
    rw [LinearMap.pi_apply, LinearMap.sum_apply]; rfl
  have hM : C ≤ LinearMap.ker M := by
    rw [hC]
    rintro _ ⟨p, hp, rfl⟩
    refine LinearMap.mem_ker.mpr (funext fun d => ?_)
    rw [hMa]
    have h1 : ∀ i : Fin n × V, y i ^ (d : ℕ) * l i * (LinearMap.pi fun j => Polynomial.leval (x j)) p (i.2, i.1) =
        ∑ k ∈ range (n * b), p.coeff k * (l i * y i ^ ((d : ℕ) + k)) := by
      intro i
      have h2 : (LinearMap.pi fun j => Polynomial.leval (x j)) p (i.2, i.1) = p.eval (y i) := rfl
      rw [h2, Polynomial.eval_eq_sum_range' (n := n * b), mul_sum]
      · exact sum_congr rfl fun k _ => by rw [pow_add]; ring
      · rcases eq_or_ne p 0 with h3 | h3
        · rw [h3, Polynomial.natDegree_zero]
          have hd : 0 < n * b' := lt_of_le_of_lt (Nat.zero_le _) d.isLt
          exact Nat.mul_pos (Nat.pos_of_ne_zero fun h4 => by rw [h4, Nat.zero_mul] at hd; exact lt_irrefl 0 hd) hb
        · exact (Polynomial.natDegree_lt_iff_degree_lt h3).mpr (Polynomial.mem_degreeLT.mp hp)
    rw [sum_congr rfl fun i _ => h1 i, sum_comm]
    refine sum_eq_zero fun k hk => ?_
    rw [← mul_sum, hl _ (by
      rw [Fintype.card_prod, Fintype.card_fin, hV, Nat.mul_add]
      have := d.isLt; have := mem_range.mp hk; omega), mul_zero]
  -- the map to the dual space
  let Φ : (C × ((V × Fin n → K) ⧸ C)) →ₗ[K] (Fin (n * b') ⊕ (Fin n × V) → K) :=
    LinearMap.pi (Sum.elim (fun d => -((LinearMap.proj d).comp ((C.liftQ M hM).comp (LinearMap.snd K C ((V × Fin n → K) ⧸ C)))))
      fun i => l i • (LinearMap.proj (R := K) (φ := fun _ : V × Fin n => K) (i.2, i.1)).comp (C.subtype.comp (LinearMap.fst K C ((V × Fin n → K) ⧸ C))))
  have hΦl : ∀ (c : C) (a : V × Fin n → K) (d : Fin (n * b')), Φ (c, C.mkQ a) (Sum.inl d) = -M a d := fun _ _ _ => rfl
  have hΦr : ∀ (z : C × ((V × Fin n → K) ⧸ C)) (i : Fin n × V), Φ z (Sum.inr i) = l i * z.1.val (i.2, i.1) := fun _ _ => rfl
  have hW : F.map Φ ≤ codeDual y (n * b') := by
    rintro _ ⟨z, -, rfl⟩
    refine mem_codeDual.mpr fun d => ?_
    have h1 := congrFun (LinearMap.mem_ker.mp (hM z.1.property)) d
    rw [hMa] at h1
    refine Eq.trans (sum_congr rfl fun i _ => ?_) h1
    rw [hΦr, mul_assoc]
  -- the subspaces for the rows
  have hrow : ∀ (S : Set V) (p : V × Bool), (∀ v, twinArc L p v ↔ v ∈ S) →
      (finrank K ↥(F ⊓ rowSpace C S) : ℝ) ≤ finrank K (F.map Φ ⊓ LinearMap.ker (localMap y (n * b') (fun p (s : Fin n × V) => twinArc L p s.2) p) :
        Submodule K (Fin (n * b') ⊕ (Fin n × V) → K)) := by
    intro S p hSp
    have h1 := finrank_inf_ker_add (F ⊓ rowSpace C S) Φ
    have h2 : F ⊓ rowSpace C S ⊓ LinearMap.ker Φ = ⊥ := by
      rw [eq_bot_iff]
      rintro z ⟨⟨-, ⟨c, rfl⟩⟩, h3⟩
      have h4 : c = 0 := Subtype.ext (funext fun j => by
        have h5 := congrFun (LinearMap.mem_ker.mp h3) (Sum.inr (j.2, j.1))
        rw [hΦr] at h5
        exact (mul_eq_zero.mp h5).resolve_left (hl0 _))
      rw [h4, map_zero]
      exact Submodule.zero_mem _
    have h3 : (F ⊓ rowSpace C S).map Φ ≤ F.map Φ ⊓ LinearMap.ker (localMap y (n * b') (fun p (s : Fin n × V) => twinArc L p s.2) p) := by
      rintro _ ⟨z, ⟨hzF, ⟨c, rfl⟩⟩, rfl⟩
      refine ⟨⟨_, hzF, rfl⟩, LinearMap.mem_ker.mpr (funext fun d => ?_)⟩
      rw [localMap_apply]
      change -M (restrictTo S c.val) d + ∑ i : Fin n × V, (if twinArc L p i.2 then y i ^ (d : ℕ) else 0) * (l i * c.val (i.2, i.1)) = 0
      rw [hMa, neg_add_eq_zero]
      refine sum_congr rfl fun i _ => ?_
      have h4 : restrictTo S c.val (i.2, i.1) = if i.2 ∈ S then c.val (i.2, i.1) else 0 := by
        rw [restrictTo, LinearMap.pi_apply]
        split_ifs <;> rfl
      rw [h4]
      by_cases h5 : i.2 ∈ S
      · rw [ite_eq_left h5, ite_eq_left ((hSp _).mpr h5)]; ring
      · rw [ite_eq_right h5, ite_eq_right fun h => h5 ((hSp _).mp h)]; ring
    rw [h2, finrank_bot, zero_add] at h1
    rw [← h1]
    exact_mod_cast Submodule.finrank_mono h3
  have h1 := hS (F.map Φ) hW
  have h2 : (finrank K (F.map Φ) : ℝ) ≤ finrank K F := by exact_mod_cast Submodule.finrank_map_le Φ F
  have h3 : 2 * (b : ℝ) * finrank K (F.map Φ) ≤ 2 * b * finrank K F := mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 : ∑ q, ((finrank K ↥(F ⊓ rowSpace C {p | p ≠ q ∧ T p q}) : ℝ) + finrank K ↥(F ⊓ rowSpace C {p | p = q ∨ T p q})) ≤
      ∑ p : V × Bool, (finrank K (F.map Φ ⊓ LinearMap.ker (localMap y (n * b') (fun p (s : Fin n × V) => twinArc L p s.2) p) :
        Submodule K (Fin (n * b') ⊕ (Fin n × V) → K)) : ℝ) := by
    rw [Fintype.sum_prod_type]
    refine sum_le_sum fun q _ => ?_
    rw [Fintype.sum_bool, add_comm]
    refine add_le_add (hrow _ _ fun v => ?_) (hrow _ _ fun v => ?_)
    · unfold twinArc
      by_cases h5 : q = v
      · simp [h5]
      · rw [ite_eq_right h5]
        exact ⟨fun h => Or.inr h, fun h => h.resolve_left fun h' => h5 h'.symm⟩
    · unfold twinArc
      by_cases h5 : q = v
      · simp [h5]
      · rw [ite_eq_right h5]
        exact ⟨fun h => ⟨fun h' => h5 h'.symm, h⟩, fun h => h.2⟩
  linarith

end OddCrossing
