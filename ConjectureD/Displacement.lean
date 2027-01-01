module

public import ConjectureD.Comparison

/-!
# Displacements of the nodes

We displace every node `X p` by a new variable `s p`. The polynomials in the displacements are `P2 F₀ V = MvPolynomial V (P1 F₀ V)`. For a set `S` of at most `k + 1` nodes
`TT S` is the comparison of the solution with the solution for the displaced nodes. The value at which the displacements outside of `S₀` are zero depends only on `S₀`
(`res_TT_eq`).
-/

@[expose] public section

noncomputable section
open Finset
open scoped Classical BigOperators Polynomial

namespace ConjectureD

/-- The polynomials in the displacements `s p`. Their coefficients are polynomials in the nodes. -/
abbrev P2 (F₀ V : Type) [Field F₀] : Type := MvPolynomial V (P1 F₀ V)

variable {F₀ V : Type} [Field F₀]

/-- The displaced nodes `X p + s p`. -/
def dis : P1 F₀ V →+* P2 F₀ V := MvPolynomial.eval₂Hom (MvPolynomial.C.comp MvPolynomial.C) fun p => MvPolynomial.C (MvPolynomial.X p) + MvPolynomial.X p

theorem dis_X (p : V) : dis (MvPolynomial.X p) = (MvPolynomial.C (MvPolynomial.X p) + MvPolynomial.X p : P2 F₀ V) := MvPolynomial.eval₂Hom_X' _ _ p

theorem dis_C (r : F₀) : dis (MvPolynomial.C r) = (MvPolynomial.C (MvPolynomial.C r) : P2 F₀ V) := MvPolynomial.eval₂Hom_C _ _ r

/-- The displacements outside of `S` are set to zero. -/
def res (S : Finset V) : P2 F₀ V →+* P2 F₀ V := MvPolynomial.eval₂Hom MvPolynomial.C fun p => if p ∈ S then MvPolynomial.X p else 0

theorem res_X (S : Finset V) (p : V) : res S (MvPolynomial.X p) = (if p ∈ S then MvPolynomial.X p else 0 : P2 F₀ V) := MvPolynomial.eval₂Hom_X' _ _ p

theorem res_C (S : Finset V) (r : P1 F₀ V) : res S (MvPolynomial.C r) = MvPolynomial.C r := MvPolynomial.eval₂Hom_C _ _ r

/-- The displacement of the coefficients. -/
def disAll : P2 F₀ V →+* P2 F₀ V := MvPolynomial.eval₂Hom dis MvPolynomial.X

theorem disAll_X (p : V) : disAll (MvPolynomial.X p) = (MvPolynomial.X p : P2 F₀ V) := MvPolynomial.eval₂Hom_X' _ _ p

theorem disAll_C (r : P1 F₀ V) : disAll (MvPolynomial.C r) = dis r := MvPolynomial.eval₂Hom_C _ _ r

instance [CharP F₀ 2] : CharP (P2 F₀ V) 2 := charP_of_injective_ringHom (MvPolynomial.C_injective V (P1 F₀ V)) 2

theorem disAll_comp_C : (disAll : P2 F₀ V →+* P2 F₀ V).comp MvPolynomial.C = dis := RingHom.ext disAll_C

theorem disAll_comp_dis [CharP F₀ 2] : (disAll : P2 F₀ V →+* P2 F₀ V).comp dis = MvPolynomial.C := by
  apply MvPolynomial.ringHom_ext
  · intro r
    rw [RingHom.comp_apply, dis_C, disAll_C, dis_C]
  · intro p
    rw [RingHom.comp_apply, dis_X, map_add, disAll_C, disAll_X, dis_X, add_assoc, CharTwo.add_self_eq_zero, add_zero]

theorem coeff_res {S : Finset V} {l : V →₀ ℕ} (hl : l.support ⊆ S) (G : P2 F₀ V) : (res S G).coeff l = G.coeff l := by
  induction G using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, add_apply, add_apply, hp, hq]
  | monomial u r =>
    have h1 : res S (MvPolynomial.monomial u r) = if u.support ⊆ S then MvPolynomial.monomial u r else 0 := by
      rw [res, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial, Finsupp.prod]
      split_ifs with hu
      · rw [MvPolynomial.monomial_eq, Finsupp.prod]
        refine congrArg _ (prod_congr rfl fun p hp => ?_)
        rw [ite_eq_left (hu hp)]
      · obtain ⟨p, hp, hpS⟩ := not_subset.mp hu
        rw [prod_eq_zero hp, mul_zero]
        rw [ite_eq_right hpS, zero_pow (Finsupp.mem_support_iff.mp hp)]
    rw [h1]
    split_ifs with hu
    · rfl
    · rw [AddMonoidAlgebra.coeff_zero, zero_apply, MvPolynomial.coeff_monomial, ite_eq_right]
      rintro rfl
      exact hu hl

theorem coeff_disAll (G : P2 F₀ V) (κ : V →₀ ℕ) : (disAll G).coeff κ = ∑ x ∈ antidiagonal κ, (dis (G.coeff x.1)).coeff x.2 := by
  induction G using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, AddMonoidAlgebra.coeff_add, add_apply, hp, hq, sum_add_distrib]
  | monomial u r =>
    have h1 : disAll (MvPolynomial.monomial u r) = MvPolynomial.monomial u 1 * dis r := by
      rw [disAll, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial, MvPolynomial.monomial_eq, map_one, one_mul, mul_comm]
    rw [h1, MvPolynomial.coeff_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    split_ifs
    · rw [one_mul]
    · rw [zero_mul, map_zero, AddMonoidAlgebra.coeff_zero, zero_apply]

section Comparison

variable [Fintype V] {ρ : V → V → F₀} {k a b : ℕ} {o v : V} {h : (Inv F₀ o)[X][X]}

/-- The field for the identities. -/
abbrev K2 (F₀ V : Type) [Field F₀] : Type := FractionRing (P2 F₀ V)

instance [CharP F₀ 2] : CharP (K2 F₀ V) 2 := charP_of_injective_algebraMap (IsFractionRing.injective (P2 F₀ V) (K2 F₀ V)) 2

omit [Fintype V] in
/-- The images of the weights in this field have the same property. -/
theorem isWeight_K2 (hρ : IsWeight ρ) : IsWeight fun p q => algebraMap (P2 F₀ V) (K2 F₀ V) (MvPolynomial.C (MvPolynomial.C (ρ p q))) :=
  hρ.map (((algebraMap (P2 F₀ V) (K2 F₀ V)).comp MvPolynomial.C).comp MvPolynomial.C)

/-- The comparison of the solution with the displaced solution. -/
def TT (ρ : V → V → F₀) (k : ℕ) (o v : V) (h : (Inv F₀ o)[X][X]) (S : Finset V) : P2 F₀ V :=
  theta (fun p q => MvPolynomial.C (MvPolynomial.C (ρ p q))) k o v h MvPolynomial.C dis S

omit [Fintype V] in
theorem constantCoeff_res_dis (S : Finset V) (p : V) : MvPolynomial.constantCoeff (res S (dis (MvPolynomial.X p)) : P2 F₀ V) = MvPolynomial.X p := by
  rw [dis_X, map_add, res_C, res_X, map_add, MvPolynomial.constantCoeff_C]
  split_ifs
  · rw [MvPolynomial.constantCoeff_X, add_zero]
  · rw [map_zero, add_zero]

omit [Fintype V] in
theorem constantCoeff_dis (r : P1 F₀ V) : MvPolynomial.constantCoeff (dis r : P2 F₀ V) = r := by
  have h1 : (MvPolynomial.constantCoeff : P2 F₀ V →+* P1 F₀ V).comp dis = RingHom.id _ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      rw [RingHom.comp_apply, dis_C, MvPolynomial.constantCoeff_C]; rfl
    · intro p
      rw [RingHom.comp_apply, dis_X, map_add, MvPolynomial.constantCoeff_C, MvPolynomial.constantCoeff_X, add_zero]; rfl
  exact RingHom.congr_fun h1 r

omit [Fintype V] in
theorem inj_C : Function.Injective fun p : V => ((algebraMap (P2 F₀ V) (K2 F₀ V)).comp MvPolynomial.C) (MvPolynomial.X p) :=
  (IsFractionRing.injective (P2 F₀ V) (K2 F₀ V)).comp ((MvPolynomial.C_injective V (P1 F₀ V)).comp MvPolynomial.X_injective)

omit [Fintype V] in
theorem inj_res (S : Finset V) : Function.Injective fun p : V => ((algebraMap (P2 F₀ V) (K2 F₀ V)).comp ((res S).comp dis)) (MvPolynomial.X p) := by
  intro p q hpq
  have h1 : MvPolynomial.constantCoeff (res S (dis (MvPolynomial.X p)) : P2 F₀ V) = MvPolynomial.constantCoeff (res S (dis (MvPolynomial.X q)) : P2 F₀ V) :=
    congrArg MvPolynomial.constantCoeff (IsFractionRing.injective (P2 F₀ V) (K2 F₀ V) hpq)
  rw [constantCoeff_res_dis, constantCoeff_res_dis] at h1
  exact MvPolynomial.X_injective h1

omit [Fintype V] in
theorem inj_dis : Function.Injective fun p : V => ((algebraMap (P2 F₀ V) (K2 F₀ V)).comp dis) (MvPolynomial.X p) := by
  intro p q hpq
  have h1 : MvPolynomial.constantCoeff (dis (MvPolynomial.X p) : P2 F₀ V) = MvPolynomial.constantCoeff (dis (MvPolynomial.X q) : P2 F₀ V) :=
    congrArg MvPolynomial.constantCoeff (IsFractionRing.injective (P2 F₀ V) (K2 F₀ V) hpq)
  rw [constantCoeff_dis, constantCoeff_dis] at h1
  exact MvPolynomial.X_injective h1

theorem res_TT (S₀ S : Finset V) : res S₀ (TT ρ k o v h S) =
    theta (fun p q => MvPolynomial.C (MvPolynomial.C (ρ p q))) k o v h MvPolynomial.C ((res S₀).comp dis) S := by
  rw [TT, map_theta]
  congr 1
  · funext p q; exact res_C S₀ _
  · exact RingHom.ext (res_C S₀)

omit [Fintype V] in
theorem eq_outside (S : Finset V) {p : V} (hp : p ∉ S) : ((algebraMap (P2 F₀ V) (K2 F₀ V)).comp MvPolynomial.C) (MvPolynomial.X p) =
    ((algebraMap (P2 F₀ V) (K2 F₀ V)).comp ((res S).comp dis)) (MvPolynomial.X p) := by
  simp only [RingHom.comp_apply, dis_X, map_add, res_C, res_X, ite_eq_right hp, add_zero]

/-- Only the displacements in `S₀` count. -/
theorem res_TT_eq [CharP F₀ 2] (hρ : IsWeight ρ) (hh : IsSol ρ k a b o h) (ha : 1 ≤ a) (hN : a + b + 2 * k + 1 = Fintype.card V) {S₀ : Finset V} (hv : v ∈ S₀) :
    ∀ n, ∀ S : Finset V, S₀ ⊆ S → S.card = S₀.card + n → S.card ≤ k + 1 → res S₀ (TT ρ k o v h S) = res S₀ (TT ρ k o v h S₀) := by
  intro n
  induction n with
  | zero => intro S h1 h2 _; rw [eq_of_subset_of_card_le h1 (by omega)]
  | succ n ih =>
    intro S h1 h2 h3
    obtain ⟨u, hu, hu'⟩ : ∃ u ∈ S, u ∉ S₀ := by
      by_contra hc
      push Not at hc
      have := card_le_card (show S ⊆ S₀ from hc)
      omega
    have h4 : S₀ ⊆ S.erase u := fun w hw => mem_erase.mpr ⟨fun h' => hu' (h' ▸ hw), h1 hw⟩
    have h5 : (S.erase u).card + 1 = S.card := card_erase_add_one hu
    rw [← ih (S.erase u) h4 (by omega) (by omega), res_TT, res_TT]
    apply IsFractionRing.injective (P2 F₀ V) (K2 F₀ V)
    rw [map_theta, map_theta]
    conv_lhs => rw [← insert_erase hu]
    exact theta_insert (isWeight_K2 hρ) (fun _ _ => rfl) (fun p q => by simp only [RingHom.comp_apply, dis_C, res_C]) hh ha hN inj_C (inj_res S₀) (h4 hv)
      (notMem_erase u S) (by omega) fun p hp => eq_outside S₀ fun hp' => hp (h4 hp')

/-- Without a displacement of `v` the value is zero. -/
theorem res_TT_zero [CharP F₀ 2] (hh : IsSol ρ k a b o h) {S : Finset V} (hS : (S.erase v).card ≤ k) :
    res (S.erase v) (TT ρ k o v h S) = 0 := by
  rw [res_TT]
  apply IsFractionRing.injective (P2 F₀ V) (K2 F₀ V)
  rw [map_theta, map_zero]
  exact theta_zero (fun _ _ => rfl) hh inj_C (inj_res _) hS fun p hp => eq_outside _ hp

theorem TT_swap [CharP F₀ 2] (hρ : IsWeight ρ) (hh : IsSol ρ k a b o h) (ha : 1 ≤ a) (hN : a + b + 2 * k + 1 = Fintype.card V) {S : Finset V}
    (hS : (S.erase v).card ≤ k) : TT ρ k o v h S + disAll (TT ρ k o v h S) = ∑ p, thTerm k o v h MvPolynomial.C dis S p p := by
  have h1 : disAll (TT ρ k o v h S) = theta (fun p q => MvPolynomial.C (MvPolynomial.C (ρ p q))) k o v h dis MvPolynomial.C S := by
    rw [TT, map_theta, disAll_comp_C, disAll_comp_dis]
    simp only [disAll_C, dis_C]
  rw [h1]
  apply IsFractionRing.injective (P2 F₀ V) (K2 F₀ V)
  rw [TT, map_add, map_theta, map_theta, map_sum]
  simp only [map_thTerm]
  exact theta_swap (isWeight_K2 hρ) hh ha hN inj_C inj_dis hS

/-! ### The coefficients -/

omit [Fintype V] in
theorem coeff_X_pow_mul_zero {p : V} {κ : V →₀ ℕ} (hp : p ∉ κ.support) {n : ℕ} (hn : 1 ≤ n) (G : P2 F₀ V) : (MvPolynomial.X p ^ n * G).coeff κ = 0 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul', ite_eq_right]
  intro hle
  have := hle p
  rw [Finsupp.single_eq_same, Finsupp.notMem_support_iff.mp hp] at this
  omega

omit [Fintype V] in
theorem coeff_X_pow_mul_top {p : V} {κ : V →₀ ℕ} {n : ℕ} (hκ : κ.sum (fun _ e => e) = n) (G : P2 F₀ V) :
    (MvPolynomial.X p ^ n * G).coeff κ = if κ = Finsupp.single p n then MvPolynomial.constantCoeff G else 0 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul']
  have h1 : Finsupp.single p n ≤ κ ↔ κ = Finsupp.single p n := by
    constructor
    · intro hle
      obtain ⟨μ, rfl⟩ := le_iff_exists_add.mp hle
      have h2 : μ.sum (fun _ e => e) = 0 := by
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at hκ
        omega
      have h3 : μ = 0 := by
        ext q
        by_contra hq
        have := Finset.single_le_sum (f := fun q => μ q) (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hq)
        have h4 : ∑ q ∈ μ.support, μ q = 0 := h2
        rw [h4] at this
        exact hq (by simpa using this)
      rw [h3, add_zero]
    · intro h'; rw [h']
  by_cases h2 : κ = Finsupp.single p n
  · rw [ite_eq_left (h1.mpr h2), ite_eq_left h2, h2, tsub_self, one_mul]; rfl
  · rw [ite_eq_right (fun h' => h2 (h1.mp h')), ite_eq_right h2]

end Comparison

end ConjectureD
