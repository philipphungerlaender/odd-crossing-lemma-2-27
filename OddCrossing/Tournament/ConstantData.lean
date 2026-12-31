import OddCrossing.Tournament.MomentSystems
import OddCrossing.Tournament.RowSpaces
import OddCrossing.Defs

/-! **Constant data.** A finite-dimensional space `E` with a vector `e`, a functional `β` with `β e = 0` and a subspace `Γ p` for every vertex `p`
gives a subspace of the dual space of the system for every choice of the points. Its dimension and the dimensions of its intersections with the
kernels of the local maps are, for many copies, given by the maxima of the degrees of the subspaces of `E`. -/

set_option linter.unusedSectionVars false

noncomputable section
open Finset Module
open scoped Classical BigOperators

namespace OddCrossing

section Degree

variable {K V E : Type} [Field K] [Fintype V] [AddCommGroup E] [Module K E] [FiniteDimensional K E]

/-- The degree of a subspace with respect to the subspaces `Γ p`. -/
def deg (b : ℕ) (Γ : V → Submodule K E) (L : Submodule K E) : ℤ :=
  ∑ p, (finrank K (L ⊓ Γ p : Submodule K E) : ℤ) - b * finrank K L

theorem deg_bot (b : ℕ) (Γ : V → Submodule K E) : deg b Γ ⊥ = 0 := by
  have h1 : ∀ p, (finrank K (⊥ ⊓ Γ p : Submodule K E) : ℤ) = 0 := fun p => by rw [bot_inf_eq, finrank_bot, Nat.cast_zero]
  rw [deg, sum_eq_zero fun p _ => h1 p, finrank_bot]; simp

theorem deg_le (b : ℕ) (Γ : V → Submodule K E) (L : Submodule K E) : deg b Γ L ≤ Fintype.card V * finrank K E := by
  have h1 : ∑ p, (finrank K (L ⊓ Γ p : Submodule K E) : ℤ) ≤ ∑ _p : V, (finrank K E : ℤ) :=
    sum_le_sum fun p _ => by exact_mod_cast Submodule.finrank_le _
  rw [sum_const, card_univ, nsmul_eq_mul] at h1
  have h2 : (0 : ℤ) ≤ b * finrank K L := by positivity
  rw [deg]; linarith

/-- **The degree is supermodular.** -/
theorem deg_add_le (b : ℕ) (Γ : V → Submodule K E) (L L' : Submodule K E) : deg b Γ L + deg b Γ L' ≤ deg b Γ (L ⊔ L') + deg b Γ (L ⊓ L') := by
  have h1 : ∀ p, (finrank K (L ⊓ Γ p : Submodule K E) : ℤ) + finrank K (L' ⊓ Γ p : Submodule K E) ≤
      finrank K ((L ⊔ L') ⊓ Γ p : Submodule K E) + finrank K ((L ⊓ L') ⊓ Γ p : Submodule K E) := by
    intro p
    have h2 := Submodule.finrank_sup_add_finrank_inf_eq (L ⊓ Γ p) (L' ⊓ Γ p)
    have h3 : (L ⊓ Γ p) ⊔ (L' ⊓ Γ p) ≤ (L ⊔ L') ⊓ Γ p :=
      sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)
    have h4 : (L ⊓ Γ p) ⊓ (L' ⊓ Γ p) = (L ⊓ L') ⊓ Γ p := inf_inf_distrib_right _ _ _ |>.symm
    have h5 := Submodule.finrank_mono h3
    rw [h4] at h2
    omega
  have h2 := sum_le_sum fun p (_ : p ∈ univ) => h1 p
  rw [sum_add_distrib, sum_add_distrib] at h2
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq L L'
  have h4 : (b : ℤ) * finrank K (L ⊔ L' : Submodule K E) + b * finrank K (L ⊓ L' : Submodule K E) = b * finrank K L + b * finrank K L' := by
    have h5 : ((finrank K (L ⊔ L' : Submodule K E) + finrank K (L ⊓ L' : Submodule K E) : ℕ) : ℤ) = ((finrank K L + finrank K L' : ℕ) : ℤ) := by rw [h3]
    push_cast at h5
    rw [← mul_add, h5, mul_add]
  simp only [deg]
  linarith

/-- The degree depends only on the dimensions of the intersections. -/
theorem deg_congr (b : ℕ) {Γ Γ' : V → Submodule K E} {L : Submodule K E}
    (h : ∀ p, finrank K (L ⊓ Γ p : Submodule K E) = finrank K (L ⊓ Γ' p : Submodule K E)) : deg b Γ L = deg b Γ' L := by
  rw [deg, deg, sum_congr rfl fun p _ => by rw [h p]]

/-- The largest degree of the subspaces with a property. -/
def maxDeg (b : ℕ) (Γ : V → Submodule K E) (P : Submodule K E → Prop) : ℤ := sSup {m | ∃ L, P L ∧ deg b Γ L = m}

theorem le_maxDeg (b : ℕ) (Γ : V → Submodule K E) {P : Submodule K E → Prop} {L : Submodule K E} (hL : P L) : deg b Γ L ≤ maxDeg b Γ P := by
  refine le_csSup ⟨Fintype.card V * finrank K E, ?_⟩ ⟨L, hL, rfl⟩
  rintro m ⟨L', _, rfl⟩
  exact deg_le b Γ L'

theorem exists_maxDeg (b : ℕ) (Γ : V → Submodule K E) {P : Submodule K E → Prop} {L₀ : Submodule K E} (h₀ : P L₀) :
    ∃ L, P L ∧ deg b Γ L = maxDeg b Γ P := by
  have h1 : (maxDeg b Γ P) ∈ {m | ∃ L, P L ∧ deg b Γ L = m} := by
    refine Int.csSup_mem ⟨_, L₀, h₀, rfl⟩ ⟨Fintype.card V * finrank K E, ?_⟩
    rintro m ⟨L', _, rfl⟩
    exact deg_le b Γ L'
  exact h1

theorem maxDeg_le (b : ℕ) (Γ : V → Submodule K E) {P : Submodule K E → Prop} {L₀ : Submodule K E} (h₀ : P L₀) {B : ℤ}
    (h : ∀ L, P L → deg b Γ L ≤ B) : maxDeg b Γ P ≤ B := by
  obtain ⟨L, hL, h1⟩ := exists_maxDeg b Γ h₀
  rw [← h1]; exact h L hL

end Degree

section Twist

variable {K V E : Type} [Field K] [Fintype V] [AddCommGroup E] [Module K E]

/-- The twist by a vector and a functional. -/
def twist (e : E) (β : E →ₗ[K] K) : E →ₗ[K] E := LinearMap.id + β.smulRight e

theorem twist_apply (e : E) (β : E →ₗ[K] K) (y : E) : twist e β y = y + β y • e := rfl

/-- The subspaces with a twist for the vertices of a set. -/
def twistIf (e : E) (β : E →ₗ[K] K) (S : V → Prop) (Γ : V → Submodule K E) (p : V) : Submodule K E :=
  if S p then (Γ p).map (twist e β) else Γ p

variable {e : E} {β : E →ₗ[K] K}

theorem beta_twist (hβ : β e = 0) (y : E) : β (twist e β y) = β y := by
  rw [twist_apply, map_add, map_smul, hβ, smul_zero, add_zero]

theorem twist_twist (h2 : (2 : K) = 0) (hβ : β e = 0) (y : E) : twist e β (twist e β y) = y := by
  rw [twist_apply e β (twist e β y), beta_twist hβ, twist_apply, add_assoc, ← add_smul, ← two_mul, h2, zero_mul, zero_smul, add_zero]

theorem twist_injective (h2 : (2 : K) = 0) (hβ : β e = 0) : Function.Injective (twist e β) := fun y z h => by
  rw [← twist_twist h2 hβ y, h, twist_twist h2 hβ]

/-- The twist with an exponent. -/
def twistIfMap (e : E) (β : E →ₗ[K] K) (c : Prop) : E →ₗ[K] E := if c then twist e β else LinearMap.id

theorem twistIfMap_apply (c : Prop) (y : E) : twistIfMap e β c y = y + (if c then β y else 0) • e := by
  unfold twistIfMap
  split_ifs
  · rfl
  · rw [zero_smul, add_zero]; rfl

theorem beta_twistIfMap (hβ : β e = 0) (c : Prop) (y : E) : β (twistIfMap e β c y) = β y := by
  rw [twistIfMap_apply, map_add, map_smul, hβ, smul_zero, add_zero]

theorem twistIfMap_twistIfMap (h2 : (2 : K) = 0) (hβ : β e = 0) (c : Prop) (y : E) : twistIfMap e β c (twistIfMap e β c y) = y := by
  unfold twistIfMap
  split_ifs
  · exact twist_twist h2 hβ y
  · rfl

theorem mem_twistIf (h2 : (2 : K) = 0) (hβ : β e = 0) {S : V → Prop} {Γ : V → Submodule K E} {p : V} {y : E} :
    y ∈ twistIf e β S Γ p ↔ twistIfMap e β (S p) y ∈ Γ p := by
  unfold twistIf twistIfMap
  split_ifs
  · constructor
    · rintro ⟨z, hz, rfl⟩; rwa [twist_twist h2 hβ]
    · exact fun h => ⟨_, h, twist_twist h2 hβ y⟩
  · exact Iff.rfl

/-- On the kernel of the functional nothing changes. -/
theorem inf_twistIf_of_le_ker (h2 : (2 : K) = 0) (hβ : β e = 0) {S : V → Prop} {Γ : V → Submodule K E} {p : V} {L : Submodule K E}
    (hL : L ≤ LinearMap.ker β) : L ⊓ twistIf e β S Γ p = L ⊓ Γ p := by
  ext y
  rw [Submodule.mem_inf, Submodule.mem_inf]
  refine and_congr_right fun hy => ?_
  rw [mem_twistIf h2 hβ, twistIfMap_apply, show β y = 0 from hL hy, ite_self, zero_smul, add_zero]

/-- For subspaces that contain the vector `e` the dimensions do not change. -/
theorem finrank_inf_twistIf_of_mem (h2 : (2 : K) = 0) (hβ : β e = 0) {S : V → Prop} {Γ : V → Submodule K E} {p : V} {L : Submodule K E}
    (hL : e ∈ L) : finrank K (L ⊓ twistIf e β S Γ p : Submodule K E) = finrank K (L ⊓ Γ p : Submodule K E) := by
  have hinj : Function.Injective (twistIfMap e β (S p)) := fun y z h => by
    rw [← twistIfMap_twistIfMap h2 hβ (S p) y, h, twistIfMap_twistIfMap h2 hβ]
  have h1 : L ⊓ twistIf e β S Γ p = (L ⊓ Γ p).map (twistIfMap e β (S p)) := by
    ext y
    have h3 : ∀ z, twistIfMap e β (S p) z ∈ L ↔ z ∈ L := fun z => by
      rw [twistIfMap_apply]
      exact Submodule.add_mem_iff_left _ (Submodule.smul_mem _ _ hL)
    rw [Submodule.mem_inf, mem_twistIf h2 hβ, Submodule.mem_map]
    constructor
    · rintro ⟨h4, h5⟩
      exact ⟨_, ⟨(h3 y).mpr h4, h5⟩, twistIfMap_twistIfMap h2 hβ _ _⟩
    · rintro ⟨z, ⟨h4, h5⟩, rfl⟩
      exact ⟨(h3 z).mpr h4, by rwa [twistIfMap_twistIfMap h2 hβ]⟩
  rw [h1]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _)).symm

theorem deg_twistIf_of_le_ker [FiniteDimensional K E] (h2 : (2 : K) = 0) (hβ : β e = 0) (b : ℕ) {S : V → Prop} {Γ : V → Submodule K E}
    {L : Submodule K E} (hL : L ≤ LinearMap.ker β) : deg b (twistIf e β S Γ) L = deg b Γ L :=
  deg_congr b fun p => by rw [inf_twistIf_of_le_ker h2 hβ hL]

theorem deg_twistIf_of_mem [FiniteDimensional K E] (h2 : (2 : K) = 0) (hβ : β e = 0) (b : ℕ) {S : V → Prop} {Γ : V → Submodule K E}
    {L : Submodule K E} (hL : e ∈ L) : deg b (twistIf e β S Γ) L = deg b Γ L :=
  deg_congr b fun _ => finrank_inf_twistIf_of_mem h2 hβ hL

end Twist

section Data

variable {K E J : Type} [Field K] [AddCommGroup E] [Module K E] [Fintype J]

/-- If a linear map vanishes on a part of small codimension, the image under a second map is not much larger. -/
theorem finrank_map_le_add {X Y Z : Type} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]
    (S : Submodule K X) [FiniteDimensional K S] (g : X →ₗ[K] Y) (f : X →ₗ[K] Z) :
    finrank K (S.map g) ≤ finrank K ((S ⊓ LinearMap.ker f).map g) + finrank K (S.map f) := by
  have : FiniteDimensional K (S ⊓ LinearMap.ker f : Submodule K X) := Submodule.finiteDimensional_of_le inf_le_left
  have : FiniteDimensional K (S ⊓ LinearMap.ker g : Submodule K X) := Submodule.finiteDimensional_of_le inf_le_left
  have h1 := finrank_inf_ker_add S g
  have h2 := finrank_inf_ker_add S f
  have h3 := finrank_inf_ker_add (S ⊓ LinearMap.ker f) g
  have h4 : finrank K (S ⊓ LinearMap.ker f ⊓ LinearMap.ker g : Submodule K X) ≤ finrank K (S ⊓ LinearMap.ker g : Submodule K X) :=
    Submodule.finrank_mono (inf_le_inf_right _ inf_le_left)
  omega

/-- Weaker conditions for the moments. -/
theorem finrank_momSol_relax [FiniteDimensional K E] (x : J → K) (G : J → Submodule K E) {C C' : ℕ → Submodule K E} {m : ℕ}
    (hC : ∀ d < m, C d ≤ C' d) :
    finrank K (momSol x G C' m) ≤ finrank K (momSol x G C m) + ∑ d ∈ range m, (finrank K (C' d) - finrank K (C d)) := by
  let f : (J → E) →ₗ[K] (∀ d : Fin m, E ⧸ C d) := LinearMap.pi fun d => (C d).mkQ.comp (moment x d)
  have h1 := finrank_inf_ker_add (momSol x G C' m) f
  have h2 : momSol x G C' m ⊓ LinearMap.ker f ≤ momSol x G C m := by
    rintro u ⟨hu, h3⟩
    refine mem_momSol.mpr ⟨(mem_momSol.mp hu).1, fun d hd => ?_⟩
    have h4 := (Submodule.Quotient.mk_eq_zero (C d)).mp (congrFun (LinearMap.mem_ker.mp h3) ⟨d, hd⟩)
    rwa [moment_apply] at h4
  have h3 : finrank K ((momSol x G C' m).map f) ≤ ∑ d ∈ range m, (finrank K (C' d) - finrank K (C d)) := by
    have h5 : (momSol x G C' m).map f ≤ ⨅ d : Fin m, ((C' d).map (C d).mkQ).comap (LinearMap.proj d) := by
      rintro _ ⟨u, hu, rfl⟩
      rw [Submodule.mem_iInf]
      intro d
      refine Submodule.mem_map.mpr ⟨moment x d u, ?_, rfl⟩
      rw [moment_apply]
      exact (mem_momSol.mp hu).2 d d.isLt
    refine (Submodule.finrank_mono h5).trans (le_of_eq ?_)
    rw [finrank_iInf_comap_proj, ← Fin.sum_univ_eq_sum_range (fun d => finrank K (C' d) - finrank K (C d))]
    refine sum_congr rfl fun d _ => ?_
    have h6 := finrank_inf_ker_add (C' d) (C d).mkQ
    rw [Submodule.ker_mkQ, inf_eq_right.mpr (hC d d.isLt)] at h6
    omega
  have h4 := Submodule.finrank_mono h2
  omega

/-- The families `u` of vectors in the subspaces together with the first part `A` of a vector of the dual space. -/
def dataPairs (x : J → K) (nb : ℕ) (e : E) (G : J → Submodule K E) (C : ℕ → Submodule K E) (m : ℕ) : Submodule K ((J → E) × (Fin nb → K)) where
  carrier := {z | (∀ v, z.1 v ∈ G v) ∧ (∀ d : Fin nb, ∑ v, x v ^ (d : ℕ) • z.1 v + z.2 d • e ∈ C d) ∧
    ∀ d, nb ≤ d → d < m → ∑ v, x v ^ d • z.1 v ∈ C d}
  zero_mem' := by
    refine ⟨fun v => Submodule.zero_mem _, fun d => ?_, fun d _ _ => ?_⟩ <;> simp
  add_mem' := by
    rintro z z' ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
    refine ⟨fun v => Submodule.add_mem _ (h1 v) (h1' v), fun d => ?_, fun d hd hd' => ?_⟩
    · have h4 := Submodule.add_mem _ (h2 d) (h2' d)
      have h5 : ∑ v, x v ^ (d : ℕ) • (z + z').1 v + (z + z').2 d • e =
          (∑ v, x v ^ (d : ℕ) • z.1 v + z.2 d • e) + (∑ v, x v ^ (d : ℕ) • z'.1 v + z'.2 d • e) := by
        rw [add_add_add_comm, ← sum_add_distrib, ← add_smul]
        congr 1
        exact sum_congr rfl fun v _ => smul_add _ _ _
      rw [h5]; exact h4
    · have h4 := Submodule.add_mem _ (h3 d hd hd') (h3' d hd hd')
      rw [← sum_add_distrib] at h4
      have h5 : ∑ v, x v ^ d • (z + z').1 v = ∑ v, (x v ^ d • z.1 v + x v ^ d • z'.1 v) := sum_congr rfl fun v _ => smul_add _ _ _
      rw [h5]; exact h4
  smul_mem' := by
    rintro c z ⟨h1, h2, h3⟩
    refine ⟨fun v => Submodule.smul_mem _ _ (h1 v), fun d => ?_, fun d hd hd' => ?_⟩
    · have h4 := Submodule.smul_mem _ c (h2 d)
      have h5 : ∑ v, x v ^ (d : ℕ) • (c • z).1 v + (c • z).2 d • e = c • (∑ v, x v ^ (d : ℕ) • z.1 v + z.2 d • e) := by
        rw [smul_add, smul_sum, smul_smul]
        congr 1
        exact sum_congr rfl fun v _ => smul_comm _ _ _
      rw [h5]; exact h4
    · have h4 := Submodule.smul_mem _ c (h3 d hd hd')
      have h5 : ∑ v, x v ^ d • (c • z).1 v = c • ∑ v, x v ^ d • z.1 v := by
        rw [smul_sum]; exact sum_congr rfl fun v _ => smul_comm _ _ _
      rw [h5]; exact h4

/-- The vector of the dual space. -/
def dataOut (nb : ℕ) (β : E →ₗ[K] K) : ((J → E) × (Fin nb → K)) →ₗ[K] (Fin nb ⊕ J → K) :=
  LinearMap.pi (Sum.elim (fun d => (LinearMap.proj d).comp (LinearMap.snd K (J → E) (Fin nb → K)))
    fun v => β.comp ((LinearMap.proj v).comp (LinearMap.fst K (J → E) (Fin nb → K))))

theorem dataOut_inl (nb : ℕ) (β : E →ₗ[K] K) (z : (J → E) × (Fin nb → K)) (d : Fin nb) : dataOut nb β z (Sum.inl d) = z.2 d := rfl

theorem dataOut_inr (nb : ℕ) (β : E →ₗ[K] K) (z : (J → E) × (Fin nb → K)) (v : J) : dataOut nb β z (Sum.inr v) = β (z.1 v) := rfl

/-- **The subspace of the dual space that belongs to constant data.** The moments of the vectors may lie in given subspaces `C d`. -/
def dataSpace (x : J → K) (nb : ℕ) (e : E) (β : E →ₗ[K] K) (G : J → Submodule K E) (C : ℕ → Submodule K E) (m : ℕ) : Submodule K (Fin nb ⊕ J → K) :=
  (dataPairs x nb e G C m).map (dataOut nb β)

variable {x : J → K} {nb : ℕ} {e : E} {β : E →ₗ[K] K} {G : J → Submodule K E}

theorem dataSpace_le_codeDual (hβ : β e = 0) {C : ℕ → Submodule K E} {m : ℕ} (hC : ∀ d < nb, C d ≤ LinearMap.ker β) :
    dataSpace x nb e β G C m ≤ codeDual x nb := by
  rintro _ ⟨z, hz, rfl⟩
  rw [mem_codeDual]
  intro d
  have h1 : β (∑ v, x v ^ (d : ℕ) • z.1 v + z.2 d • e) = 0 := hC d d.isLt (hz.2.1 d)
  rw [map_add, map_smul, hβ, smul_zero, add_zero, map_sum] at h1
  rw [← h1]
  exact sum_congr rfl fun v _ => by rw [map_smul]; rfl

/-- The map for the intersection with the kernel of a local map. -/
def rowMap (x : J → K) (nb : ℕ) (β : E →ₗ[K] K) (S : J → Prop) : (J → E) →ₗ[K] (Fin nb ⊕ J → K) :=
  LinearMap.pi (Sum.elim (fun d : Fin nb => ∑ v, (if S v then x v ^ (d : ℕ) else 0) • β.comp (LinearMap.proj v)) fun v => β.comp (LinearMap.proj v))

theorem rowMap_inl (S : J → Prop) (u : J → E) (d : Fin nb) :
    rowMap x nb β S u (Sum.inl d) = ∑ v, (if S v then x v ^ (d : ℕ) else 0) * β (u v) := by
  change (∑ v, (if S v then x v ^ (d : ℕ) else 0) • β.comp (LinearMap.proj (R := K) (φ := fun _ : J => E) v)) u = _
  rw [LinearMap.sum_apply]; rfl

theorem rowMap_inr (S : J → Prop) (u : J → E) (v : J) : rowMap x nb β S u (Sum.inr v) = β (u v) := rfl

theorem sum_smul_twistIfMap (S : J → Prop) (u : J → E) (d : ℕ) :
    ∑ v, x v ^ d • twistIfMap e β (S v) (u v) = ∑ v, x v ^ d • u v + (∑ v, (if S v then x v ^ d else 0) * β (u v)) • e := by
  rw [sum_smul, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [twistIfMap_apply, smul_add, smul_smul]
  split_ifs
  · rfl
  · rw [mul_zero, zero_mul]

/-- **The intersection with the kernel of a local map: the lower bound.** -/
theorem finrank_momSol_twist_le [FiniteDimensional K E] {P : Type} [Fintype P] (h2 : (2 : K) = 0) (hβ : β e = 0) (F : P → J → Prop) (p : P) {C : ℕ → Submodule K E}
    {m : ℕ} (hm : nb ≤ m) (hC : ∀ d, nb ≤ d → d < m → e ∈ C d) :
    finrank K (momSol x (twistIf e β (F p) G) C m) ≤
      finrank K (dataSpace x nb e β G C m ⊓ LinearMap.ker (localMap x nb F p) : Submodule K (Fin nb ⊕ J → K)) +
        finrank K (momSol x (fun v => G v ⊓ LinearMap.ker β) C m) := by
  have h1 := finrank_inf_ker_add (momSol x (twistIf e β (F p) G) C m) (rowMap x nb β (F p))
  have h3 : momSol x (twistIf e β (F p) G) C m ⊓ LinearMap.ker (rowMap x nb β (F p)) ≤ momSol x (fun v => G v ⊓ LinearMap.ker β) C m := by
    rintro u ⟨hu, h4⟩
    have h5 : ∀ v, β (u v) = 0 := fun v => congrFun (LinearMap.mem_ker.mp h4) (Sum.inr v)
    have h6 := mem_momSol.mp hu
    refine mem_momSol.mpr ⟨fun v => ⟨?_, h5 v⟩, h6.2⟩
    have h7 := (mem_twistIf h2 hβ).mp (h6.1 v)
    rwa [twistIfMap_apply, h5 v, ite_self, zero_smul, add_zero] at h7
  have h4 : (momSol x (twistIf e β (F p) G) C m).map (rowMap x nb β (F p)) ≤
      dataSpace x nb e β G C m ⊓ LinearMap.ker (localMap x nb F p) := by
    rintro _ ⟨u, hu, rfl⟩
    have h6 := mem_momSol.mp hu
    refine ⟨⟨(fun v => twistIfMap e β (F p v) (u v), fun d => ∑ v, (if F p v then x v ^ (d : ℕ) else 0) * β (u v)), ⟨fun v => ?_, fun d => ?_, fun d hd hd' => ?_⟩, ?_⟩, ?_⟩
    · exact (mem_twistIf h2 hβ).mp (h6.1 v)
    · have h7 : ∑ v, x v ^ (d : ℕ) • twistIfMap e β (F p v) (u v) + (∑ v, (if F p v then x v ^ (d : ℕ) else 0) * β (u v)) • e =
          ∑ v, x v ^ (d : ℕ) • u v := by
        rw [sum_smul_twistIfMap, add_assoc, ← add_smul, ← two_mul, h2, zero_mul, zero_smul, add_zero]
      change ∑ v, x v ^ (d : ℕ) • twistIfMap e β (F p v) (u v) + (∑ v, (if F p v then x v ^ (d : ℕ) else 0) * β (u v)) • e ∈ C d
      rw [h7]; exact h6.2 d (d.isLt.trans_le hm)
    · change ∑ v, x v ^ d • twistIfMap e β (F p v) (u v) ∈ C d
      rw [sum_smul_twistIfMap]
      exact Submodule.add_mem _ (h6.2 d hd') (Submodule.smul_mem _ _ (hC d hd hd'))
    · funext j
      rcases j with d | v
      · rw [dataOut_inl, rowMap_inl]
      · rw [dataOut_inr, rowMap_inr]; exact beta_twistIfMap hβ _ _
    · refine LinearMap.mem_ker.mpr (funext fun d => ?_)
      rw [localMap_apply, rowMap_inl]
      simp only [rowMap_inr]
      rw [← two_mul, h2, zero_mul]; rfl
  have h5 := Submodule.finrank_mono h3
  have h6 := Submodule.finrank_mono h4
  omega

/-- **The intersection with the kernel of a local map: the upper bound.** -/
theorem finrank_data_inf_ker_add_le [FiniteDimensional K E] {P : Type} [Fintype P] (h2 : (2 : K) = 0) (hβ : β e = 0) (F : P → J → Prop) (p : P) :
    finrank K (dataSpace x nb e β G (fun _ => ⊥) nb ⊓ LinearMap.ker (localMap x nb F p) : Submodule K (Fin nb ⊕ J → K)) +
        finrank K (momSol x (fun v => G v ⊓ LinearMap.ker β) (fun _ => ⊥) nb) ≤
      finrank K (momSol x (twistIf e β (F p) G) (fun _ => ⊥) nb) := by
  have h1 := finrank_inf_ker_add (momSol x (twistIf e β (F p) G) (fun _ => ⊥) nb) (rowMap x nb β (F p))
  have h3 : momSol x (fun v => G v ⊓ LinearMap.ker β) (fun _ => ⊥) nb ≤
      momSol x (twistIf e β (F p) G) (fun _ => ⊥) nb ⊓ LinearMap.ker (rowMap x nb β (F p)) := by
    intro u hu
    have h6 := mem_momSol.mp hu
    have h5 : ∀ v, β (u v) = 0 := fun v => (h6.1 v).2
    refine ⟨mem_momSol.mpr ⟨fun v => (mem_twistIf h2 hβ).mpr ?_, h6.2⟩, LinearMap.mem_ker.mpr (funext fun j => ?_)⟩
    · rw [twistIfMap_apply, h5 v, ite_self, zero_smul, add_zero]; exact (h6.1 v).1
    · rcases j with d | v
      · rw [rowMap_inl]
        exact sum_eq_zero fun v _ => by rw [h5 v, mul_zero]
      · exact h5 v
  have h4 : dataSpace x nb e β G (fun _ => ⊥) nb ⊓ LinearMap.ker (localMap x nb F p) ≤
      (momSol x (twistIf e β (F p) G) (fun _ => ⊥) nb).map (rowMap x nb β (F p)) := by
    rintro _ ⟨⟨z, hz, rfl⟩, h5⟩
    have h6 : ∀ d : Fin nb, ∑ v, (if F p v then x v ^ (d : ℕ) else 0) * β (z.1 v) = z.2 d := by
      intro d
      have h7 := congrFun (LinearMap.mem_ker.mp h5) d
      rw [localMap_apply, dataOut_inl] at h7
      simp only [dataOut_inr] at h7
      have h8 : z.2 d + z.2 d = 0 := by rw [← two_mul, h2, zero_mul]
      exact add_left_cancel (h7.trans h8.symm)
    refine ⟨fun v => twistIfMap e β (F p v) (z.1 v), mem_momSol.mpr ⟨fun v => (mem_twistIf h2 hβ).mpr ?_, fun d hd => ?_⟩, funext fun j => ?_⟩
    · rw [twistIfMap_twistIfMap h2 hβ]; exact hz.1 v
    · have h7 := hz.2.1 ⟨d, hd⟩
      change ∑ v, x v ^ d • twistIfMap e β (F p v) (z.1 v) ∈ _
      rw [sum_smul_twistIfMap, h6 ⟨d, hd⟩]
      exact h7
    · rcases j with d | v
      · rw [rowMap_inl, dataOut_inl, ← h6 d]
        exact sum_congr rfl fun v _ => by rw [beta_twistIfMap hβ]
      · rw [rowMap_inr, dataOut_inr]; exact beta_twistIfMap hβ _ _
  have h5 := Submodule.finrank_mono h3
  have h6 := Submodule.finrank_mono h4
  omega

/-- **The dimension of the subspace.** -/
theorem finrank_dataSpace_add [FiniteDimensional K E] (he : e ≠ 0) :
    finrank K (dataSpace x nb e β G (fun _ => ⊥) nb) + finrank K (momSol x (fun v => G v ⊓ LinearMap.ker β) (fun _ => ⊥) nb) =
      finrank K (momSol x G (fun _ => K ∙ e) nb) := by
  set Z := dataPairs x nb e G (fun _ => ⊥) nb with hZ
  let π : ((J → E) × (Fin nb → K)) →ₗ[K] (J → E) := LinearMap.fst K _ _
  have h1 := finrank_inf_ker_add Z π
  have h2 := finrank_inf_ker_add Z (dataOut nb β)
  have h3 := finrank_inf_ker_add (Z ⊓ LinearMap.ker (dataOut nb β)) π
  have h4 : Z ⊓ LinearMap.ker π = ⊥ := by
    rw [eq_bot_iff]
    rintro z ⟨hz, h5⟩
    have h6 : z.1 = 0 := h5
    refine (Submodule.mem_bot K).mpr (Prod.ext h6 (funext fun d => ?_))
    have h7 := (Submodule.mem_bot K).mp (hz.2.1 d)
    rw [h6] at h7
    simp only [Pi.zero_apply, smul_zero, sum_const_zero, zero_add] at h7
    exact (smul_eq_zero.mp h7).resolve_right he
  have h5 : Z.map π = momSol x G (fun _ => K ∙ e) nb := by
    ext u
    rw [Submodule.mem_map, mem_momSol]
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨hz.1, fun d hd => ?_⟩
      have h7 : ∑ v, x v ^ d • z.1 v = -(z.2 ⟨d, hd⟩ • e) := eq_neg_of_add_eq_zero_left ((Submodule.mem_bot K).mp (hz.2.1 ⟨d, hd⟩))
      change ∑ v, x v ^ d • z.1 v ∈ _
      rw [h7]
      exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e))
    · rintro ⟨h6, h7⟩
      have h8 : ∀ d : Fin nb, ∃ c : K, c • e = ∑ v, x v ^ (d : ℕ) • u v := fun d => Submodule.mem_span_singleton.mp (h7 d d.isLt)
      choose c hc using h8
      refine ⟨(u, fun d => -c d), ⟨h6, fun d => (Submodule.mem_bot K).mpr ?_, fun d h9 h10 => absurd h10 (by omega)⟩, rfl⟩
      change ∑ v, x v ^ (d : ℕ) • u v + (-c d) • e = 0
      rw [← hc d, neg_smul, add_neg_cancel]
  have h6 : Z ⊓ LinearMap.ker (dataOut nb β) ⊓ LinearMap.ker π = ⊥ := by
    rw [eq_bot_iff, ← h4]; exact inf_le_inf_right _ inf_le_left
  have h7 : (Z ⊓ LinearMap.ker (dataOut nb β)).map π = momSol x (fun v => G v ⊓ LinearMap.ker β) (fun _ => ⊥) nb := by
    ext u
    rw [Submodule.mem_map, mem_momSol]
    constructor
    · rintro ⟨z, ⟨hz, h8⟩, rfl⟩
      refine ⟨fun v => ⟨hz.1 v, congrFun (LinearMap.mem_ker.mp h8) (Sum.inr v)⟩, fun d hd => ?_⟩
      have h9 := hz.2.1 ⟨d, hd⟩
      have h10 : z.2 ⟨d, hd⟩ = 0 := congrFun (LinearMap.mem_ker.mp h8) (Sum.inl ⟨d, hd⟩)
      rw [h10, zero_smul, add_zero] at h9
      exact h9
    · rintro ⟨h8, h9⟩
      refine ⟨(u, 0), ⟨⟨fun v => (h8 v).1, fun d => ?_, fun d h10 h11 => absurd h11 (by omega)⟩, LinearMap.mem_ker.mpr (funext fun j => ?_)⟩, rfl⟩
      · change ∑ v, x v ^ (d : ℕ) • u v + (0 : K) • e ∈ _
        rw [zero_smul, add_zero]; exact h9 d d.isLt
      · rcases j with d | v
        · rfl
        · exact (h8 v).2
  rw [h4, finrank_bot, zero_add, h5] at h1
  rw [h6, finrank_bot, zero_add, h7] at h3
  rw [h1, h3, ← h2, add_comm]
  rfl

/-- The dimension if the moments may lie in larger subspaces. -/
theorem finrank_dataSpace_relax [FiniteDimensional K E] (C : ℕ → Submodule K E) :
    finrank K (dataSpace x nb e β G C nb) ≤ finrank K (dataSpace x nb e β G (fun _ => ⊥) nb) + ∑ d ∈ range nb, finrank K (C d) := by
  let f : ((J → E) × (Fin nb → K)) →ₗ[K] (Fin nb → E) :=
    LinearMap.pi fun d => (moment x d).comp (LinearMap.fst K _ _) + ((LinearMap.proj d).comp (LinearMap.snd K (J → E) (Fin nb → K))).smulRight e
  have hf : ∀ z d, f z d = ∑ v, x v ^ (d : ℕ) • z.1 v + z.2 d • e := fun z d => by
    change moment x d z.1 + z.2 d • e = _
    rw [moment_apply]
  have h1 := finrank_map_le_add (dataPairs x nb e G C nb) (dataOut nb β) f
  have h2 : dataPairs x nb e G C nb ⊓ LinearMap.ker f ≤ dataPairs x nb e G (fun _ => ⊥) nb := by
    rintro z ⟨hz, h3⟩
    refine ⟨hz.1, fun d => (Submodule.mem_bot K).mpr ?_, fun d h9 h10 => absurd h10 (by omega)⟩
    rw [← hf]; exact congrFun (LinearMap.mem_ker.mp h3) d
  have h3 := Submodule.finrank_mono (Submodule.map_mono (f := dataOut nb β) h2)
  have h4 : finrank K ((dataPairs x nb e G C nb).map f) ≤ ∑ d ∈ range nb, finrank K (C d) := by
    have h5 : (dataPairs x nb e G C nb).map f ≤ ⨅ d : Fin nb, (C d).comap (LinearMap.proj d) := by
      rintro _ ⟨z, hz, rfl⟩
      rw [Submodule.mem_iInf]
      intro d
      change f z d ∈ C d
      rw [hf]; exact hz.2.1 d
    refine (Submodule.finrank_mono h5).trans (le_of_eq ?_)
    rw [finrank_iInf_comap_proj, ← Fin.sum_univ_eq_sum_range (fun d => finrank K (C d))]
  unfold dataSpace
  omega

/-- The dimension if there are more equations. -/
theorem finrank_dataSpace_le_momSol [FiniteDimensional K E] (he : e ≠ 0) {C : ℕ → Submodule K E} {m : ℕ} (hC : ∀ d < nb, C d = ⊥) :
    finrank K (dataSpace x nb e β G C m) ≤ finrank K (momSol x G (fun d => if d < nb then K ∙ e else C d) m) := by
  have h0 := Submodule.finrank_map_le (dataOut nb β) (dataPairs x nb e G C m)
  refine h0.trans ?_
  let π : ((J → E) × (Fin nb → K)) →ₗ[K] (J → E) := LinearMap.fst K _ _
  have h1 := finrank_inf_ker_add (dataPairs x nb e G C m) π
  have h4 : dataPairs x nb e G C m ⊓ LinearMap.ker π = ⊥ := by
    rw [eq_bot_iff]
    rintro z ⟨hz, h5⟩
    have h6 : z.1 = 0 := h5
    refine (Submodule.mem_bot K).mpr (Prod.ext h6 (funext fun d => ?_))
    have h7 := hz.2.1 d
    rw [hC d d.isLt] at h7
    have h8 := (Submodule.mem_bot K).mp h7
    rw [h6] at h8
    simp only [Pi.zero_apply, smul_zero, sum_const_zero, zero_add] at h8
    exact (smul_eq_zero.mp h8).resolve_right he
  have h5 : (dataPairs x nb e G C m).map π ≤ momSol x G (fun d => if d < nb then K ∙ e else C d) m := by
    rintro _ ⟨z, hz, rfl⟩
    refine mem_momSol.mpr ⟨hz.1, fun d hd => ?_⟩
    by_cases h6 : d < nb
    · rw [ite_eq_left h6]
      have h7 := hz.2.1 ⟨d, h6⟩
      rw [hC d h6] at h7
      have h8 : ∑ v, x v ^ d • z.1 v = -(z.2 ⟨d, h6⟩ • e) := eq_neg_of_add_eq_zero_left ((Submodule.mem_bot K).mp h7)
      change ∑ v, x v ^ d • z.1 v ∈ _
      rw [h8]
      exact Submodule.neg_mem _ (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self e))
    · rw [ite_eq_right h6]
      exact hz.2.2 d (by omega) hd
  have h6 := Submodule.finrank_mono h5
  rw [h4, finrank_bot, zero_add] at h1
  omega

end Data

section Quotient

variable {K E J : Type} [Field K] [AddCommGroup E] [Module K E] [FiniteDimensional K E] [Fintype J]

theorem finrank_inf_span_add (e : E) (L : Submodule K E) :
    finrank K (L ⊓ K ∙ e : Submodule K E) + finrank K (L.map (K ∙ e).mkQ) = finrank K L := by
  have h1 := finrank_inf_ker_add L (K ∙ e).mkQ
  rwa [Submodule.ker_mkQ] at h1

/-- Moments that are multiples of a vector: we pass to the quotient. -/
theorem finrank_momSol_span_le (x : J → K) (G : J → Submodule K E) (e : E) (k : ℕ) :
    finrank K (momSol x G (fun _ => K ∙ e) k) ≤
      finrank K (momSol x (fun v => (G v).map (K ∙ e).mkQ) (fun _ => ⊥) k) + ∑ v, finrank K (G v ⊓ K ∙ e : Submodule K E) := by
  let f : (J → E) →ₗ[K] (J → E ⧸ (K ∙ e)) := LinearMap.pi fun v => (K ∙ e).mkQ.comp (LinearMap.proj v)
  have h1 := finrank_inf_ker_add (momSol x G (fun _ => K ∙ e) k) f
  have h2 : momSol x G (fun _ => K ∙ e) k ⊓ LinearMap.ker f ≤ ⨅ v, (G v ⊓ K ∙ e).comap (LinearMap.proj v) := by
    rintro u ⟨hu, h3⟩
    rw [Submodule.mem_iInf]
    exact fun v => ⟨(mem_momSol.mp hu).1 v, (Submodule.Quotient.mk_eq_zero _).mp (congrFun (LinearMap.mem_ker.mp h3) v)⟩
  have h3 : (momSol x G (fun _ => K ∙ e) k).map f ≤ momSol x (fun v => (G v).map (K ∙ e).mkQ) (fun _ => ⊥) k := by
    rintro _ ⟨u, hu, rfl⟩
    have h4 := mem_momSol.mp hu
    refine mem_momSol.mpr ⟨fun v => Submodule.mem_map_of_mem (h4.1 v), fun d hd => (Submodule.mem_bot K).mpr ?_⟩
    have h5 := (Submodule.Quotient.mk_eq_zero (K ∙ e)).mpr (h4.2 d hd)
    rw [← h5]
    change ∑ v, x v ^ d • (K ∙ e).mkQ (u v) = (K ∙ e).mkQ (∑ v, x v ^ d • u v)
    rw [map_sum]
    exact sum_congr rfl fun v _ => (map_smul _ _ _).symm
  have h4 := Submodule.finrank_mono h2
  rw [finrank_iInf_comap_proj] at h4
  have h5 := Submodule.finrank_mono h3
  omega

end Quotient

section Values

variable {K V E : Type} [Field K] [Fintype V] [AddCommGroup E] [Module K E] [FiniteDimensional K E]

/-- The points are good for the subspaces `Γ` and the degree `k`: the number of solutions is almost the expected one. -/
def GoodFor {n : ℕ} (x : Fin n × V → K) (Γ : V → Submodule K E) (k : ℕ) (ε : ℝ) : Prop :=
  ∃ L : Submodule K E, (finrank K (momSol x (fun v => Γ v.2) (fun _ => ⊥) k) : ℝ) ≤
    n * ∑ p, (finrank K (L ⊓ Γ p : Submodule K E) : ℝ) - k * finrank K L + ε * n

/-- The largest degree of the subspaces of the kernel of the functional. -/
def zMax (b : ℕ) (β : E →ₗ[K] K) (Γ : V → Submodule K E) : ℤ := maxDeg b Γ fun L => L ≤ LinearMap.ker β

/-- The largest degree of the subspaces that contain the vector. -/
def tMax (b : ℕ) (e : E) (Γ : V → Submodule K E) : ℤ := maxDeg b Γ fun L => e ∈ L

/-- The largest degree for the row of a set of vertices. -/
def gMax (b : ℕ) (e : E) (β : E →ₗ[K] K) (Γ : V → Submodule K E) (S : V → Prop) : ℤ := maxDeg b (twistIf e β S Γ) fun _ => True

/-- The dimension per copy. -/
def fVal (b : ℕ) (e : E) (β : E →ₗ[K] K) (Γ : V → Submodule K E) : ℤ := tMax b e Γ + b - zMax b β Γ

/-- The excess per copy. -/
def psiVal (b r : ℕ) (T : V → V → Prop) (e : E) (β : E →ₗ[K] K) (Γ : V → Submodule K E) : ℤ :=
  ∑ p : V × Bool, (gMax b e β Γ (twinArc T p) - zMax b β Γ) - 2 * r * fVal b e β Γ

theorem finrank_le_inf_ker_add_one (β : E →ₗ[K] K) (L : Submodule K E) : finrank K L ≤ finrank K (L ⊓ LinearMap.ker β : Submodule K E) + 1 := by
  have h1 := finrank_inf_ker_add L β
  have h2 := Submodule.finrank_le (L.map β)
  rw [finrank_self] at h2
  omega

variable {e : E} {β : E →ₗ[K] K} {Γ : V → Submodule K E} {b r : ℕ}

theorem gMax_le (h2 : (2 : K) = 0) (hβ : β e = 0) (hV : Fintype.card V = b + r) (S : V → Prop) : gMax b e β Γ S ≤ zMax b β Γ + r := by
  refine maxDeg_le b _ (L₀ := ⊥) trivial fun L _ => ?_
  have h3 : deg b Γ (L ⊓ LinearMap.ker β) ≤ zMax b β Γ := le_maxDeg b Γ (P := fun L => L ≤ LinearMap.ker β) inf_le_right
  by_cases h4 : L ≤ LinearMap.ker β
  · rw [deg_twistIf_of_le_ker h2 hβ b h4]
    rw [inf_eq_left.mpr h4] at h3
    have : (0 : ℤ) ≤ r := Int.natCast_nonneg r
    linarith
  · have h5 := finrank_le_inf_ker_add_one β L
    have h6 : finrank K (L ⊓ LinearMap.ker β : Submodule K E) < finrank K L :=
      Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left fun h => h4 (inf_eq_left.mp h))
    have h7 : (finrank K L : ℤ) = finrank K (L ⊓ LinearMap.ker β : Submodule K E) + 1 := by omega
    have h8 : ∀ p, (finrank K (L ⊓ twistIf e β S Γ p : Submodule K E) : ℤ) ≤ finrank K (L ⊓ LinearMap.ker β ⊓ Γ p : Submodule K E) + 1 := by
      intro p
      have h9 := finrank_le_inf_ker_add_one β (L ⊓ twistIf e β S Γ p)
      have h10 : L ⊓ twistIf e β S Γ p ⊓ LinearMap.ker β = L ⊓ LinearMap.ker β ⊓ Γ p := by
        rw [inf_right_comm, inf_twistIf_of_le_ker h2 hβ inf_le_right]
      rw [h10] at h9
      omega
    have h9 := sum_le_sum fun p (_ : p ∈ univ) => h8 p
    rw [sum_add_distrib, sum_const, card_univ, hV, nsmul_eq_mul] at h9
    simp only [deg] at h3 ⊢
    rw [h7]
    push_cast at h9
    linarith

theorem twistIf_false (e : E) (β : E →ₗ[K] K) (Γ : V → Submodule K E) : twistIf e β (fun _ => False) Γ = Γ := by
  funext p; exact ite_eq_right fun h => h

theorem tMax_le (h2 : (2 : K) = 0) (hβ : β e = 0) (hV : Fintype.card V = b + r) : tMax b e Γ ≤ zMax b β Γ + r := by
  refine maxDeg_le b _ (P := fun L => e ∈ L) (L₀ := ⊤) Submodule.mem_top fun L _ => ?_
  have h3 := gMax_le (Γ := Γ) h2 hβ hV fun _ => False
  have h4 : deg b (twistIf e β (fun _ => False) Γ) L ≤ gMax b e β Γ fun _ => False := le_maxDeg b _ (P := fun _ => True) trivial
  rw [twistIf_false] at h4
  linarith

theorem zMax_le (b : ℕ) (e : E) (β : E →ₗ[K] K) (Γ : V → Submodule K E) : zMax b β Γ ≤ tMax b e Γ + b := by
  refine maxDeg_le b _ (P := fun L => L ≤ LinearMap.ker β) (L₀ := ⊥) bot_le fun L _ => ?_
  have h1 : deg b Γ (L ⊔ K ∙ e) ≤ tMax b e Γ :=
    le_maxDeg b Γ (P := fun L => e ∈ L) (Submodule.mem_sup_right (Submodule.mem_span_singleton_self e))
  have h2 : finrank K (L ⊔ K ∙ e : Submodule K E) ≤ finrank K L + 1 := by
    have h3 : finrank K (K ∙ e) ≤ 1 := (finrank_span_le_card ({e} : Set E)).trans (by simp)
    exact (Submodule.finrank_add_le_finrank_add_finrank L (K ∙ e)).trans (Nat.add_le_add_left h3 _)
  have h3 : ∑ p, (finrank K (L ⊓ Γ p : Submodule K E) : ℤ) ≤ ∑ p, (finrank K ((L ⊔ K ∙ e) ⊓ Γ p : Submodule K E) : ℤ) :=
    sum_le_sum fun p _ => by
      have h5 : finrank K (L ⊓ Γ p : Submodule K E) ≤ finrank K ((L ⊔ K ∙ e) ⊓ Γ p : Submodule K E) :=
        Submodule.finrank_mono (inf_le_inf_right _ le_sup_left)
      exact_mod_cast h5
  have h4 : (b : ℤ) * finrank K (L ⊔ K ∙ e : Submodule K E) ≤ b * (finrank K L + 1) := by
    refine mul_le_mul_of_nonneg_left ?_ (Int.natCast_nonneg b)
    exact_mod_cast h2
  simp only [deg] at h1 ⊢
  linarith

theorem fVal_nonneg (b : ℕ) (e : E) (β : E →ₗ[K] K) (Γ : V → Submodule K E) : 0 ≤ fVal b e β Γ := by
  have := zMax_le b e β Γ
  unfold fVal; linarith

theorem fVal_le (h2 : (2 : K) = 0) (hβ : β e = 0) (hV : Fintype.card V = b + r) : fVal b e β Γ ≤ Fintype.card V := by
  have := tMax_le (Γ := Γ) h2 hβ hV
  rw [hV]; unfold fVal; push_cast; linarith

theorem psiVal_le (h2 : (2 : K) = 0) (hβ : β e = 0) (hV : Fintype.card V = b + r) (T : V → V → Prop) :
    psiVal b r T e β Γ ≤ 2 * Fintype.card V * r := by
  have h3 : ∑ p : V × Bool, (gMax b e β Γ (twinArc T p) - zMax b β Γ) ≤ ∑ _p : V × Bool, (r : ℤ) :=
    sum_le_sum fun p _ => by linarith [gMax_le (Γ := Γ) h2 hβ hV (twinArc T p)]
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul] at h3
  have h4 : 0 ≤ 2 * (r : ℤ) * fVal b e β Γ := mul_nonneg (by positivity) (fVal_nonneg b e β Γ)
  unfold psiVal
  push_cast at h3
  linarith

end Values

section Asymptotic

variable {K V E : Type} [Field K] [Fintype V] [AddCommGroup E] [Module K E] [FiniteDimensional K E] {n : ℕ} {x : Fin n × V → K}

theorem sum_copies (f : V → ℕ) : ∑ v : Fin n × V, f v.2 = n * ∑ p, f p := by
  rw [Fintype.sum_prod_type]
  change ∑ _i : Fin n, ∑ p, f p = _
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

/-- The lower bound for the solutions with the balanced degree. -/
theorem deg_le_finrank (x : Fin n × V → K) (b : ℕ) (Γ : V → Submodule K E) (L : Submodule K E) :
    (n : ℤ) * deg b Γ L ≤ finrank K (momSol x (fun v => Γ v.2) (fun _ => ⊥) (n * b)) := by
  have h1 := sum_finrank_le_momSol_bot x (fun v : Fin n × V => Γ v.2) (n * b) L
  rw [sum_copies fun p => finrank K (L ⊓ Γ p : Submodule K E)] at h1
  have h2 : ((n * ∑ p, finrank K (L ⊓ Γ p : Submodule K E) : ℕ) : ℤ) ≤
      ((finrank K (momSol x (fun v => Γ v.2) (fun _ => ⊥) (n * b)) + n * b * finrank K L : ℕ) : ℤ) := by exact_mod_cast h1
  push_cast at h2
  rw [deg, mul_sub]
  linarith

theorem GoodFor.exists_deg {Γ : V → Submodule K E} {b : ℕ} {ε : ℝ} (h : GoodFor x Γ (n * b) ε) :
    ∃ L : Submodule K E, (finrank K (momSol x (fun v => Γ v.2) (fun _ => ⊥) (n * b)) : ℝ) ≤ n * (deg b Γ L : ℝ) + ε * n := by
  obtain ⟨L, hL⟩ := h
  refine ⟨L, hL.trans (le_of_eq ?_)⟩
  rw [deg]; push_cast; ring

/-- The solutions in the kernel of the functional. -/
theorem finrank_ker_le {β : E →ₗ[K] K} {Γ : V → Submodule K E} {b : ℕ} {ε : ℝ} (h : GoodFor x (fun p => Γ p ⊓ LinearMap.ker β) (n * b) ε) :
    (finrank K (momSol x (fun v => Γ v.2 ⊓ LinearMap.ker β) (fun _ => ⊥) (n * b)) : ℝ) ≤ n * (zMax b β Γ : ℝ) + ε * n := by
  obtain ⟨L, hL⟩ := h.exists_deg
  have h1 : deg b (fun p => Γ p ⊓ LinearMap.ker β) L ≤ deg b Γ (L ⊓ LinearMap.ker β) := by
    have h2 : ∀ p, (finrank K (L ⊓ (Γ p ⊓ LinearMap.ker β) : Submodule K E) : ℤ) = finrank K (L ⊓ LinearMap.ker β ⊓ Γ p : Submodule K E) :=
      fun p => by rw [inf_comm (Γ p), inf_assoc]
    have h3 : (b : ℤ) * finrank K (L ⊓ LinearMap.ker β : Submodule K E) ≤ b * finrank K L :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast Submodule.finrank_mono inf_le_left) (Int.natCast_nonneg b)
    rw [deg, deg, sum_congr rfl fun p _ => h2 p]
    linarith
  have h2 : deg b Γ (L ⊓ LinearMap.ker β) ≤ zMax b β Γ := le_maxDeg b Γ (P := fun L => L ≤ LinearMap.ker β) inf_le_right
  have h3 : ((deg b (fun p => Γ p ⊓ LinearMap.ker β) L : ℤ) : ℝ) ≤ zMax b β Γ := by exact_mod_cast h1.trans h2
  have h4 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) n)
  linarith

theorem le_finrank_ker (x : Fin n × V → K) (b : ℕ) (β : E →ₗ[K] K) (Γ : V → Submodule K E) :
    (n : ℤ) * zMax b β Γ ≤ finrank K (momSol x (fun v => Γ v.2 ⊓ LinearMap.ker β) (fun _ => ⊥) (n * b)) := by
  obtain ⟨L, hL, h1⟩ := exists_maxDeg b Γ (P := fun L => L ≤ LinearMap.ker β) (L₀ := ⊥) bot_le
  have h2 := deg_le_finrank x b (fun p => Γ p ⊓ LinearMap.ker β) L
  have h3 : deg b (fun p => Γ p ⊓ LinearMap.ker β) L = deg b Γ L :=
    deg_congr b fun p => by rw [inf_comm (Γ p), ← inf_assoc, inf_eq_left.mpr hL]
  rw [h3, h1] at h2
  exact h2

/-- The solutions for a row. -/
theorem finrank_row_le {e : E} {β : E →ₗ[K] K} {Γ : V → Submodule K E} {b : ℕ} {S : V → Prop} {ε : ℝ}
    (h : GoodFor x (twistIf e β S Γ) (n * b) ε) :
    (finrank K (momSol x (fun v => twistIf e β S Γ v.2) (fun _ => ⊥) (n * b)) : ℝ) ≤ n * (gMax b e β Γ S : ℝ) + ε * n := by
  obtain ⟨L, hL⟩ := h.exists_deg
  have h2 : deg b (twistIf e β S Γ) L ≤ gMax b e β Γ S := le_maxDeg b _ (P := fun _ => True) trivial
  have h3 : ((deg b (twistIf e β S Γ) L : ℤ) : ℝ) ≤ gMax b e β Γ S := by exact_mod_cast h2
  have h4 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) n)
  linarith

theorem le_finrank_row (x : Fin n × V → K) (b : ℕ) (e : E) (β : E →ₗ[K] K) (Γ : V → Submodule K E) (S : V → Prop) :
    (n : ℤ) * gMax b e β Γ S ≤ finrank K (momSol x (fun v => twistIf e β S Γ v.2) (fun _ => ⊥) (n * b)) := by
  obtain ⟨L, _, h1⟩ := exists_maxDeg b (twistIf e β S Γ) (P := fun _ => True) (L₀ := ⊥) trivial
  have h2 := deg_le_finrank x b (twistIf e β S Γ) L
  rw [h1] at h2
  exact h2

/-- The solutions modulo the vector `e`: the lower bound. -/
theorem le_finrank_span (x : Fin n × V → K) {b : ℕ} {e : E} (he : e ≠ 0) (Γ : V → Submodule K E) :
    (n : ℤ) * (tMax b e Γ + b) ≤ finrank K (momSol x (fun v => Γ v.2) (fun _ => K ∙ e) (n * b)) := by
  obtain ⟨L, hL, h1⟩ := exists_maxDeg b Γ (P := fun L => e ∈ L) (L₀ := ⊤) Submodule.mem_top
  have h2 := sum_finrank_le_momSol x (fun v : Fin n × V => Γ v.2) (fun _ => K ∙ e) (n * b) L
  have h3 : finrank K (momSol x (fun v : Fin n × V => L ⊓ Γ v.2) (fun _ => K ∙ e) (n * b)) ≤
      finrank K (momSol x (fun v : Fin n × V => Γ v.2) (fun _ => K ∙ e) (n * b)) :=
    Submodule.finrank_mono (momSol_mono x (fun _ => inf_le_right) le_rfl fun _ _ => le_rfl)
  have h4 : finrank K (L ⊓ K ∙ e : Submodule K E) = 1 := by
    rw [inf_eq_right.mpr ((Submodule.span_singleton_le_iff_mem _ _).mpr hL), finrank_span_singleton he]
  have h5 : 1 ≤ finrank K L := by rw [← h4]; exact Submodule.finrank_mono inf_le_left
  rw [sum_copies fun p => finrank K (L ⊓ Γ p : Submodule K E), h4, sum_const, card_range, smul_eq_mul] at h2
  have h6 : ((n * ∑ p, finrank K (L ⊓ Γ p : Submodule K E) : ℕ) : ℤ) ≤
      ((finrank K (momSol x (fun v => Γ v.2) (fun _ => K ∙ e) (n * b)) + n * b * (finrank K L - 1) : ℕ) : ℤ) := by
    exact_mod_cast h2.trans (Nat.add_le_add_right h3 _)
  push_cast [Nat.cast_sub h5] at h6
  change deg b Γ L = tMax b e Γ at h1
  rw [← h1, deg]
  linarith

/-- The solutions modulo the vector `e`: the upper bound, for every degree. -/
theorem finrank_span_le {e : E} (he : e ≠ 0) {Γ : V → Submodule K E} {k : ℕ} {ε : ℝ}
    (h : GoodFor x (fun p => (Γ p).map (K ∙ e).mkQ) k ε) :
    ∃ L : Submodule K E, e ∈ L ∧ (finrank K (momSol x (fun v => Γ v.2) (fun _ => K ∙ e) k) : ℝ) ≤
      n * ∑ p, (finrank K (L ⊓ Γ p : Submodule K E) : ℝ) - k * (finrank K L - 1) + ε * n := by
  obtain ⟨M, hM⟩ := h
  have hspan : K ∙ e ≤ M.comap (K ∙ e).mkQ := by
    intro y hy
    have h0 : (K ∙ e).mkQ y = 0 := (Submodule.Quotient.mk_eq_zero _).mpr hy
    rw [Submodule.mem_comap, h0]
    exact Submodule.zero_mem _
  have heM : e ∈ M.comap (K ∙ e).mkQ := hspan (Submodule.mem_span_singleton_self e)
  refine ⟨M.comap (K ∙ e).mkQ, heM, ?_⟩
  have h1 := finrank_momSol_span_le x (fun v : Fin n × V => Γ v.2) e k
  rw [sum_copies fun p => finrank K (Γ p ⊓ K ∙ e : Submodule K E)] at h1
  have h2 : (finrank K (M.comap (K ∙ e).mkQ) : ℝ) = finrank K M + 1 := by
    have h3 := finrank_inf_span_add e (M.comap (K ∙ e).mkQ)
    rw [Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective _), inf_eq_right.mpr hspan, finrank_span_singleton he] at h3
    exact_mod_cast (by omega : finrank K (M.comap (K ∙ e).mkQ) = finrank K M + 1)
  have h3 : ∀ p, finrank K (M.comap (K ∙ e).mkQ ⊓ Γ p : Submodule K E) =
      finrank K (M ⊓ (Γ p).map (K ∙ e).mkQ : Submodule K (E ⧸ K ∙ e)) + finrank K (Γ p ⊓ K ∙ e : Submodule K E) := by
    intro p
    have h4 := finrank_inf_span_add e (M.comap (K ∙ e).mkQ ⊓ Γ p)
    have h5 : M.comap (K ∙ e).mkQ ⊓ Γ p ⊓ K ∙ e = Γ p ⊓ K ∙ e := by
      rw [inf_assoc]; exact inf_eq_right.mpr (inf_le_right.trans hspan)
    have h6 : (M.comap (K ∙ e).mkQ ⊓ Γ p).map (K ∙ e).mkQ = M ⊓ (Γ p).map (K ∙ e).mkQ := by
      rw [inf_comm, ← Submodule.map_inf_eq_map_inf_comap, inf_comm]
    rw [h5, h6] at h4
    omega
  have h4 : ∑ p, (finrank K (M.comap (K ∙ e).mkQ ⊓ Γ p : Submodule K E) : ℝ) =
      ∑ p, (finrank K (M ⊓ (Γ p).map (K ∙ e).mkQ : Submodule K (E ⧸ K ∙ e)) : ℝ) + ∑ p, (finrank K (Γ p ⊓ K ∙ e : Submodule K E) : ℝ) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun p _ => by rw [h3 p]; push_cast; rfl
  have h5 : (finrank K (momSol x (fun v => Γ v.2) (fun _ => K ∙ e) k) : ℝ) ≤
      finrank K (momSol x (fun v : Fin n × V => (Γ v.2).map (K ∙ e).mkQ) (fun _ => ⊥) k) + n * ∑ p, (finrank K (Γ p ⊓ K ∙ e : Submodule K E) : ℝ) := by
    exact_mod_cast h1
  rw [h4, h2]
  linarith

end Asymptotic

section Excess

variable {K V E : Type} [Field K] [Fintype V] [AddCommGroup E] [Module K E] [FiniteDimensional K E] {n : ℕ} {x : Fin n × V → K}

/-- **The excess of the subspace for constant data.** -/
theorem excess_dataSpace_le (h2 : (2 : K) = 0) {e : E} {β : E →ₗ[K] K} {Γ : V → Submodule K E} (he : e ≠ 0) (hβ : β e = 0) {b r : ℕ} (T : V → V → Prop)
    {κ ε : ℝ} (hκ : 0 ≤ κ) (hrow : ∀ p : V × Bool, GoodFor x (twistIf e β (twinArc T p) Γ) (n * b) ε)
    (hker : GoodFor x (fun p => Γ p ⊓ LinearMap.ker β) (n * b) ε) :
    ∑ p : V × Bool, (finrank K (dataSpace x (n * b) e β (fun v => Γ v.2) (fun _ => ⊥) (n * b) ⊓
        LinearMap.ker (localMap x (n * b) (fun p (s : Fin n × V) => twinArc T p s.2) p) : Submodule K (Fin (n * b) ⊕ (Fin n × V) → K)) : ℝ) -
        (2 * r + κ) * finrank K (dataSpace x (n * b) e β (fun v => Γ v.2) (fun _ => ⊥) (n * b)) ≤
      n * ((psiVal b r T e β Γ : ℝ) - κ * fVal b e β Γ) + (2 * Fintype.card V + 2 * r + κ) * (ε * n) := by
  set D := dataSpace x (n * b) e β (fun v => Γ v.2) (fun _ => ⊥) (n * b) with hD
  set k : ℝ := (finrank K (momSol x (fun v => Γ v.2 ⊓ LinearMap.ker β) (fun _ => ⊥) (n * b)) : ℝ) with hk
  have h3 : k ≤ n * (zMax b β Γ : ℝ) + ε * n := finrank_ker_le hker
  have h4 : (n : ℝ) * zMax b β Γ ≤ k := by rw [hk]; exact_mod_cast le_finrank_ker x b β Γ
  have h5 : ∀ p : V × Bool, (finrank K (D ⊓ LinearMap.ker (localMap x (n * b) (fun p (s : Fin n × V) => twinArc T p s.2) p) :
      Submodule K (Fin (n * b) ⊕ (Fin n × V) → K)) : ℝ) ≤ n * ((gMax b e β Γ (twinArc T p) : ℝ) - zMax b β Γ) + ε * n := by
    intro p
    have h6 : (finrank K (D ⊓ LinearMap.ker (localMap x (n * b) (fun p (s : Fin n × V) => twinArc T p s.2) p) :
        Submodule K (Fin (n * b) ⊕ (Fin n × V) → K)) : ℝ) + k ≤
          finrank K (momSol x (fun v => twistIf e β (twinArc T p) Γ v.2) (fun _ => ⊥) (n * b)) := by
      have h8 : finrank K (dataSpace x (n * b) e β (fun v => Γ v.2) (fun _ => ⊥) (n * b) ⊓
          LinearMap.ker (localMap x (n * b) (fun p (s : Fin n × V) => twinArc T p s.2) p) : Submodule K (Fin (n * b) ⊕ (Fin n × V) → K)) +
          finrank K (momSol x (fun v => Γ v.2 ⊓ LinearMap.ker β) (fun _ => ⊥) (n * b)) ≤
            finrank K (momSol x (fun v => twistIf e β (twinArc T p) Γ v.2) (fun _ => ⊥) (n * b)) :=
        finrank_data_inf_ker_add_le (x := x) (nb := n * b) (G := fun v : Fin n × V => Γ v.2) h2 hβ (fun p (s : Fin n × V) => twinArc T p s.2) p
      rw [hD, hk]; exact_mod_cast h8
    have h7 := finrank_row_le (hrow p)
    rw [mul_sub]; linarith
  have h6 : (n : ℝ) * fVal b e β Γ - ε * n ≤ finrank K D := by
    have h7 : (finrank K D : ℝ) + k = finrank K (momSol x (fun v => Γ v.2) (fun _ => K ∙ e) (n * b)) := by
      rw [hD, hk]
      exact_mod_cast finrank_dataSpace_add (x := x) (nb := n * b) (G := fun v : Fin n × V => Γ v.2) (β := β) he
    have h8 : (n : ℝ) * (tMax b e Γ + b) ≤ finrank K (momSol x (fun v => Γ v.2) (fun _ => K ∙ e) (n * b)) := by
      exact_mod_cast le_finrank_span x (b := b) he Γ
    unfold fVal
    push_cast
    have h9 : (n : ℝ) * (tMax b e Γ + b - zMax b β Γ) = n * (tMax b e Γ + b) - n * zMax b β Γ := by ring
    rw [h9]; linarith
  have h7 := sum_le_sum fun p (_ : p ∈ univ) => h5 p
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul, ← mul_sum] at h7
  have h8 : (0 : ℝ) ≤ 2 * r + κ := by positivity
  have h9 := mul_le_mul_of_nonneg_left h6 h8
  have h10 : (psiVal b r T e β Γ : ℝ) = ∑ p : V × Bool, ((gMax b e β Γ (twinArc T p) : ℝ) - zMax b β Γ) - 2 * r * fVal b e β Γ := by
    unfold psiVal; push_cast; rfl
  rw [h10]
  push_cast at h7
  linarith

end Excess

section WordData

variable {K V P : Type} [Field K] [Fintype V] [Fintype P]

/-- The vector for a word of length `l`. -/
def wordVec (t : ℕ → K) (l a : ℕ) : (Fin l → K) × (Fin (a + 1) → K) := (0, fun d => t l ^ (d : ℕ))

/-- The functional for a word of length `l`. -/
def wordFun (K : Type) [Field K] (l a : ℕ) : (Fin l → K) × (Fin (a + 1) → K) →ₗ[K] K :=
  (∑ j, LinearMap.proj (R := K) (φ := fun _ : Fin l => K) j).comp (LinearMap.fst K _ _)

theorem wordFun_apply {l a : ℕ} (z : (Fin l → K) × (Fin (a + 1) → K)) : wordFun K l a z = ∑ j, z.1 j := by
  change (∑ j, LinearMap.proj (R := K) (φ := fun _ : Fin l => K) j) z.1 = _
  rw [LinearMap.sum_apply]; rfl

theorem wordVec_ne_zero (t : ℕ → K) (l a : ℕ) : wordVec t l a ≠ 0 := fun h => by
  have h1 := congrFun (congrArg Prod.snd h) 0
  change t l ^ 0 = 0 at h1
  rw [pow_zero] at h1
  exact one_ne_zero h1

theorem wordFun_wordVec (t : ℕ → K) (l a : ℕ) : wordFun K l a (wordVec t l a) = 0 := by
  rw [wordFun_apply]; exact sum_eq_zero fun _ _ => rfl

/-- The subspace of a vertex for a word. -/
def wordSub (F : P → V → Prop) (t : ℕ → K) (a : ℕ) {l : ℕ} (w : Fin l → P) (p : V) : Submodule K ((Fin l → K) × (Fin (a + 1) → K)) where
  carrier := {z | ∀ d : Fin (a + 1), ∑ j : Fin l, t j ^ (d : ℕ) * z.1 j = t l ^ (d : ℕ) * ∑ j, z.1 j ∧
    z.2 d = ∑ j : Fin l, if F (w j) p then t j ^ (d : ℕ) * z.1 j else 0}
  zero_mem' := fun d => ⟨by simp, by simp⟩
  add_mem' := by
    intro z z' h h' d
    have e1 : ∀ j, (z + z').1 j = z.1 j + z'.1 j := fun _ => rfl
    have e2 : (z + z').2 d = z.2 d + z'.2 d := rfl
    simp only [e1, e2, mul_add, sum_add_distrib, (h d).1, (h' d).1, (h d).2, (h' d).2, true_and]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  smul_mem' := by
    intro c z h d
    have e1 : ∀ j, (c • z).1 j = c * z.1 j := fun _ => rfl
    have e2 : (c • z).2 d = c * z.2 d := rfl
    constructor
    · have h1 := (h d).1
      calc _ = c * ∑ j : Fin l, t j ^ (d : ℕ) * z.1 j := by rw [mul_sum]; exact sum_congr rfl fun j _ => by rw [e1]; ring
        _ = c * (t l ^ (d : ℕ) * ∑ j, z.1 j) := by rw [h1]
        _ = _ := by simp only [e1]; rw [← mul_sum]; ring
    · rw [e2, (h d).2, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [e1]; split_ifs
      · ring
      · rw [mul_zero]

/-- **The vectors at the next number come from constant data.** -/
theorem valSpace_eq_dataSpace (h2 : (2 : K) = 0) {n : ℕ} (x : Fin n × V → K) (nb : ℕ) (F : P → V → Prop) (t : ℕ → K) (a : ℕ) {l : ℕ} (w : Fin l → P) :
    valSpace t (fun p => codeDual x nb ⊓ LinearMap.ker (localMap x nb (fun p (s : Fin n × V) => F p s.2) p)) (a + 1) w =
      dataSpace x nb (wordVec t l a) (wordFun K l a) (fun v => wordSub F t a w v.2) (fun _ => ⊥) nb := by
  have hneg : ∀ c : K, -c = c := fun c => by
    have h : c + c = 0 := by rw [← two_mul, h2, zero_mul]
    exact neg_eq_of_add_eq_zero_left h
  ext g
  rw [mem_valSpace]
  constructor
  · rintro ⟨u, hu, h⟩
    have h1 : ∀ d < a + 1, ∀ i, ∑ j : Fin l, t j ^ d * u j i = t l ^ d * g i := by
      intro d hd i
      have h3 := congrFun (h d hd) i
      rw [Finset.sum_apply] at h3
      exact h3
    have h0 : ∀ i, ∑ j : Fin l, u j i = g i := by
      intro i
      have h3 := h1 0 (by omega) i
      rw [pow_zero, one_mul] at h3
      rw [← h3]; exact sum_congr rfl fun j _ => by rw [pow_zero, one_mul]
    have hd : ∀ (j : Fin l) (d' : Fin nb), ∑ v, x v ^ (d' : ℕ) * u j (Sum.inr v) = 0 := fun j => mem_codeDual.mp (hu j).1
    have hl : ∀ (j : Fin l) (d' : Fin nb), ∑ v, (if F (w j) v.2 then x v ^ (d' : ℕ) else 0) * u j (Sum.inr v) = u j (Sum.inl d') := by
      intro j d'
      have h3 := congrFun (LinearMap.mem_ker.mp (hu j).2) d'
      rw [localMap_apply] at h3
      rw [eq_neg_of_add_eq_zero_right h3, hneg]
    refine ⟨(fun v => (fun j => u j (Sum.inr v), fun d => ∑ j, if F (w j) v.2 then t j ^ (d : ℕ) * u j (Sum.inr v) else 0), fun d' => g (Sum.inl d')),
      ⟨fun v d => ⟨?_, rfl⟩, fun d' => (Submodule.mem_bot K).mpr (Prod.ext (funext fun j => ?_) (funext fun d => ?_)),
        fun d h3 h4 => absurd h4 (by omega)⟩, funext fun i => ?_⟩
    · change ∑ j : Fin l, t j ^ (d : ℕ) * u j (Sum.inr v) = t l ^ (d : ℕ) * ∑ j, u j (Sum.inr v)
      rw [h1 d d.isLt, h0]
    · rw [Prod.fst_add, Prod.fst_sum, Pi.add_apply, Finset.sum_apply]
      change ∑ v, x v ^ (d' : ℕ) * u j (Sum.inr v) + g (Sum.inl d') * 0 = 0
      rw [hd j d', mul_zero, add_zero]
    · rw [Prod.snd_add, Prod.snd_sum, Pi.add_apply, Finset.sum_apply]
      change ∑ v, x v ^ (d' : ℕ) * (∑ j, if F (w j) v.2 then t j ^ (d : ℕ) * u j (Sum.inr v) else 0) + g (Sum.inl d') * t l ^ (d : ℕ) = 0
      have h3 : ∑ v, x v ^ (d' : ℕ) * (∑ j, if F (w j) v.2 then t j ^ (d : ℕ) * u j (Sum.inr v) else 0) = t l ^ (d : ℕ) * g (Sum.inl d') := by
        rw [← h1 d d.isLt, sum_congr rfl fun v _ => mul_sum _ _ _, sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [← hl j d', mul_sum]
        refine sum_congr rfl fun v _ => ?_
        split_ifs <;> ring
      rw [h3, mul_comm (g _), ← two_mul, h2, zero_mul]
    · rcases i with d' | v
      · rfl
      · rw [dataOut_inr, wordFun_apply]; exact h0 _
  · rintro ⟨z, hz, rfl⟩
    have hm : ∀ d' : Fin nb, ∑ v, x v ^ (d' : ℕ) • z.1 v + z.2 d' • wordVec t l a = 0 := fun d' => (Submodule.mem_bot K).mp (hz.2.1 d')
    have hm1 : ∀ (d' : Fin nb) (j : Fin l), ∑ v, x v ^ (d' : ℕ) * (z.1 v).1 j = 0 := by
      intro d' j
      have h3 := congrFun (congrArg Prod.fst (hm d')) j
      rw [Prod.fst_add, Prod.fst_sum, Pi.add_apply, Finset.sum_apply] at h3
      change ∑ v, x v ^ (d' : ℕ) * (z.1 v).1 j + z.2 d' * 0 = 0 at h3
      rwa [mul_zero, add_zero] at h3
    have hm2 : ∀ (d' : Fin nb) (d : Fin (a + 1)), ∑ v, x v ^ (d' : ℕ) * (z.1 v).2 d = z.2 d' * t l ^ (d : ℕ) := by
      intro d' d
      have h3 := congrFun (congrArg Prod.snd (hm d')) d
      rw [Prod.snd_add, Prod.snd_sum, Pi.add_apply, Finset.sum_apply] at h3
      change ∑ v, x v ^ (d' : ℕ) * (z.1 v).2 d + z.2 d' * t l ^ (d : ℕ) = 0 at h3
      rw [eq_neg_of_add_eq_zero_left h3, hneg]
    refine ⟨fun j => Sum.elim (fun d' => ∑ v, (if F (w j) v.2 then x v ^ (d' : ℕ) else 0) * (z.1 v).1 j) fun v => (z.1 v).1 j,
      fun j => ⟨mem_codeDual.mpr fun d' => hm1 d' j, LinearMap.mem_ker.mpr (funext fun d' => ?_)⟩, fun d hd => funext fun i => ?_⟩
    · rw [localMap_apply]
      simp only [Sum.elim_inl, Sum.elim_inr]
      rw [← two_mul, h2, zero_mul]; rfl
    · rw [Finset.sum_apply]
      rcases i with d' | v
      · change ∑ j : Fin l, t j ^ d * ∑ v, (if F (w j) v.2 then x v ^ (d' : ℕ) else 0) * (z.1 v).1 j = t l ^ d * z.2 d'
        rw [mul_comm, ← hm2 d' ⟨d, hd⟩, sum_congr rfl fun j _ => mul_sum _ _ _, sum_comm]
        refine sum_congr rfl fun v _ => ?_
        rw [(hz.1 v ⟨d, hd⟩).2, mul_sum]
        refine sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
      · change ∑ j : Fin l, t j ^ d * (z.1 v).1 j = t l ^ d * wordFun K l a (z.1 v)
        rw [wordFun_apply]
        exact (hz.1 v ⟨d, hd⟩).1

end WordData

section Family

theorem family_arith {N n b r l δ η : ℝ} (hn : 0 < n) (hr : 0 ≤ r) (hNbr : N = b + r) (hN : 0 < N) (hδdef : δ = η / (8 * N ^ 2))
    (hη : 0 < η) (hl : 0 < l) (hlu : 8 * N ^ 2 / (δ * η) ≤ l) :
    N * 2 * ((n * b + n * (b + r)) * (l + (δ * l) ^ 2) / (2 * (δ * l))) ≤ η / 2 * n * l := by
  have hδ : 0 < δ := by rw [hδdef]; positivity
  have h1 : n * b + n * (b + r) ≤ 2 * N * n := by rw [hNbr]; nlinarith [mul_nonneg hn.le hr]
  have h2 : N * 2 * ((n * b + n * (b + r)) * (l + (δ * l) ^ 2) / (2 * (δ * l))) = N * (n * b + n * (b + r)) * (1 / δ + δ * l) := by
    field_simp
  have h3 : 0 ≤ 1 / δ + δ * l := by positivity
  rw [h2]
  have h4 : N * (n * b + n * (b + r)) * (1 / δ + δ * l) ≤ N * (2 * N * n) * (1 / δ + δ * l) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hN.le) h3
  refine h4.trans ?_
  have h5 : 2 * N ^ 2 * δ = η / 4 := by rw [hδdef]; field_simp; ring
  have h6 : 2 * N ^ 2 * (1 / δ) ≤ η / 4 * l := by
    rw [div_le_iff₀ (by positivity)] at hlu
    rw [mul_one_div, div_le_iff₀ hδ]
    linarith
  calc N * (2 * N * n) * (1 / δ + δ * l) = n * (2 * N ^ 2 * (1 / δ)) + 2 * N ^ 2 * δ * (n * l) := by ring
    _ ≤ n * (η / 4 * l) + η / 4 * (n * l) := by
      rw [h5]; exact add_le_add (mul_le_mul_of_nonneg_left h6 hn.le) le_rfl
    _ = _ := by ring

/-- **For constant data with small excess all subspaces have a small excess.** Finitely many systems of subspaces, which do not depend on the
number of the copies, decide it: if the points are good for them, then the bound holds for every subspace of the dual space. -/
theorem exists_family {K V : Type} [Field K] [Infinite K] [Fintype V] [Nonempty V] (h2 : (2 : K) = 0) {b r : ℕ} (hV : Fintype.card V = b + r)
    (hb : 1 ≤ b) (T : V → V → Prop) {q κ₁ : ℕ} (hq : 1 ≤ q) (hκ₁ : κ₁ ≤ 1) {m₀ : ℝ} (hm₀ : 0 ≤ m₀)
    (hall : ∀ (E : Type) [AddCommGroup E] [Module K E] [FiniteDimensional K E] (e : E) (β : E →ₗ[K] K) (Γ : V → Submodule K E), e ≠ 0 → β e = 0 →
      (psiVal b r T e β Γ : ℝ) - κ₁ / q * fVal b e β Γ ≤ m₀) {η : ℝ} (hη : 0 < η) :
    ∃ (ι : Type) (_ : Fintype ι) (S : ι → SubspaceSystem K V) (ε : ℝ), 0 < ε ∧ ∀ n : ℕ, 0 < n → ∀ x : Fin n × V → K, Function.Injective x →
      (∀ i, GoodFor x (S i).Γ (n * b) ε) → ∀ W ≤ codeDual x (n * b),
        ∑ p : V × Bool, (finrank K (W ⊓ LinearMap.ker (localMap x (n * b) (fun p (s : Fin n × V) => twinArc T p s.2) p) :
          Submodule K (Fin (n * b) ⊕ (Fin n × V) → K)) : ℝ) - (2 * r + κ₁ / q) * finrank K W ≤ (m₀ + η) * n := by
  set N : ℝ := (Fintype.card V : ℝ) with hNdef
  have hN : 0 < N := by rw [hNdef]; exact_mod_cast Fintype.card_pos
  have hNbr : N = b + r := by rw [hNdef, hV]; push_cast; ring
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hb' : (1 : ℝ) ≤ b := by exact_mod_cast hb
  set κ : ℝ := κ₁ / q with hκdef
  have hκ0 : 0 ≤ κ := by positivity
  have hκ1 : κ ≤ 1 := by
    rw [hκdef, div_le_one hq']
    exact_mod_cast hκ₁.trans hq
  set a₀ : ℝ := 2 * r + κ with ha₀def
  have ha₀0 : 0 ≤ a₀ := by positivity
  have ha₀N : a₀ ≤ 2 * N := by rw [ha₀def, hNbr]; linarith
  -- the parameters
  set δ : ℝ := η / (8 * N ^ 2) with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨u₀, hu₀⟩ := exists_nat_ge (8 * N ^ 2 / (δ * η))
  let u : ℕ := u₀ + 1
  let l : ℕ := 2 * Fintype.card V * q * u
  let k : ℕ := (2 * r * q + κ₁) * u
  have hl : (l : ℝ) = 2 * N * q * u := by push_cast [l]; rfl
  have hk : (k : ℝ) = (2 * r * q + κ₁) * u := by push_cast [k]; rfl
  have hu : (0 : ℝ) < u := by push_cast [u]; positivity
  have hlpos : (0 : ℝ) < l := by rw [hl]; positivity
  have hlu : (u₀ : ℝ) ≤ l := by
    have h3 : u₀ ≤ l := by
      have h4 : 1 ≤ 2 * Fintype.card V * q := by
        have : 1 ≤ Fintype.card V := Fintype.card_pos
        exact Nat.one_le_iff_ne_zero.mpr (by positivity)
      calc u₀ ≤ 1 * u := by omega
        _ ≤ l := Nat.mul_le_mul_right _ h4
    exact_mod_cast h3
  have hbal : a₀ * l = Fintype.card (V × Bool) * k := by
    rw [Fintype.card_prod, Fintype.card_bool, hl, hk, ha₀def, hκdef]
    push_cast
    rw [← hNdef]
    field_simp
  obtain ⟨t⟩ : Nonempty (ℕ ↪ K) := ⟨Infinite.natEmbedding K⟩
  -- the systems
  let ι₀ : Type := Σ l' : Fin l, (Fin l' → V × Bool) × Fin k
  let S : ι₀ × Option (V × Bool) → SubspaceSystem K V := fun i =>
    { E := (Fin i.1.1 → K) × (Fin ((i.1.2.2 : ℕ) + 1) → K)
      Γ := match i.2 with
        | none => fun p => wordSub (twinArc T) t (i.1.2.2 : ℕ) i.1.2.1 p ⊓ LinearMap.ker (wordFun K i.1.1 i.1.2.2)
        | some p => twistIf (wordVec t i.1.1 i.1.2.2) (wordFun K i.1.1 i.1.2.2) (twinArc T p) (wordSub (twinArc T) t (i.1.2.2 : ℕ) i.1.2.1) }
  set ε : ℝ := η / (2 * (4 * N + 1)) with hεdef
  have hε : 0 < ε := by positivity
  refine ⟨ι₀ × Option (V × Bool), inferInstance, S, ε, hε, fun n hn x hx hgood W hW => ?_⟩
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let F : V × Bool → (Fin n × V) → Prop := fun p s => twinArc T p s.2
  let G : V × Bool → Submodule K (Fin (n * b) ⊕ (Fin n × V) → K) := fun p => codeDual x (n * b) ⊓ LinearMap.ker (localMap x (n * b) F p)
  have hcard : Fintype.card (Fin n × V) = n * (b + r) := by rw [Fintype.card_prod, Fintype.card_fin, hV]
  have hdim : finrank K (codeDual x (n * b)) = n * (b + r) := by
    rw [finrank_codeDual hx (by rw [hcard]; exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)), hcard]
  have hamb : finrank K (Fin (n * b) ⊕ (Fin n × V) → K) = n * b + n * (b + r) := by
    rw [finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin, hcard]
  have hGdim : ∀ p, finrank K (G p) = n * r := by
    intro p
    have h3 := finrank_inf_ker_add (codeDual x (n * b)) (localMap x (n * b) F p)
    have h4 : (codeDual x (n * b)).map (localMap x (n * b) F p) = ⊤ := by
      rw [eq_top_iff]
      intro A _
      refine ⟨Sum.elim A 0, mem_codeDual.mpr fun d => sum_eq_zero fun v _ => by rw [Sum.elim_inr, Pi.zero_apply, mul_zero], funext fun d => ?_⟩
      rw [localMap_apply, Sum.elim_inl, sum_eq_zero fun v _ => by rw [Sum.elim_inr, Pi.zero_apply, mul_zero], add_zero]
    rw [h4, finrank_top, finrank_fintype_fun_eq_card, Fintype.card_fin, hdim, Nat.mul_add] at h3
    change finrank K (codeDual x (n * b) ⊓ LinearMap.ker (localMap x (n * b) F p) : Submodule K (Fin (n * b) ⊕ (Fin n × V) → K)) = n * r
    omega
  -- the spaces of the vectors at the next number
  have hval : ∀ l' < l, ∀ w : Fin l' → V × Bool, ∀ k' ≤ k, excess G a₀ (valSpace t G k' w) ≤ (m₀ + η / 2) * n := by
    intro l' hl' w k' hk'
    rcases k' with _ | a
    · have h3 : ∀ p, (finrank K (⊤ ⊓ G p : Submodule K (Fin (n * b) ⊕ (Fin n × V) → K)) : ℝ) = n * r := fun p => by
        rw [top_inf_eq, hGdim p]; push_cast; ring
      rw [excess, valSpace_zero, finrank_top, sum_congr rfl fun p _ => h3 p, sum_const, card_univ, Fintype.card_prod, Fintype.card_bool, hamb,
        nsmul_eq_mul]
      push_cast
      rw [← hNdef]
      have h4 : (0 : ℝ) ≤ (m₀ + η / 2) * n := by positivity
      have h5 : N * 2 * (n * r) ≤ a₀ * (n * b + n * (b + r)) := by
        rw [hNbr, ha₀def]
        have h6 : (0 : ℝ) ≤ κ * (n * b + n * (b + r)) := by positivity
        have h7 : (0 : ℝ) ≤ r * (n * b) := by positivity
        nlinarith
      linarith
    · let i : ι₀ := ⟨⟨l', hl'⟩, w, ⟨a, hk'⟩⟩
      have h3 : valSpace t G (a + 1) w = dataSpace x (n * b) (wordVec t l' a) (wordFun K l' a) (fun v => wordSub (twinArc T) t a w v.2) (fun _ => ⊥) (n * b) :=
        valSpace_eq_dataSpace h2 x (n * b) (twinArc T) t a w
      have h4 : ∀ p : V × Bool, GoodFor x (twistIf (wordVec t l' a) (wordFun K l' a) (twinArc T p) (wordSub (twinArc T) t a w)) (n * b) ε :=
        fun p => hgood (i, some p)
      have h5 : GoodFor x (fun p => wordSub (twinArc T) t a w p ⊓ LinearMap.ker (wordFun K l' a)) (n * b) ε := hgood (i, none)
      have h6 := excess_dataSpace_le (r := r) h2 (wordVec_ne_zero t l' a) (wordFun_wordVec t l' a) T hκ0 h4 h5
      have h7 := hall _ (wordVec t l' a) (wordFun K l' a) (wordSub (twinArc T) t a w) (wordVec_ne_zero t l' a) (wordFun_wordVec t l' a)
      have h8 : ∀ p, G p = codeDual x (n * b) ⊓ LinearMap.ker (localMap x (n * b) F p) := fun _ => rfl
      have h9 : valSpace t G (a + 1) w ≤ codeDual x (n * b) := by
        rw [h3]; exact dataSpace_le_codeDual (wordFun_wordVec t l' a) fun _ _ => bot_le
      have h10 : ∀ p, (finrank K (valSpace t G (a + 1) w ⊓ G p : Submodule K (Fin (n * b) ⊕ (Fin n × V) → K)) : ℝ) =
          finrank K (dataSpace x (n * b) (wordVec t l' a) (wordFun K l' a) (fun v => wordSub (twinArc T) t a w v.2) (fun _ => ⊥) (n * b) ⊓
            LinearMap.ker (localMap x (n * b) (fun p (s : Fin n × V) => twinArc T p s.2) p) : Submodule K (Fin (n * b) ⊕ (Fin n × V) → K)) := fun p => by
        rw [h8 p, ← inf_assoc, inf_eq_left.mpr h9, h3]
      rw [excess, sum_congr rfl fun p _ => h10 p, h3]
      rw [← hNdef] at h6
      refine h6.trans ?_
      have h11 := mul_le_mul_of_nonneg_left h7 hn'.le
      have h12 : (2 * N + 2 * r + κ) * (ε * n) ≤ η / 2 * n := by
        have h13 : 2 * N + 2 * r + κ ≤ 4 * N + 1 := by rw [hNbr]; linarith [Nat.cast_nonneg (α := ℝ) b]
        have h14 : (4 * N + 1) * ε = η / 2 := by rw [hεdef]; field_simp
        calc _ ≤ (4 * N + 1) * (ε * n) := mul_le_mul_of_nonneg_right h13 (by positivity)
          _ = (4 * N + 1) * ε * n := by ring
          _ = _ := by rw [h14]
      calc _ ≤ (n : ℝ) * m₀ + η / 2 * n := add_le_add h11 h12
        _ = _ := by ring
  -- the bound for every subspace
  have h3 := excess_le_of_valSpace (t := t) t.injective (G := G) (a₀ := a₀) (σ := (m₀ + η / 2) * n) (r := δ * l) (l := l) (k := k)
    (by rw [Fintype.card_prod, Fintype.card_bool]; push_cast; rw [← hNdef]; positivity) ha₀0
    (by rw [Fintype.card_prod, Fintype.card_bool]; push_cast; rw [← hNdef]; linarith) (by positivity) (mul_pos hδ hlpos) hbal hval W
  have h4 : ∀ p, W ⊓ G p = W ⊓ LinearMap.ker (localMap x (n * b) (fun p (s : Fin n × V) => twinArc T p s.2) p) := fun p => by
    change W ⊓ (codeDual x (n * b) ⊓ LinearMap.ker (localMap x (n * b) F p)) = _
    rw [← inf_assoc, inf_eq_left.mpr hW]
  have h5 : excess G a₀ W = ∑ p : V × Bool, (finrank K (W ⊓ LinearMap.ker (localMap x (n * b) (fun p (s : Fin n × V) => twinArc T p s.2) p) :
      Submodule K (Fin (n * b) ⊕ (Fin n × V) → K)) : ℝ) - a₀ * finrank K W := by
    rw [excess, sum_congr rfl fun p _ => by rw [h4 p]]
  rw [← h5]
  rw [Fintype.card_prod, Fintype.card_bool, hamb] at h3
  push_cast at h3
  rw [← hNdef] at h3
  have h7 : N * 2 * (((n : ℝ) * b + n * (b + r)) * (l + (δ * l) ^ 2) / (2 * (δ * l))) ≤ η / 2 * n * l :=
    family_arith hn' (Nat.cast_nonneg r) hNbr hN hδdef hη hlpos (hu₀.trans hlu)
  have h8 : excess G a₀ W * l ≤ (m₀ + η) * n * l := by
    refine h3.trans ?_
    calc _ ≤ (m₀ + η / 2) * n * l + η / 2 * n * l := add_le_add le_rfl h7
      _ = _ := by ring
  exact le_of_mul_le_mul_right h8 hlpos

end Family

end OddCrossing
