module

public import OddCrossing.Drawing.Count
public import OddCrossing.Defs

/-! The edges of a drawing as arcs in the complex plane, and the parity of the crossings of two independent edges. -/

@[expose] public section

noncomputable section
open Set OAI.Paper170
open scoped Classical

namespace OddCrossing

/-- The plane as the complex plane. -/
def toC (x : Plane) : ℂ := ⟨x.1, x.2⟩

theorem toC_injective : Function.Injective toC := fun _ _ h => Prod.ext (congrArg Complex.re h) (congrArg Complex.im h)

theorem continuous_toC : Continuous toC := by
  have h : toC = fun x : Plane => (x.1 : ℂ) + (x.2 : ℂ) * Complex.I := by
    funext x; exact (Complex.re_add_im (toC x)).symm
  rw [h]; fun_prop

variable {V E : Type} {G : Graph V E}

/-- An edge as a function of a real parameter. -/
def arc (D : ContinuousDrawing G) (e : E) (t : ℝ) : ℂ := toC ((D.edge e).extend t)

theorem arc_apply (D : ContinuousDrawing G) (e : E) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    arc D e t = toC (D.edge e ⟨t, ht⟩) := by
  unfold arc; rw [Path.extend_apply _ ht]

theorem continuous_arc (D : ContinuousDrawing G) (e : E) : Continuous (arc D e) :=
  continuous_toC.comp (D.edge e).continuous_extend

theorem arc_zero (D : ContinuousDrawing G) (e : E) : arc D e 0 = toC (D.vertex (G.src e)) := by
  unfold arc; rw [Path.extend_zero]

theorem arc_one (D : ContinuousDrawing G) (e : E) : arc D e 1 = toC (D.vertex (G.dst e)) := by
  unfold arc; rw [Path.extend_one]

theorem arc_injOn (D : ContinuousDrawing G) (e : E) : InjOn (arc D e) (Icc 0 1) := by
  intro s hs t ht h
  rw [arc_apply D e hs, arc_apply D e ht] at h
  exact congrArg Subtype.val (D.edge_injective e (toC_injective h))

theorem arc_mem {D : ContinuousDrawing G} {e : E} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    ∃ x ∈ edgeInterior D e, arc D e t = toC x :=
  ⟨D.edge e ⟨t, Ioo_subset_Icc_self ht⟩, ⟨⟨t, Ioo_subset_Icc_self ht⟩, ⟨ht.1, ht.2⟩, rfl⟩, arc_apply D e _⟩

theorem exists_arc {D : ContinuousDrawing G} {e : E} {x : Plane} (hx : x ∈ edgeInterior D e) :
    ∃ t ∈ Ioo (0 : ℝ) 1, arc D e t = toC x := by
  obtain ⟨t, ht, rfl⟩ := hx
  exact ⟨t.val, ⟨ht.1, ht.2⟩, arc_apply D e t.property⟩

theorem arc_ne_vertex (D : ContinuousDrawing G) (e : E) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (v : V) :
    arc D e t ≠ toC (D.vertex v) := by
  rw [arc_apply D e (Ioo_subset_Icc_self ht)]
  exact fun h => D.interior_avoids_vertices e _ ⟨ht.1, ht.2⟩ v (toC_injective h)

/-- An edge avoids all vertices that are not its endpoints. -/
theorem arc_ne_of_ne (D : ContinuousDrawing G) (e : E) {v : V} (h1 : G.src e ≠ v) (h2 : G.dst e ≠ v) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : arc D e t ≠ toC (D.vertex v) := by
  rcases eq_or_lt_of_le ht.1 with h3 | h3
  · rw [← h3, arc_zero]; exact fun h => h1 (D.vertex_injective (toC_injective h))
  rcases eq_or_lt_of_le ht.2 with h4 | h4
  · rw [h4, arc_one]; exact fun h => h2 (D.vertex_injective (toC_injective h))
  exact arc_ne_vertex D e ⟨h3, h4⟩ v

/-- Common points of two independent edges belong to the interiors. -/
theorem common_interior {D : ContinuousDrawing G} {e f : E} (h : Independent G e f) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : arc D e s = arc D f t) :
    s ∈ Ioo (0 : ℝ) 1 ∧ t ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  constructor
  · refine ⟨lt_of_le_of_ne hs.1 fun h0 => ?_, lt_of_le_of_ne hs.2 fun h0 => ?_⟩
    · rw [← h0, arc_zero] at hst; exact arc_ne_of_ne D f h1.symm h2.symm ht hst.symm
    · rw [h0, arc_one] at hst; exact arc_ne_of_ne D f h3.symm h4.symm ht hst.symm
  · refine ⟨lt_of_le_of_ne ht.1 fun h0 => ?_, lt_of_le_of_ne ht.2 fun h0 => ?_⟩
    · rw [← h0, arc_zero] at hst; exact arc_ne_of_ne D e h1 h3 hs hst
    · rw [h0, arc_one] at hst; exact arc_ne_of_ne D e h2 h4 hs hst

/-- The turn around a narrow strip at a proper crossing. -/
theorem crossing_strip (D : AdmissibleDrawing G) {e f : E} (hef : e ≠ f) {x : Plane}
    (hxe : x ∈ edgeInterior D.toContinuousDrawing e) (hxf : x ∈ edgeInterior D.toContinuousDrawing f) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Icc (0 : ℝ) 1) (hx : arc D.toContinuousDrawing e s₀ = toC x) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b, a ∈ Ioo (s₀ - ε) s₀ ∧ b ∈ Ioo s₀ (s₀ + ε) ∧ a ∈ Icc (0 : ℝ) 1 ∧ b ∈ Icc (0 : ℝ) 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, arc D.toContinuousDrawing e a ≠ arc D.toContinuousDrawing f t) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, arc D.toContinuousDrawing e b ≠ arc D.toContinuousDrawing f t) ∧
      turn (fun s t => arc D.toContinuousDrawing e s - arc D.toContinuousDrawing f t) a b 0 1 = -1 := by
  obtain ⟨chart, hxs, hx0, hA, hB⟩ := (D.crossings_proper e f hef x hxe hxf).chart_exists
  have ht0 : ((0, 0) : Plane) ∈ chart.target := hx0 ▸ chart.map_source hxs
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp chart.open_target _ ht0
  have hbox : Icc (-(δ / 2)) (δ / 2) ×ˢ Icc (-(δ / 2)) (δ / 2) ⊆ chart.target := by
    rintro ⟨s, t⟩ ⟨hs, ht⟩
    apply hball
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero]
    exact ⟨lt_of_le_of_lt (abs_le.mpr hs) (by linarith), lt_of_le_of_lt (abs_le.mpr ht) (by linarith)⟩
  have h00 : (0 : ℝ) ∈ Icc (-(δ / 2)) (δ / 2) := ⟨by linarith, by linarith⟩
  have hsymm : chart.symm (0, 0) = x := by rw [← hx0]; exact chart.left_inv hxs
  refine turn_strip (ψ := fun y => toC (chart.symm y)) (r := δ / 2) (continuous_arc _ e).continuousOn (arc_injOn _ e)
    (continuous_arc _ f).continuousOn (arc_injOn _ f) (by linarith)
    (continuous_toC.comp_continuousOn (chart.continuousOn_symm.mono hbox)) ?_ ?_ ?_ ?_ hs₀ (by rw [hx, hsymm]) hε
  · intro y hy z hz hyz
    have h1 := congrArg chart (toC_injective hyz)
    rwa [chart.right_inv (hbox hy), chart.right_inv (hbox hz)] at h1
  · intro s hs
    have h1 : ((s, 0) : Plane) ∈ chart.target ∩ {y | y.2 = 0} := ⟨hbox ⟨hs, h00⟩, rfl⟩
    rw [← hA] at h1
    obtain ⟨p, ⟨hp1, hp2⟩, hp3⟩ := h1
    have h2 : chart.symm (s, 0) = p := by rw [← hp3]; exact chart.left_inv hp1
    simp only [h2]
    exact exists_arc hp2
  · intro t ht
    have h1 : ((0, t) : Plane) ∈ chart.target ∩ {y | y.1 = 0} := ⟨hbox ⟨h00, ht⟩, rfl⟩
    rw [← hB] at h1
    obtain ⟨p, ⟨hp1, hp2⟩, hp3⟩ := h1
    have h2 : chart.symm (0, t) = p := by rw [← hp3]; exact chart.left_inv hp1
    simp only [h2]
    exact exists_arc hp2
  · rintro s hs ⟨t, ht, h3⟩
    have h1 : ((s, 0) : Plane) ∈ chart.target ∩ {y | y.2 = 0} := ⟨hbox ⟨hs, h00⟩, rfl⟩
    rw [← hA] at h1
    obtain ⟨p, ⟨hp1, hp2⟩, hp3⟩ := h1
    have h2 : chart.symm (s, 0) = p := by rw [← hp3]; exact chart.left_inv hp1
    simp only [h2] at h3
    -- the point belongs to the interior of both edges
    have h4 : p ∈ edgeInterior D.toContinuousDrawing f := by
      have hv : ∀ v, arc D.toContinuousDrawing f t ≠ toC (D.vertex v) := by
        intro v hv
        obtain ⟨t', ht', h5⟩ := exists_arc hp2
        exact arc_ne_vertex _ e ht' v (by rw [h5, ← h3, hv])
      have ht1 : t ∈ Ioo (0 : ℝ) 1 := by
        refine ⟨lt_of_le_of_ne ht.1 fun h0 => ?_, lt_of_le_of_ne ht.2 fun h0 => ?_⟩
        · exact hv _ (by rw [← h0]; exact arc_zero _ f)
        · exact hv _ (by rw [h0]; exact arc_one _ f)
      obtain ⟨y, hy, h5⟩ := arc_mem (D := D.toContinuousDrawing) (e := f) ht1
      rw [h3] at h5
      rwa [toC_injective h5]
    have h5 : chart p ∈ chart.target ∩ {y | y.1 = 0} := hB ▸ mem_image_of_mem chart ⟨hp1, h4⟩
    rw [hp3] at h5
    exact h5.2

/-- The parity of the number of crossings of two independent edges. -/
theorem turn_crossings (D : AdmissibleDrawing G) {e f : E} (h : Independent G e f) :
    turn (fun s t => arc D.toContinuousDrawing e s - arc D.toContinuousDrawing f t) 0 1 0 1 =
      (-1) ^ crossings D e f := by
  have hef : e ≠ f := by rintro rfl; exact h.1 rfl
  set X := edgeInterior D.toContinuousDrawing e ∩ edgeInterior D.toContinuousDrawing f with hX
  have hXf : X.Finite := D.crossings_finite.subset fun x hx => ⟨e, f, hef, hx.1, hx.2⟩
  let T : Set ℝ := {s | s ∈ Ioo (0 : ℝ) 1 ∧ arc D.toContinuousDrawing e s ∈ toC '' X}
  have himg : arc D.toContinuousDrawing e '' T = toC '' X := by
    ext z; constructor
    · rintro ⟨s, hs, rfl⟩; exact hs.2
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨s, hs, h1⟩ := exists_arc hx.1
      exact ⟨s, ⟨hs, h1 ▸ mem_image_of_mem toC hx⟩, h1⟩
  have hinj : InjOn (arc D.toContinuousDrawing e) T :=
    (arc_injOn _ e).mono fun s hs => Ioo_subset_Icc_self hs.1
  have hTf : T.Finite := Finite.of_finite_image (himg ▸ hXf.image toC) hinj
  have hcard : hTf.toFinset.card = crossings D e f := by
    rw [← ncard_eq_toFinset_card T hTf, ← hinj.ncard_image, himg, ncard_image_of_injective X toC_injective]
    rfl
  rw [← hcard]
  apply turn_count ⟨le_rfl, zero_le_one⟩ (continuous_arc _ e).continuousOn (continuous_arc _ f).continuousOn
  · intro s hs t ht hst
    obtain ⟨h1, h2⟩ := common_interior h hs ht hst
    obtain ⟨x, hx, h3⟩ := arc_mem (D := D.toContinuousDrawing) (e := e) h1
    obtain ⟨y, hy, h4⟩ := arc_mem (D := D.toContinuousDrawing) (e := f) h2
    have h5 : x = y := toC_injective (by rw [← h3, ← h4, hst])
    rw [Finite.mem_toFinset]
    exact ⟨h1, x, ⟨hx, h5 ▸ hy⟩, h3.symm⟩
  · intro s hs
    rw [Finite.mem_toFinset] at hs
    exact hs.1
  · intro s hs
    rw [arc_zero]; exact arc_ne_of_ne _ e h.1 h.2.2.1 hs
  · intro s hs
    rw [arc_one]; exact arc_ne_of_ne _ e h.2.1 h.2.2.2 hs
  · intro s hs ε hε
    rw [Finite.mem_toFinset] at hs
    obtain ⟨hs1, x, hx, h1⟩ := hs
    exact crossing_strip D hef hx.1 hx.2 (Ioo_subset_Icc_self hs1) h1.symm hε

end OddCrossing
