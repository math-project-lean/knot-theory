import KnotHolonomy.Dots.Development.ImmersedCobordism.RadialInverseCharts
import KnotHolonomy.Dots.Development.ImmersedCobordism.NeatParameterBridge

/-! # Actual inner-end half-space normal-form parameterizations -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType

/-- Actual inner source and shell charts, using the standard unknot tube followed
by the already constructed positive ambient straightening. Their cuts use the
literal coordinate-ball hole, and their plane identity is exact. -/
theorem exists_inner_neat_coordinates (d : ImmersedDisk K) (z : Circle) :
    ∃ (e₂ : OpenPartialHomeomorph E2 E2) (e₄ : OpenPartialHomeomorph E4 E4),
      (∀ u, e₂ u = radialSource (punctureGeometry d).center z (punctureGeometry d).radius 1 u) ∧
      (∀ v, e₄ v = (punctureGeometry d).chart (radialAmbient unknotRepresentative z (punctureGeometry d).radius 1 v)) ∧
      (0 : E2) ∈ e₂.source ∧ (0 : E4) ∈ e₄.source ∧
      ContDiffOn ℝ ∞ e₂ e₂.source ∧ ContDiffOn ℝ ∞ e₂.symm e₂.target ∧
      ContDiffOn ℝ ∞ e₄ e₄.source ∧ ContDiffOn ℝ ∞ e₄.symm e₄.target ∧
      (∀ u ∈ e₂.source, e₂ u ∈ PuncturedSource d ↔ 0 ≤ u 0) ∧
      (∀ v ∈ e₄.source, e₄ v ∈ PuncturedSpace d ↔ 0 ≤ v 0) ∧
      (∀ u, d.map (e₂ u) = e₄ (sourcePlane u)) := by
  let g := punctureGeometry d
  obtain ⟨a, ha, ha0, has, hai⟩ := exists_radial_source_chart g.center z g.radius_pos.ne' one_ne_zero
  obtain ⟨b, hb, hb0, hbs, hbi⟩ := exists_radial_ambient_chart unknotRepresentative z g.radius_pos.ne' one_ne_zero
  let U₂ : Set E2 := {u | 0 < g.radius + u 0} ∩
    radialSource g.center z g.radius 1 ⁻¹' interiorD2
  have hU₂ : IsOpen U₂ := by
    exact (isOpen_lt continuous_const (by fun_prop)).inter
      (Metric.isOpen_ball.preimage (radialSource_contDiff g.center z g.radius 1).continuous)
  have h0₂ : (0 : E2) ∈ U₂ := by
    refine ⟨by simpa using g.radius_pos, ?_⟩
    have hh := g.source_ball (innerSource_dist g.center g.radius_pos z).le
    change radialSource g.center z g.radius 1 0 ∈ interiorD2
    simpa only [radialSource_zero, innerSource] using hh
  let c := b.trans g.chart
  have hc0 : (0 : E4) ∈ c.source := by
    refine ⟨hb0, ?_⟩
    apply g.chart_ball
    change b 0 ∈ Metric.closedBall (0 : E4) g.radius
    rw [hb, Metric.mem_closedBall, dist_zero_right, radialAmbient_norm]
    simp [abs_of_pos g.radius_pos]
  have hcs : ContDiffOn ℝ ∞ c c.source :=
    g.smooth.comp_contDiffOn (hbs.mono inter_subset_left)
  have hci : ContDiffOn ℝ ∞ c.symm c.target :=
    hbi.comp (g.smooth_symm.mono inter_subset_left) inter_subset_right
  let U₄ : Set E4 := {v | 0 < g.radius + v 0}
  have hU₄ : IsOpen U₄ := isOpen_lt continuous_const (by fun_prop)
  have h0₄ : (0 : E4) ∈ U₄ := by simpa [U₄] using g.radius_pos
  let e₂ := a.restrOpen U₂ hU₂
  let e₄ := c.restrOpen U₄ hU₄
  have he₂ : ∀ u, e₂ u = radialSource g.center z g.radius 1 u := ha
  have he₄ : ∀ v, e₄ v = g.chart (radialAmbient unknotRepresentative z g.radius 1 v) := by
    intro v
    change g.chart (b v) = _
    rw [hb]
  refine ⟨e₂, e₄, he₂, he₄, ⟨ha0, h0₂⟩, ⟨hc0, h0₄⟩,
    has.mono inter_subset_left, hai.mono inter_subset_left,
    hcs.mono inter_subset_left, hci.mono inter_subset_left, ?_, ?_, ?_⟩
  · intro u hu
    have hn : dist (e₂ u) g.center = g.radius + u 0 := by
      rw [he₂, radialSource_dist, one_mul, abs_of_pos hu.2.1]
    have hsource : e₂ u ∈ closedD2 := by
      apply interiorD2_subset_closedD2
      rw [he₂]
      exact hu.2.2
    change (e₂ u ∈ closedD2 ∧ ¬ dist (e₂ u) g.center < g.radius) ↔ 0 ≤ u 0
    rw [hn, not_lt]
    constructor
    · intro h
      linarith [h.2]
    · intro h
      exact ⟨hsource, by linarith⟩
  · intro v hv
    have hpositive : 0 < g.radius + v 0 := hv.2
    have hbmem : b v ∈ g.chart.source := hv.1.2
    have hmem : e₄ v ∈ g.chart.target := g.chart.map_source hbmem
    have hn : ‖g.chart.symm (e₄ v)‖ = g.radius + v 0 := by
      change ‖g.chart.symm (g.chart (b v))‖ = _
      rw [g.chart.left_inv hbmem, hb, radialAmbient_norm, one_mul, abs_of_pos hv.2]
    rw [innerBoundaryLevel_cut d hmem]
    change 0 ≤ ‖g.chart.symm (e₄ v)‖ ^ 2 - g.radius ^ 2 ↔ 0 ≤ v 0
    rw [hn]
    constructor <;> intro h <;> nlinarith [g.radius_pos, hpositive]
  · intro u
    calc
      d.map (e₂ u) = d.map (g.center + radialSource 0 z g.radius 1 u) := by
        rw [he₂]
        simp only [radialSource, zero_add]
      _ = g.chart (sourcePlane (radialSource 0 z g.radius 1 u)) := (g.plane _).symm
      _ = e₄ (sourcePlane u) := by rw [he₄, radialAmbient_unknot_sourcePlane]

end KnotHolonomy.Dots.Development.ImmersedCobordism
