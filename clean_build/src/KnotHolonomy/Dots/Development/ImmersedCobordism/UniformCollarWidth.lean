import KnotHolonomy.Dots.Development.ImmersedCobordism.RadialBandHomeomorphism
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! # Positive uniform collar width from actual compact containment and separation -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType

/-- Compactness bounds the entire closed inner coordinate ball strictly inside
the ambient open unit ball, uniformly over every direction. -/
theorem exists_inner_closedBall_norm_bound (d : ImmersedDisk K) :
    ∃ R : ℝ, 0 < R ∧ R < 1 ∧ ∀ v ∈ Metric.closedBall (0 : E4) (punctureGeometry d).radius,
      ‖(punctureGeometry d).chart v‖ < R := by
  let g := punctureGeometry d
  obtain ⟨v, hv, hmax⟩ := (isCompact_closedBall (0 : E4) g.radius).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self g.radius_pos.le⟩ g.smooth.continuous.norm.continuousOn
  have hvlt : ‖g.chart v‖ < 1 := by
    simpa only [Metric.mem_ball, dist_zero_right] using g.target (g.chart.map_source (g.chart_ball hv))
  refine ⟨(‖g.chart v‖ + 1) / 2, by positivity, by linarith, ?_⟩
  intro w hw
  have hh : ‖g.chart w‖ ≤ ‖g.chart v‖ := hmax hw
  change ‖g.chart w‖ < _
  linarith

/-- The whole compact disk core stays uniformly away from the outer sphere.
This excludes additional disk sheets from a sufficiently thin ambient end collar. -/
theorem exists_disk_core_norm_bound (d : ImmersedDisk K) :
    ∃ R : ℝ, 0 < R ∧ R < 1 ∧ ∀ q ∈ Metric.closedBall (0 : E2) (1 - d.collarWidth / 2),
      ‖d.map q‖ < R := by
  have hcore : 0 < 1 - d.collarWidth / 2 := by linarith [d.collarWidth_lt_one]
  obtain ⟨q, hq, hmax⟩ := (isCompact_closedBall (0 : E2) (1 - d.collarWidth / 2)).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self hcore.le⟩ d.smooth.continuous.norm.continuousOn
  have hqi : q ∈ interiorD2 := by
    have hh : ‖q‖ ≤ 1 - d.collarWidth / 2 := by simpa [Metric.mem_closedBall, dist_zero_right] using hq
    have : ‖q‖ < 1 := by linarith [d.collarWidth_pos]
    simpa [interiorD2, dist_zero_right] using this
  have hqmap := d.interior_mem q hqi
  refine ⟨(‖d.map q‖ + 1) / 2, by positivity, by linarith, ?_⟩
  intro x hx
  have hh : ‖d.map x‖ ≤ ‖d.map q‖ := hmax hx
  linarith

/-- One derived width simultaneously keeps the entire inner collar in the actual
chart, separates it from the outer collar, preserves the source annulus, and
stays inside the supplied literal disk collar. -/
theorem exists_uniform_collar_width (d : ImmersedDisk K) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ δ < d.collarWidth ∧
      ‖(punctureGeometry d).center‖ + (punctureGeometry d).radius + δ < 1 ∧
      Metric.closedBall (0 : E4) ((punctureGeometry d).radius + δ) ⊆ (punctureGeometry d).chart.source ∧
      (∀ v ∈ Metric.closedBall (0 : E4) ((punctureGeometry d).radius + δ),
        ‖(punctureGeometry d).chart v‖ < 1 - δ) ∧
      (∀ q ∈ Metric.closedBall (0 : E2) (1 - d.collarWidth / 2), ‖d.map q‖ < 1 - δ) := by
  let g := punctureGeometry d
  obtain ⟨R, hR0, hR1, hR⟩ := exists_inner_closedBall_norm_bound d
  obtain ⟨Q, _, hQ1, hQ⟩ := exists_disk_core_norm_bound d
  let U : Set E4 := g.chart.source ∩ g.chart ⁻¹' Metric.ball (0 : E4) R
  have hU : IsOpen U := g.chart.open_source.inter (Metric.isOpen_ball.preimage g.smooth.continuous)
  have hsub : Metric.closedBall (0 : E4) g.radius ⊆ U := by
    intro v hv
    exact ⟨g.chart_ball hv, by simpa [Metric.mem_ball, dist_zero_right] using hR v hv⟩
  obtain ⟨a, ha, hball⟩ := (isCompact_closedBall (0 : E4) g.radius).exists_cthickening_subset_open hU hsub
  rw [cthickening_closedBall ha.le g.radius_pos.le] at hball
  let A := min a (1 - Q)
  have hA : 0 < A := lt_min ha (by linarith)
  let m := min A (min (1 - R) (min d.collarWidth (1 - (‖g.center‖ + g.radius))))
  have hm : 0 < m := lt_min hA (lt_min (by linarith) (lt_min d.collarWidth_pos (by linarith [g.margin])))
  let δ := m / 2
  have hδ : 0 < δ := half_pos hm
  have hδm : δ < m := half_lt_self hm
  have hδA : δ < A := hδm.trans_le (min_le_left _ _)
  have hδa : δ < a := hδA.trans_le (min_le_left _ _)
  have hδQ : δ < 1 - Q := hδA.trans_le (min_le_right _ _)
  have hδR : δ < 1 - R := hδm.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hδw : δ < d.collarWidth := hδm.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hδs : δ < 1 - (‖g.center‖ + g.radius) := hδm.trans_le
    ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hcontain : Metric.closedBall (0 : E4) (g.radius + δ) ⊆ U :=
    (Metric.closedBall_subset_closedBall (by linarith : g.radius + δ ≤ a + g.radius)).trans hball
  refine ⟨δ, hδ, by linarith, hδw, by linarith, fun v hv => (hcontain hv).1, ?_, ?_⟩
  · intro v hv
    have hh : ‖g.chart v‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using (hcontain hv).2
    linarith
  · intro q hq
    have hh := hQ q hq
    linarith

/-- This width is selected only after all actual geometric inequalities are proved. -/
def uniformCollarWidth (d : ImmersedDisk K) : ℝ := Classical.choose (exists_uniform_collar_width d)

theorem uniformCollarWidth_properties (d : ImmersedDisk K) :
    0 < uniformCollarWidth d ∧ uniformCollarWidth d < 1 ∧ uniformCollarWidth d < d.collarWidth ∧
      ‖(punctureGeometry d).center‖ + (punctureGeometry d).radius + uniformCollarWidth d < 1 ∧
      Metric.closedBall (0 : E4) ((punctureGeometry d).radius + uniformCollarWidth d) ⊆ (punctureGeometry d).chart.source ∧
      (∀ v ∈ Metric.closedBall (0 : E4) ((punctureGeometry d).radius + uniformCollarWidth d),
        ‖(punctureGeometry d).chart v‖ < 1 - uniformCollarWidth d) ∧
      (∀ q ∈ Metric.closedBall (0 : E2) (1 - d.collarWidth / 2), ‖d.map q‖ < 1 - uniformCollarWidth d) :=
  Classical.choose_spec (exists_uniform_collar_width d)

end KnotHolonomy.Dots.Development.ImmersedCobordism
