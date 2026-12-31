import KnotHolonomy.Dots.Development.ImmersedCobordism.AnnulusAtlas
import KnotHolonomy.Dots.Development.ImmersedCobordism.ShellAtlas

/-!
# Chosen actual puncture coordinates derived from the supplied disk

This data contains only actual local chart/radius facts already constructed from d.
It has no manifold, cobordism, signed-count, energy, or instanton conclusion as a field.
The subsequent manifold instances are built from these charts, not assumed here.
-/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType

structure PunctureGeometry (d : ImmersedDisk K) where
  center : E2
  center_mem : center ∈ interiorD2
  radius : ℝ
  radius_pos : 0 < radius
  margin : ‖center‖ + radius < 1
  source_ball : Metric.closedBall center radius ⊆ interiorD2
  chart : OpenPartialHomeomorph E4 E4
  chart_ball : Metric.closedBall (0 : E4) radius ⊆ chart.source
  smooth : ContDiff ℝ ∞ chart
  smooth_symm : ContDiffOn ℝ ∞ chart.symm chart.target
  positive : ∀ v ∈ chart.source, 0 < LinearMap.det (fderiv ℝ chart v).toLinearMap
  target : chart.target ⊆ Metric.ball (0 : E4) 1
  plane : ∀ u, chart (sourcePlane u) = d.map (center + u)
  isolation : ∀ q ∈ closedD2, d.map q ∈ chart.target →
    sourcePlane (q - center) ∈ chart.source ∧ chart.symm (d.map q) = sourcePlane (q - center)
  clean : ∀ q ∈ Metric.closedBall center radius, d.map q ∉ doubleImages d.map

/-- Actual construction of every field of PunctureGeometry from the frozen disk. -/
theorem nonempty_punctureGeometry (d : ImmersedDisk K) : Nonempty (PunctureGeometry d) := by
  obtain ⟨p, hp, R, hR, hmargin, hsource, _, hclean⟩ := exists_clean_patch_with_margin d
  have hsingle : d.map p ∉ doubleImages d.map := hclean p (Metric.mem_closedBall_self hR.le)
  obtain ⟨e, he0, he, hi, hpos, htarget, hplane, hisolate⟩ := exists_isolated_positive_chart d hp hsingle
  obtain ⟨a, ha, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (e.open_source.mem_nhds he0)
  let r := min R a / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hrR : r ≤ R := (div_le_self (le_of_lt (lt_min hR ha)) (by norm_num)).trans (min_le_left _ _)
  have hra : r ≤ a := (div_le_self (le_of_lt (lt_min hR ha)) (by norm_num)).trans (min_le_right _ _)
  exact ⟨{
    center := p
    center_mem := hp
    radius := r
    radius_pos := hr
    margin := by linarith
    source_ball := (Metric.closedBall_subset_closedBall hrR).trans hsource
    chart := e
    chart_ball := (Metric.closedBall_subset_closedBall hra).trans hball
    smooth := he
    smooth_symm := hi
    positive := hpos
    target := htarget
    plane := hplane
    isolation := hisolate
    clean := fun q hq => hclean q (Metric.closedBall_subset_closedBall hrR hq)
  }⟩

def punctureGeometry (d : ImmersedDisk K) : PunctureGeometry d :=
  Classical.choice (nonempty_punctureGeometry d)

end KnotHolonomy.Dots.Development.ImmersedCobordism
