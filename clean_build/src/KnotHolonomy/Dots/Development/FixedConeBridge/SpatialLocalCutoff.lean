import KnotHolonomy.Dots.Development.EuclideanDirac.DistributionProductRule
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! A genuine compact smooth cutoff, identically one on a neighborhood of any
point in an open Cartesian chart. This supplies the geometric cutoff used in
the local regularity theorem instead of assuming a nontrivial test exists. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped SchwartzMap ContDiff
namespace KnotHolonomy.Dots.Development.FixedConeBridge
open KnotHolonomy.Dots.Development.SingularAnalysis.SpatialHessian

/-- Every point of an actual open Spatial set admits a real compact Schwartz
cutoff supported there and identically one near that point. -/
theorem exists_spatial_local_cutoff (Ω : Set Spatial) (hΩ : IsOpen Ω)
    (x : Spatial) (hx : x ∈ Ω) :
    ∃ chi : 𝓢(Spatial, ℝ), HasCompactSupport (chi : Spatial → ℝ) ∧
      tsupport chi ⊆ Ω ∧ (chi : Spatial → ℝ) =ᶠ[𝓝 x] (fun _ => 1) ∧
      ∀ y, 0 ≤ chi y ∧ chi y ≤ 1 := by
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (hΩ.mem_nhds hx)
  let b : ContDiffBump x := {
    rIn := r / 4
    rOut := r / 2
    rIn_pos := by positivity
    rIn_lt_rOut := by linarith }
  refine ⟨b.hasCompactSupport.toSchwartzMap b.contDiff, b.hasCompactSupport, ?_,
    b.eventuallyEq_one, fun y => ⟨b.nonneg,b.le_one⟩⟩
  change tsupport b ⊆ Ω
  rw [b.tsupport_eq]
  exact (Metric.closedBall_subset_ball (by change r / 2 < r; linarith)).trans hs

end KnotHolonomy.Dots.Development.FixedConeBridge
