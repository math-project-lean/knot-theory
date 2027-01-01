import CT01OriginalSourceIntegralAnnulusDirections
import Mathlib.Analysis.Normed.Module.RCLike.Real
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set Manifold DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalSourceIntegralAnnulusRadialSeed
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261026 NativeActualSourceAnnulus NativeActualSourceInteriorAnnulus

variable {K : Representative} (d : ImmersedDisk K)

#print PuncturedSource
#check puncturedSource_isInteriorPoint_iff
#check interior_closedBall
#check interior_compl
#check closure_ball

/-- The radial homotopies are available at each true native interior
point, without an extra geometric assumption on that seed. -/
theorem original_integral_source_interior_radial_bounds (p : PuncturedSource d)
    (hp : (modelWithCornersEuclideanHalfSpace 2).IsInteriorPoint p) :
    ‖p.val‖ < 1 ∧ |(punctureGeometry d).radius| < ‖(punctureGeometry d).center-p.val‖ := by
  have h := (puncturedSource_isInteriorPoint_iff d p).mp hp
  let c := (punctureGeometry d).center
  let r := (punctureGeometry d).radius
  have hr : 0 < r := (punctureGeometry d).radius_pos
  change p.val ∈ interior (Metric.closedBall (0:E2) 1 ∩ (Metric.ball c r)ᶜ) at h
  rw [interior_inter, interior_closedBall _ zero_ne_one.symm,interior_compl,closure_ball _ hr.ne'] at h
  have h₀ : ‖p.val‖ < 1 := by
    simpa only [Metric.mem_ball,dist_zero_right] using h.1
  have h₁ : r < ‖c-p.val‖ := by
    have hn := h.2
    change ¬ p.val ∈ Metric.closedBall c r at hn
    rw [Metric.mem_closedBall, dist_eq_norm, not_le, norm_sub_rev] at hn
    exact hn
  exact ⟨h₀,by rw [abs_of_pos hr]; exact h₁⟩

#print axioms original_integral_source_interior_radial_bounds
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalSourceIntegralAnnulusRadialSeed
