import CT01OriginalRetainedCylinderRestriction
noncomputable section
set_option autoImplicit false
set_option warningAsError true
open Set Function Manifold
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalOuterBoundaryClockSign
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion
open KnotHolonomy.ContractRevision20261029.ActualNegativeCoreCollar
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarOrientation
open KnotHolonomy.ContractRevision20261029.ActualSeamOrientationMatching
open KnotHolonomy.ContractRevision20261110.SourceOriginalSurfaceCollarFrame

variable {K : Representative} (d : ImmersedDisk K)

/-- The very outerSourceBoundary used in the original outgoing integral
clock cylinder is parametrized by the standard source-plane point, with
standard outward-first/increasing-angle determinant +1. -/
theorem original_outer_angular_boundary_frame (a : ℝ) :
    let θ := Circle.exp a
    let u := (outerSourceBoundary d θ).val.val
    u = circlePoint θ ∧
      sourceFrameDet u (sourceAngularVelocity a) = 1 := by
  dsimp only
  have hu : (outerSourceBoundary d (Circle.exp a)).val.val =
      circlePoint (Circle.exp a) := rfl
  refine ⟨hu,?_⟩
  rw [hu]
  simpa only [one_smul] using source_radial_angular_det 1 a

/-- Same source angular parametrization on the compact side. Increasing
negative seam clock increases outward radial coordinate and leaves the
angle unchanged. The determinant is in the original source plane. -/
theorem original_outer_compact_side_radial_det (p : ℝ × negativeSeamTimeOpen d) :
    (originalNegativeSurfaceCollar d p).val = (1+p.2.val) • circlePoint (Circle.exp p.1) ∧
      sourceFrameDet (circlePoint (Circle.exp p.1))
        ((1+p.2.val) • sourceAngularVelocity p.1) = 1+p.2.val ∧
      0 < 1+p.2.val := by
  exact ⟨originalNegativeSurfaceCollar_val d p,
    source_radial_angular_det (1+p.2.val) p.1,
    actualNegativeOuter_radius_pos d p.2⟩

#print axioms original_outer_angular_boundary_frame
#print axioms original_outer_compact_side_radial_det
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01OriginalOuterBoundaryClockSign
