import KnotHolonomy.ContractRevision20261109.SourceIntrinsicChartJacobian

/-! The actual model-coordinate derivative of a map between models with
corners. The derivative is taken within the full model range; boundary
points are retained and no open Euclidean extension is assumed. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology Bundle
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceCornerModelDerivative
open SourceIntrinsicChartJacobian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)

def modelCoordinateMap (f : H → H) : E → E := I ∘ f ∘ I.symm

theorem modelCoordinate_hasFDerivWithinAt (f : H → H) (z : H)
    (h : MDifferentiableAt I I f z) :
    HasFDerivWithinAt (modelCoordinateMap I f) (modelCoordinateDerivative I f z)
      (Set.range I) (I z) := by
  simpa [modelCoordinateMap,modelCoordinateDerivative,writtenInExtChartAt,extChartAt,
    ContinuousLinearMap.comp_assoc] using h.hasMFDerivAt.2

theorem modelCoordinate_hasFDerivWithinAt_mono (f : H → H) (z : H)
    (h : MDifferentiableAt I I f z) (s : Set E) (hs : s⊆Set.range I) :
    HasFDerivWithinAt (modelCoordinateMap I f) (modelCoordinateDerivative I f z) s (I z) :=
  (modelCoordinate_hasFDerivWithinAt I f z h).mono hs

#print axioms modelCoordinate_hasFDerivWithinAt
end KnotHolonomy.ContractRevision20261109.SourceCornerModelDerivative
