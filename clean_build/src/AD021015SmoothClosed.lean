import AD021015AffineFactorV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 200000
open CategoryTheory Convexity Manifold
open scoped Simplicial Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD02Reentry1015
open AD01Reentry1013 SC20Actual
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H Y]
theorem smooth_affine_closed (D : SC20Data) (C : AD01Data D) :
    AffineClosed (Y:=Y) (smoothSingularSubcomplex I) := by
  intro m k s hs v
  change hasSmoothNeighborhood I (Opposite.op ⦋m⦌) s at hs
  change hasSmoothNeighborhood I (Opposite.op ⦋k⦌) (originalAffineSingular s v)
  have h : hasSmoothNeighborhood I (Opposite.op ⦋k⦌) (affineSingular s v) :=
    (C.smooth (Y:=Y) I).2.1 (m:=Opposite.op ⦋m⦌) (k:=Opposite.op ⦋k⦌) s v hs
  exact (congrArg (hasSmoothNeighborhood I (Opposite.op ⦋k⦌)) (originalAffineSingular_eq s v)).mpr h
#print axioms smooth_affine_closed
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD02Reentry1015
