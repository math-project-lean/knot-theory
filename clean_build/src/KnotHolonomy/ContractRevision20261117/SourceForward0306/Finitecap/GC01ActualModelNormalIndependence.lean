import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualHalfspaceDifferential
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 300000
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapNormalCharts SourceActualCapLocalNativeTube
open SourceCapNativeTubeDiffeomorph SourceCapHalfspaceModel SourceCapFullModelDiffeomorph
open SourceCapFilledChartedSpace

open KnotHolonomy.Geometry.SurfaceLocalGeometry

theorem actualFullModelEmbedding_tangent_formula (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (p : CapSurface x)
    (a : CapSmoothFullDomain x d p) (v : E2 × E2) :
    (mfderiv NativeCapProductModel (modelWithCornersEuclideanHalfSpace 4)
      (fun b : CapSmoothFullDomain x d p => capFullModelEmbedding x d p b) a) v =
    nativeCapModelCoordinates
      ((mfderiv boundaryModel boundaryModel
        (fun u : capSmoothSurfaceOpen x d p => capSurfaceChart x d p u.val) a.1) v.1, v.2) := by
  have hb : ContMDiff boundaryModel boundaryModel ∞
      (fun u : capSmoothSurfaceOpen x d p => capSurfaceChart x d p u.val) :=
    (contMDiffOn_of_mem_maximalAtlas (capSurfaceChart_maximal x d p)).comp_contMDiff
      contMDiff_subtype_val (fun u => u.property.1)
  have hz : ContMDiff (modelWithCornersSelf ℝ E2) (modelWithCornersSelf ℝ E2) ∞
      (Subtype.val : capSmoothNormalDisk x d → E2) := contMDiff_subtype_val
  have hp := ((hb a.1).mdifferentiableAt (by simp)).hasMFDerivAt.prodMap
    ((hz a.2).mdifferentiableAt (by simp)).hasMFDerivAt
  have hc := ((nativeCapHalfspaceDiffeomorph.contMDiff
    (capSurfaceChart x d p a.1.val,a.2.val)).mdifferentiableAt (by simp)).hasMFDerivAt.comp a hp
  have h := congrArg (fun L => L v) hc.mfderiv
  have houter := congrArg
    (fun L => L ((mfderiv boundaryModel boundaryModel
        (fun u : capSmoothSurfaceOpen x d p => capSurfaceChart x d p u.val) a.1) v.1,
      (mfderiv (modelWithCornersSelf ℝ E2) (modelWithCornersSelf ℝ E2)
        (Subtype.val : capSmoothNormalDisk x d → E2) a.2) v.2))
    (actualNativeHalfspace_tangent (capSurfaceChart x d p a.1.val,a.2.val))
  have hn := congrArg (fun L => nativeCapModelCoordinates
      ((mfderiv boundaryModel boundaryModel
        (fun u : capSmoothSurfaceOpen x d p => capSurfaceChart x d p u.val) a.1) v.1,L v.2))
    (actualCapNormalRestriction_mfderiv x d a.2)
  exact h.trans (houter.trans hn)

/-- This is equality of the actual model Jacobians at the two native points.
It does not differentiate the cover at the branch axis. -/
theorem actualFullModelLinear_cover_invariant (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (p : CapSurface x)
    (a : CapSmoothFullDomain x d p) :
    actualFullModelLinear x d p (capFullLocalProductCover x d n p a) =
      actualFullModelLinear x d p a := by
  apply LinearMap.ext
  intro v
  exact (actualFullModelEmbedding_tangent_formula x d p
    (capFullLocalProductCover x d n p a) (nativeCapModelCoordinates.symm v)).trans
    (actualFullModelEmbedding_tangent_formula x d p a (nativeCapModelCoordinates.symm v)).symm

#print axioms actualFullModelEmbedding_tangent_formula
#print axioms actualFullModelLinear_cover_invariant
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
