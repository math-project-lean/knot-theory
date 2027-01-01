import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01TransverseSum
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

/-- Actual inverse-chart tangent map on its genuine half-space chart domain.
This is the smooth local producer used to construct inward sections; it is not
an assertion that the preferred-coordinate pointwise normal varies smoothly. -/
theorem actualInverseBoundaryChart_tangentMap_smooth (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (i : ActualBoundaryChartIndex x d n hn) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
    let I := modelWithCornersEuclideanHalfSpace 4
    let J := I.prod (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 4)))
    let e := chartAt (EuclideanHalfSpace 4) i.val.val
    ContMDiffOn J J ∞ (tangentMapWithin I I e.symm e.target)
      ((fun z : TangentBundle I (EuclideanHalfSpace 4) => z.proj) ⁻¹' e.target) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
  exact (contMDiffOn_chart_symm (I := modelWithCornersEuclideanHalfSpace 4) (n := ∞)
    (x := i.val.val)).contMDiffOn_tangentMapWithin (by simp)
      (chartAt (EuclideanHalfSpace 4) i.val.val).open_target.uniqueMDiffOn
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01.actualInverseBoundaryChart_tangentMap_smooth
