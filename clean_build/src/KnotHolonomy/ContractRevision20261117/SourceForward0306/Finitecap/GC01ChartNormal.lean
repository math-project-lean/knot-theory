import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01NormalizedNormal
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

theorem actualInwardChartVector_center_readback (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    actualInwardChartVector x d n hn p ((chartAt (EuclideanHalfSpace 4) p) p) =
      tangentSpaceCastModel (modelWithCornersEuclideanHalfSpace 4) p
        (actualNormalizedInwardVector x d n hn p) := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  letI := SourceCapFilledSmoothManifold.capFilledIsManifold x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  let e := chartAt (EuclideanHalfSpace 4) p
  have hps : p ∈ e.source := mem_chart_source (EuclideanHalfSpace 4) p
  have hd := (hasMFDerivAt_extChartAt (I := I) hps).mfderiv
  have hid : mfderiv I I e p = ContinuousLinearMap.id ℝ (TangentSpace I p) :=
    hd.symm.trans (mfderiv_extChartAt_self (I := I) (x := p))
  unfold actualInwardChartVector
  change tangentSpaceCastModel I (e (e.symm (e p)))
    ((mfderivWithin I I e e.source (e.symm (e p)))
      (actualNormalizedInwardVector x d n hn (e.symm (e p)))) = _
  rw [e.left_inv hps, mfderivWithin_of_mem_nhds (e.open_source.mem_nhds hps), hid]
  rfl

theorem actualInwardEuclideanChartVector_center_normal_pos (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : CapFilledCarrier x d n) (hp : p ∈ actualBoundary x d n hn) :
    letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
    0 < (actualInwardEuclideanChartVector x d n hn p
      ((modelWithCornersEuclideanHalfSpace 4) ((chartAt (EuclideanHalfSpace 4) p) p))).ofLp 0 := by
  letI := SourceCapFilledChartedSpace.capFilledChartedSpace x d n hn
  unfold actualInwardEuclideanChartVector
  simp only [Function.comp_apply, ModelWithCorners.left_inv]
  rw [actualInwardChartVector_center_readback]
  exact actualNormalizedInwardVector_normal_pos x d n hn p hp

#print axioms actualInwardChartVector_center_readback
#print axioms actualInwardEuclideanChartVector_center_normal_pos
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
