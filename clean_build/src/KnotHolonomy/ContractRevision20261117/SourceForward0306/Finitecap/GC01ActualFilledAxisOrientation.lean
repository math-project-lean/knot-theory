import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualAxisOrientedOverlap
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 300000
open Set Function Topology Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapNormalCharts SourceActualCapLocalNativeTube
open SourceCapNativeTubeDiffeomorph SourceCapHalfspaceModel SourceCapFullModelDiffeomorph
open SourceCapFilledChartedSpace SourceCapSmoothChartReadback
open SourceCapNativeChartSmoothTransition SourceCapAxisChartCompatibility

/-- The actual retained filled-axis overlap, with the actual original chart
source restriction, consumes the proved native nonlinear orientation law. -/
theorem actualFilledAxisTransition_calibrated_positive (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p q : CapSurface x) (z : EuclideanHalfSpace 4)
    (hz : z ∈ ((capFilledAxisChart x d n hn p).symm.trans
      (capFilledAxisChart x d n hn q)).source) :
    let a := (capFullModelChart x d p).symm z
    0 < actualAxisChartCalibration x d n q (capNativeChartTransition x d n hn p q a) *
      (mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4)
        ((capFilledAxisChart x d n hn p).symm.trans (capFilledAxisChart x d n hn q)) z).toLinearMap.det *
      actualAxisChartCalibration x d n p a := by
  let a : CapSmoothFullDomain x d p := (capFullModelChart x d p).symm z
  have ha : a ∈ (capNativeChartTransition x d n hn p q).source := ⟨hz.1.2,hz.2.1⟩
  have hp := actualAxisModel_calibrated_positive x d n hn p q a ha
  have hi : capFullModelEmbedding x d p a = z := (capFullModelChart x d p).right_inv hz.1.1
  have he : (actualAxisModelLinear x d n hn p q a).det =
      (mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4)
        ((capFilledAxisChart x d n hn p).symm.trans (capFilledAxisChart x d n hn q)) z).toLinearMap.det := by
    unfold actualAxisModelLinear
    exact congrArg (fun w => (mfderiv (modelWithCornersEuclideanHalfSpace 4)
      (modelWithCornersEuclideanHalfSpace 4)
      (capAxisCoordinatePartialDiffeomorph x d n hn p q) w).toLinearMap.det) hi
  exact he ▸ hp

#print axioms actualFilledAxisTransition_calibrated_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
