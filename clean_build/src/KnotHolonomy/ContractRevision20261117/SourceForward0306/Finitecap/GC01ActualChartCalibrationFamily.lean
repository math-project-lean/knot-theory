import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualCoverCalibrationContinuity
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualAxisCalibrationContinuity
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualFilledAxisOrientation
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
open SourceCapFilledChartedSpace SourceCapSmoothChartReadback
open SourceCapNativeChartSmoothTransition SourceCapAxisChartCompatibility


open SourceCapAxisCoverCompatibility

open SourceActualCapCyclicCover SourceCapCoverChartReadback SourceActualBallSmoothAtlas




def actualFilledCoordinateCalibration (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ)
    (i : CapFilledCarrier x d n) (z : EuclideanHalfSpace 4) : ℝ :=
  match i with
  | .inl e => actualCoverChartCalibration x d n e ((capFilledCoverChart x d n e).symm z)
  | .inr p => actualAxisChartCalibration x d n p ((capFullModelChart x d p).symm z)

theorem actualAxisChartCalibration_sq (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (p : CapSurface x)
    (a : CapSmoothFullDomain x d p) : actualAxisChartCalibration x d n p a ^ 2 = 1 := by
  unfold actualAxisChartCalibration actualFilledChartCalibration actualTubeAmbientCalibration
  rw [mul_pow,jacobianCalibration_sq,jacobianCalibration_sq]
  norm_num

theorem actualFilledCoordinateCalibration_sq (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ)
    (i : CapFilledCarrier x d n) (z : EuclideanHalfSpace 4) :
    actualFilledCoordinateCalibration x d n i z ^ 2 = 1 := by
  cases i with
  | inl e => exact jacobianCalibration_sq _
  | inr p => exact actualAxisChartCalibration_sq x d n p _

theorem actualFilledCoordinateCalibration_locallyConstant (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (i : CapFilledCarrier x d n) (z : EuclideanHalfSpace 4)
    (hz : z ∈ (capFilledChartAt x d n hn i).target) :
    ∀ᶠ y in 𝓝 z, actualFilledCoordinateCalibration x d n i y =
      actualFilledCoordinateCalibration x d n i z := by
  cases i with
  | inl e => exact actualCoverChartCalibration_locallyConstant x d n e z hz
  | inr p =>
    have hs : z ∈ (capFullModelChart x d p).target := by
      change z ∈ (capFilledAxisChart x d n hn p).target at hz
      rwa [capFilledAxisChart_target] at hz
    have hc := ((capFullModelChart_inverse_smoothOn x d p z hs).contMDiffAt
      ((capFullModelChart x d p).open_target.mem_nhds hs)).continuousAt
    exact hc.eventually (actualAxisChartCalibration_locallyConstant x d n p _)

theorem actualAxisAxis_inverseModel_readback (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p q : CapSurface x) (z : EuclideanHalfSpace 4)
    (hz : z ∈ ((capFilledAxisChart x d n hn p).symm.trans (capFilledAxisChart x d n hn q)).source) :
    (capFullModelChart x d q).symm
      (((capFilledAxisChart x d n hn p).symm.trans (capFilledAxisChart x d n hn q)) z) =
    capNativeChartTransition x d n hn p q ((capFullModelChart x d p).symm z) := by
  let a : CapSmoothFullDomain x d p := (capFullModelChart x d p).symm z
  have hi : capFullModelEmbedding x d p a = z := (capFullModelChart x d p).right_inv hz.1.1
  have hread := actualAxisModel_native_readback x d n hn p q a
  have hval := (congrArg (capAxisCoordinatePartialDiffeomorph x d n hn p q) hi).symm.trans hread
  have hq : capNativeChartTransition x d n hn p q a ∈ (capFullModelChart x d q).source := by
    rw [capFullModelChart_source]
    trivial
  exact (congrArg (capFullModelChart x d q).symm hval).trans
    ((capFullModelChart x d q).left_inv hq)

#print axioms actualFilledCoordinateCalibration_sq
#print axioms actualFilledCoordinateCalibration_locallyConstant
#print axioms actualAxisAxis_inverseModel_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
