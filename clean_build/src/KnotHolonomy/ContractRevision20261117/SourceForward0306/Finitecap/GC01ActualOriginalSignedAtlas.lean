import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualChartCalibrationFamily
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualCoverOverlapOrientation
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualReverseMixedOrientation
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





theorem actualFilledChartAt_calibrated_positive (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (i j : CapFilledCarrier x d n) (z : EuclideanHalfSpace 4)
    (hz : z ∈ ((capFilledChartAt x d n hn i).symm.trans (capFilledChartAt x d n hn j)).source) :
    let T := (capFilledChartAt x d n hn i).symm.trans (capFilledChartAt x d n hn j)
    0 < actualFilledCoordinateCalibration x d n j (T z) *
      (mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) T z).toLinearMap.det *
      actualFilledCoordinateCalibration x d n i z := by
  cases i with
  | inl e =>
    cases j with
    | inl f =>
      have hback : (capFilledCoverChart x d n f).symm
          (((capFilledCoverChart x d n e).symm.trans (capFilledCoverChart x d n f)) z) =
          (capFilledCoverChart x d n e).symm z := (capFilledCoverChart x d n f).left_inv hz.2
      have he := congrArg (fun w : CapFilledCarrier x d n =>
        actualCoverChartCalibration x d n f w *
          (mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4)
            ((capFilledCoverChart x d n e).symm.trans (capFilledCoverChart x d n f)) z).toLinearMap.det *
          actualCoverChartCalibration x d n e ((capFilledCoverChart x d n e).symm z)) hback
      exact lt_of_lt_of_eq (actualCoverCoverTransition_calibrated_positive x d n e f z hz) he.symm
    | inr p => exact actualCoverAxisTransition_calibrated_positive x d n hn p e z hz
  | inr p =>
    cases j with
    | inl e =>
      have hback : (capFilledCoverChart x d n e).symm
          (((capFilledAxisChart x d n hn p).symm.trans (capFilledCoverChart x d n e)) z) =
          (capFilledAxisChart x d n hn p).symm z := (capFilledCoverChart x d n e).left_inv hz.2
      have he := congrArg (fun w : CapFilledCarrier x d n =>
        actualCoverChartCalibration x d n e w *
          (mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4)
            ((capFilledAxisChart x d n hn p).symm.trans (capFilledCoverChart x d n e)) z).toLinearMap.det *
          actualAxisChartCalibration x d n p ((capFullModelChart x d p).symm z)) hback
      exact lt_of_lt_of_eq (actualAxisCoverTransition_calibrated_positive x d n hn p e z hz) he.symm
    | inr q =>
      have he := congrArg (fun a : CapSmoothFullDomain x d q =>
        actualAxisChartCalibration x d n q a *
          (mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4)
            ((capFilledAxisChart x d n hn p).symm.trans (capFilledAxisChart x d n hn q)) z).toLinearMap.det *
          actualAxisChartCalibration x d n p ((capFullModelChart x d p).symm z))
        (actualAxisAxis_inverseModel_readback x d n hn p q z hz)
      exact lt_of_lt_of_eq (actualFilledAxisTransition_calibrated_positive x d n hn p q z hz) he.symm

/-- Concrete signed-coordinate description of the canonical orientation on
SAME retained full F atlas. All laws are proved for its original maps. This
is not yet the auxiliary-double orientation or full GC01 completion packet. -/
structure ActualOriginalSignedAtlasData (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) : Prop where
  sign_square : ∀ i z, actualFilledCoordinateCalibration x d n i z ^ 2 = 1
  local_sign : ∀ i z, z ∈ (capFilledChartAt x d n hn i).target →
    ∀ᶠ y in 𝓝 z, actualFilledCoordinateCalibration x d n i y = actualFilledCoordinateCalibration x d n i z
  positive_transition : ∀ i j z,
    z ∈ ((capFilledChartAt x d n hn i).symm.trans (capFilledChartAt x d n hn j)).source →
    let T := (capFilledChartAt x d n hn i).symm.trans (capFilledChartAt x d n hn j)
    0 < actualFilledCoordinateCalibration x d n j (T z) *
      (mfderiv (modelWithCornersEuclideanHalfSpace 4) (modelWithCornersEuclideanHalfSpace 4) T z).toLinearMap.det *
      actualFilledCoordinateCalibration x d n i z

theorem actualOriginalSignedAtlasData (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n) :
    ActualOriginalSignedAtlasData x d n hn where
  sign_square := actualFilledCoordinateCalibration_sq x d n
  local_sign := actualFilledCoordinateCalibration_locallyConstant x d n hn
  positive_transition := actualFilledChartAt_calibrated_positive x d n hn

#print axioms actualFilledChartAt_calibrated_positive
#print axioms actualOriginalSignedAtlasData
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
