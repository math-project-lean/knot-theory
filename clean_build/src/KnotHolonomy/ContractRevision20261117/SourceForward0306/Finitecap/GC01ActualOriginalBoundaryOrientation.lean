import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualBoundaryDeterminantFactor
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualOriginalSignedAtlas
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





open SourceCapCoverAxisCompatibility




/- Exact original boundary derivative is the tangential restriction of the
actual original full-chart derivative. The identity is proved by differentiating
the original coordinate readback, not by choosing an abstract isomorphism. -/



/-- Normal-first induced sign on the actual original three-dimensional
boundary chart; no physical incoming/outgoing epsilon is reassigned here. -/
def actualBoundaryCoordinateCalibration (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : actualBoundary x d n hn) (u : Fin 3 → ℝ) : ℝ :=
  actualFilledCoordinateCalibration x d n p.val (actualBoundaryModelInsert u)

theorem actualBoundaryCoordinateCalibration_sq (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : actualBoundary x d n hn) (u : Fin 3 → ℝ) :
    actualBoundaryCoordinateCalibration x d n hn p u ^ 2 = 1 :=
  actualFilledCoordinateCalibration_sq x d n p.val _

theorem actualBoundaryCoordinateCalibration_locallyConstant (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : actualBoundary x d n hn) (u : Fin 3 → ℝ)
    (hu : u ∈ (actualBoundaryPartialChart x d n hn p).target) :
    ∀ᶠ v in 𝓝 u, actualBoundaryCoordinateCalibration x d n hn p v =
      actualBoundaryCoordinateCalibration x d n hn p u := by
  letI := capFilledChartedSpace x d n hn
  let I := modelWithCornersEuclideanHalfSpace 4
  have ht := actualBoundaryPartialChart_target_insert x d n hn p u hu
  have hi : I.symm (tangentialInsertCLM4 u) = actualBoundaryModelInsert u :=
    I.left_inv (actualBoundaryModelInsert u)
  have htarget : actualBoundaryModelInsert u ∈ (capFilledChartAt x d n hn p.val).target :=
    (congrArg (fun z => z ∈ (capFilledChartAt x d n hn p.val).target) hi).mp ht.2
  exact actualBoundaryModelInsert_smooth.continuous.continuousAt.eventually
    (actualFilledCoordinateCalibration_locallyConstant x d n hn p.val _ htarget)

theorem actualBoundaryTransition_calibrated_positive (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p q : actualBoundary x d n hn) (u : Fin 3 → ℝ)
    (hu : u ∈ ((actualBoundaryPartialChart x d n hn p).symm.trans
      (actualBoundaryPartialChart x d n hn q)).source) :
    let B := (actualBoundaryPartialChart x d n hn p).symm.trans (actualBoundaryPartialChart x d n hn q)
    0 < actualBoundaryCoordinateCalibration x d n hn q (B u) *
      (fderiv ℝ B u).toLinearMap.det * actualBoundaryCoordinateCalibration x d n hn p u := by
  let I := modelWithCornersEuclideanHalfSpace 4
  let T := (capFilledChartAt x d n hn p.val).symm.trans (capFilledChartAt x d n hn q.val)
  let B := (actualBoundaryPartialChart x d n hn p).symm.trans (actualBoundaryPartialChart x d n hn q)
  let cp := actualBoundaryCoordinateCalibration x d n hn p u
  let cq := actualBoundaryCoordinateCalibration x d n hn q (B u)
  let a := actualHalfspaceJacobianMatrix T (actualBoundaryModelInsert u) 0 0
  let k := (fderiv ℝ B u).toLinearMap.det
  have hs := actualBoundaryTransition_full_source x d n hn p q u hu
  have hp := actualFilledChartAt_calibrated_positive x d n hn p.val q.val (actualBoundaryModelInsert u) hs
  have he := congrArg (fun z : EuclideanHalfSpace 4 =>
    actualFilledCoordinateCalibration x d n q.val z *
      (mfderiv I I T (actualBoundaryModelInsert u)).toLinearMap.det * cp)
    (actualBoundaryTransition_full_value x d n hn p q u hu)
  have hp' : 0 < cq * (mfderiv I I T (actualBoundaryModelInsert u)).toLinearMap.det * cp :=
    lt_of_lt_of_eq hp he
  have hf := congrArg (fun r : ℝ => cq*r*cp) (actualBoundaryTransition_det_factor x d n hn p q u hu)
  exact calibrated_boundary_minor_positive cp cq a k
    (actualBoundaryTransition_normal_positive x d n hn p q u hu) (lt_of_lt_of_eq hp' hf)

#print axioms actualBoundaryCoordinateCalibration_sq
#print axioms actualBoundaryCoordinateCalibration_locallyConstant
#print axioms actualBoundaryTransition_calibrated_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
