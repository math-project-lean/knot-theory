import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualBoundaryLiftDerivative
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualOriginalBoundaryOrientation
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
open Set Function Topology Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceCapBranchedCarrier SourceActualCapInteriorModel

/-- Mixed seam to original-interior transition uses the actual native collar
forward map and a fixed copy's signed time. The original boundary inverse,
all overlap domains and the exact resulting native map are matched here. -/




theorem actualBoundaryCalibration_point_readback (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p b : actualBoundary x d n hn)
    (hb : b ∈ (actualBoundaryPartialChart x d n hn p).source) :
    actualBoundaryCoordinateCalibration x d n hn p (actualBoundaryPartialChart x d n hn p b) =
      actualFilledPointCalibration x d n hn p.val b.val := by
  unfold actualFilledPointCalibration actualBoundaryCoordinateCalibration
  rw [actualBoundaryPartialChart_forward_model x d n hn p b hb]

theorem actualBoundaryChangeFull_canonical_positive (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p k : actualBoundary x d n hn) (z : EuclideanSpace ℝ (Fin 4))
    (hz : tangentialProjectCLM4 z ∈ ((actualBoundaryPartialChart x d n hn p).symm.trans
      (actualBoundaryPartialChart x d n hn k)).source) :
    let b := (actualBoundaryPartialChart x d n hn p).symm (tangentialProjectCLM4 z)
    0 < actualFilledPointCalibration x d n hn k.val b.val *
      (fderiv ℝ (actualBoundaryChangeFull x d n hn p k) z).toLinearMap.det *
      actualFilledPointCalibration x d n hn p.val b.val := by
  let b := (actualBoundaryPartialChart x d n hn p).symm (tangentialProjectCLM4 z)
  have hbP := (actualBoundaryPartialChart x d n hn p).map_target hz.1
  have hbK : b ∈ (actualBoundaryPartialChart x d n hn k).source := hz.2
  have hP := actualBoundaryCalibration_point_readback x d n hn p b hbP
  have hK := actualBoundaryCalibration_point_readback x d n hn k b hbK
  have hpinv := (actualBoundaryPartialChart x d n hn p).right_inv hz.1
  have hp := actualBoundaryTransition_calibrated_positive x d n hn p k (tangentialProjectCLM4 z) hz
  have hdet := actualBoundaryChangeFull_det x d n hn p k z hz
  dsimp only at hp ⊢
  rw [←hP,←hK,hpinv,hdet]
  exact hp

#print axioms actualBoundaryCalibration_point_readback
#print axioms actualBoundaryChangeFull_canonical_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
