import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.GC01ActualSeamOrientationDerivative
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




/-- Same normal-first original boundary sign, independent of signed time.
The double model is calibrated with the fixed E4-to-tangent/normal split.
No physical cap epsilon or SOURCE sign is changed. -/
def actualSeamCoordinateCalibration (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : actualBoundary x d n hn) (u : (Fin 3 → ℝ) × ℝ) : ℝ :=
  actualBoundaryCoordinateCalibration x d n hn p u.1

theorem actualSeamCoordinateCalibration_sq (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (p : actualBoundary x d n hn) (u : (Fin 3 → ℝ) × ℝ) :
    actualSeamCoordinateCalibration x d n hn p u ^ 2 = 1 :=
  actualBoundaryCoordinateCalibration_sq x d n hn p u.1

theorem actualSeamCoordinateCalibration_locallyConstant (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (U : Set (CapFilledCarrier x d n)) (ε : ℝ) (hU : IsOpen U)
    (e : BoundedHalfProduct (actualBoundary x d n hn) ε ≃ₜ U)
    (he : ∀ z, e z ∈ subsetBoundary (actualBoundary x d n hn) U ↔
      z ∈ boundedHalfBoundary (actualBoundary x d n hn) ε)
    (p : actualBoundary x d n hn) (u : (Fin 3 → ℝ) × ℝ)
    (hu : u ∈ (collarDoubleEuclideanSeam (actualBoundary x d n hn) U ε hU e he p
      (actualBoundaryPartialChart x d n hn p)).target) :
    ∀ᶠ v in 𝓝 u, actualSeamCoordinateCalibration x d n hn p v =
      actualSeamCoordinateCalibration x d n hn p u :=
  continuous_fst.continuousAt.eventually
    (actualBoundaryCoordinateCalibration_locallyConstant x d n hn p u.1 hu.1.1)

/-- Actual seam-seam orientation law including signed time zero. This is
one required part of the double orientation; mixed seam/interior is separate. -/
theorem actualOriginalSeamPair_calibrated_positive (x : TargetSpectralPoint)
    (d : SourceEndpointContracts.SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
    (U : Set (CapFilledCarrier x d n)) (ε : ℝ) (hU : IsOpen U)
    (e : BoundedHalfProduct (actualBoundary x d n hn) ε ≃ₜ U)
    (he : ∀ z, e z ∈ subsetBoundary (actualBoundary x d n hn) U ↔
      z ∈ boundedHalfBoundary (actualBoundary x d n hn) ε)
    (p q : actualBoundary x d n hn) (u : (Fin 3 → ℝ) × ℝ) :
    let C := collarDoubleEuclideanSeam (actualBoundary x d n hn) U ε hU e he p
      (actualBoundaryPartialChart x d n hn p)
    let D := collarDoubleEuclideanSeam (actualBoundary x d n hn) U ε hU e he q
      (actualBoundaryPartialChart x d n hn q)
    u ∈ (C.symm.trans D).source →
      0 < actualSeamCoordinateCalibration x d n hn q (D (C.symm u)) *
        (fderiv ℝ (fun v => D (C.symm v)) u).toLinearMap.det *
        actualSeamCoordinateCalibration x d n hn p u := by
  let C := collarDoubleEuclideanSeam (actualBoundary x d n hn) U ε hU e he p
    (actualBoundaryPartialChart x d n hn p)
  let D := collarDoubleEuclideanSeam (actualBoundary x d n hn) U ε hU e he q
    (actualBoundaryPartialChart x d n hn q)
  let B := (actualBoundaryPartialChart x d n hn p).symm.trans (actualBoundaryPartialChart x d n hn q)
  dsimp only
  intro hu
  have hread := actualOriginalSeamPair_readback x d n hn U ε hU e he p q u hu
  have hp := actualBoundaryTransition_calibrated_positive x d n hn p q u.1 hread.1
  have hd := actualOriginalSeamPair_det x d n hn U ε hU e he p q u hu
  have hedet := congrArg (fun r : ℝ => actualBoundaryCoordinateCalibration x d n hn q (B u.1) *
    r * actualBoundaryCoordinateCalibration x d n hn p u.1) hd.symm
  have hp' : 0 < actualBoundaryCoordinateCalibration x d n hn q (B u.1) *
      (fderiv ℝ (fun v => D (C.symm v)) u).toLinearMap.det *
      actualBoundaryCoordinateCalibration x d n hn p u.1 := lt_of_lt_of_eq hp hedet
  have hcoord := congrArg (fun v : (Fin 3 → ℝ) × ℝ =>
    actualSeamCoordinateCalibration x d n hn q v *
      (fderiv ℝ (fun w => D (C.symm w)) u).toLinearMap.det *
      actualSeamCoordinateCalibration x d n hn p u) hread.2
  exact lt_of_lt_of_eq hp' hcoord.symm

#print axioms actualSeamCoordinateCalibration_sq
#print axioms actualSeamCoordinateCalibration_locallyConstant
#print axioms actualOriginalSeamPair_calibrated_positive
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GC01
