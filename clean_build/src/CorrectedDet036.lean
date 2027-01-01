import SC25CanonicalInteriorSign
import SC25CanonicalClassIdentification
import MakeScalar036
import ThreeTest036
import P040MP07SignedPairing
import StarSlots036
import RetainedLift
import VerticalPart036
import FlatSourceMatch036
import GradientReading036
import FlatClosedSourceFrame036
import RetainedClosedIntegral
import RetainedEndIntegral
import PhysicalControls
import TargetReading036
import OriginalSamples
import RightCapTarget
import ReverseCapBound
import CapSamples
import RankTurn
import ClosedTargetFrame
import IncomingWeighted
import IncomingProjected
import OutgoingProjected
import OutgoingWeighted
import BothSlices
import AddedData
import FlatClosedTargetFrame036
import FlatBothSlices036
import CapTangentSquare
import OrdinaryProjected
import OutgoingCentre
import FlatSlots
import IncomingSlots
import OutgoingZone
import OutgoingSlots
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000
set_option synthInstance.maxHeartbeats 340000
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false
namespace Knot036.Membrane
open CategoryTheory CategoryTheory.Limits Topology Set Function
open scoped BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass KnotHolonomy.Topology.SingularLoopNaturality
open KnotHolonomy.ProofContracts20261013.Classical
open DifferentialGeometry.Topology
open SourceCapBranchedCarrier SourceActualCapNormalCharts
open SourceCapFiniteLocalNormal SourceCapFiniteRepresentativeLocation SourceCapAngularSphereClass
open SourceCapSmallConePair SourceCapSignedGaussPairing001 SourcePinchedMayerNaturality001
open SourceOriginalCircleTorus001 SourceOriginalRationalTorus001
open SourceIntegralChainQInterface001 SourceOriginalClockProduct001
open SourceOriginalCubeFourClass001 SourceOriginalCubeMayerEvaluation001
open SourceOriginalCubeComplexEvaluation001 SourceAmbientLocalToSphereIso001
open SourceOriginalCubeSphereNormalization001 SourceSquarePositiveClockBoundary001
open SourceCapRawChartPair SourceSphereMembraneCycle001

open KnotHolonomy.Dots.SharedGeometry P040MP07 P040DG11 P040DG11.Coefficient DG01 DG01.RationalCap PD05 PD06 P040DG03 P040DG06 DG07 Metric

open GC01 SourceActualBallSmoothAtlas
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
local notation "RR₄" => ((Fin 3 → ℝ) × ℝ)

def sheetLinear (s : ℝ) : E4 →L[ℝ] E4 :=
  tangentNormalSplit4.symm.toContinuousLinearMap.comp
    ((show RR₄ →L[ℝ] RR₄ from actualPointOrientationCorrection s).comp tangentNormalSplit4.toContinuousLinearMap)

theorem sheetLinear_det (s : ℝ) (hs : s ^ 2 = 1) :
    0 < LinearMap.det (sheetLinear s).toLinearMap * s := by
  let a : RR₄ →L[ℝ] RR₄ := actualPointOrientationCorrection s
  have he : LinearMap.det (sheetLinear s).toLinearMap = LinearMap.det a.toLinearMap :=
    LinearMap.det_conj a.toLinearMap tangentNormalSplit4.symm.toLinearEquiv
  rw [he]
  exact actualPointOrientationCorrection_det_pos s hs

theorem sheet_above (p : ClosedBall4) (h0 : p.val = 0) (s : ℝ) (hs : s ^ 2 = 1)
    (he : s = actualBallChartCalibration p 0) :
    ∃ L : E4 →L[ℝ] E4, 0 < LinearMap.det L.toLinearMap ∧
      HasFDerivAt (fun v : E4 => sheetLinear s ((actualBallAmbientChart p).ambient v)) L 0 := by
  let g : E4 → E4 := (actualBallAmbientChart p).ambient
  have hin : (0:E4) ∈ (actualBallAmbientChart p).ambient.source :=
    Eq.mp (congrArg (fun w : E4 => w ∈ (actualBallAmbientChart p).ambient.source) h0) (actualBallAmbientChart_source p)
  have ha : 0 < s * LinearMap.det (fderiv ℝ g 0).toLinearMap := by
    rw [he]
    exact actualBallChart_calibration_positive p 0 hin
  have hd : DifferentiableAt ℝ g (0:E4) := by
    by_contra h
    rw [fderiv_zero_of_not_differentiableAt h] at ha
    change 0 < s * LinearMap.det (0 : E4 →ₗ[ℝ] E4) at ha
    rw [LinearMap.det_zero' (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis,mul_zero] at ha
    exact (lt_irrefl _ ha)
  refine ⟨(sheetLinear s).comp (fderiv ℝ g 0),?_,(sheetLinear s).hasFDerivAt.comp _ hd.hasFDerivAt⟩
  change 0 < LinearMap.det ((sheetLinear s).toLinearMap.comp (fderiv ℝ g 0).toLinearMap)
  rw [LinearMap.det_comp]
  convert mul_pos (sheetLinear_det s hs) ha using 1
  calc
    _ = LinearMap.det (sheetLinear s).toLinearMap * (s^2) * LinearMap.det (fderiv ℝ g 0).toLinearMap :=
      by rw [hs,mul_one]
    _ = _ := by ring

#print axioms sheetLinear
#print axioms sheetLinear_det
#print axioms sheet_above
end Knot036.Membrane
end
