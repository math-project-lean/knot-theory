import K036IncomingMassChart
import CylinderTargetInverse
import RightBackEnergy
import RetainedClosedOutside
import CapClosedSquare
import CorrectedDet036
import LocalGreen036
import SheetCalibrate036
import InteriorClip036
import AxisTranslation036
import TangentEvaluation036
import PureTerms036
import NativeCube036
import OpenComparison036
import ColourPrimitive036
import NormalAxis036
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

open GC01 SC25
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "Y₀" => (doubleTop x d n hn)
local notation "B₀" => (actualBoundary x d n hn)
local notation "I₀" => (GC01.inclusion B₀ true)
local notation "G₀" => (canonicalDoubleGenerators x d n hn)
local notation "law₀" => (canonicalDoubleGenerators_laws x d n hn)


open SourceCapFilledChartedSpace SourceActualCapInteriorModel SourceActualCapInteriorMembership
open SourceCapOriginBall SourceActualCapSlitSheets SourceActualBallSmoothAtlas
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open scoped Manifold
variable (e : CapSlitCoverFiber x d n)
local notation "o₀" => (capCoverInclusion x d n e.val)
local notation "b₀" => ((capCoverBallProjection x d n).toFun e.val)
local notation "k₀" => (Sum.inl (true,o₀) : ActualDoubleGenerator x d n hn)

theorem sheet_pos_deriv :
    let a : OpenPartialHomeomorph (↥Y₀) E4 := correctedGeneratorChart x d n hn G₀ law₀ k₀ (I₀ o₀)
    ∃ L : E4 →L[ℝ] E4, 0 < LinearMap.det L.toLinearMap ∧
      HasFDerivAt (fun v : E4 => a (sheetInc x d n hn e (intoOrigin v))) L 0 := by
  have h0 : (b₀).val = 0 := sheet_zero_base x d n e
  obtain ⟨L,hL,hd⟩ := sheet_above b₀ h0 (sheetSign x d n hn e)
    (sheet_sign_sq x d n hn e) (sheet_sign_read x d n hn e)
  refine ⟨L,hL,hd.congr_of_eventuallyEq ?_⟩
  filter_upwards [sheet_coords_near x d n hn e] with v h
  let f : ((Fin 3 → ℝ) × ℝ) →L[ℝ] ((Fin 3 → ℝ) × ℝ) :=
    actualPointOrientationCorrection (sheetSign x d n hn e)
  exact congrArg (fun w => tangentNormalSplit4.symm (f w)) h

theorem sheet_positive (ha : MapsTo ((sheetInc x d n hn e).comp intoOrigin) {(0:E4)}ᶜ {I₀ o₀}ᶜ) :
    letI : T2Space (↥Y₀) := actualAuxiliaryDouble_hausdorff x d n hn
    supportMap coeff 4 {0} {I₀ o₀} ((sheetInc x d n hn e).comp intoOrigin) ha unitFour =
      chartPointClass (X:=↥Y₀) (E:=E4) 4 (originalPositiveChart x d n hn (I₀ o₀)) (I₀ o₀)
        (originalPositiveChart_mem x d n hn _) PD04.literalFourClass := by
  letI : T2Space (↥Y₀) := actualAuxiliaryDouble_hausdorff x d n hn
  have hz : sheetInc x d n hn e (intoOrigin 0) = I₀ o₀ := congrArg I₀ (sheet_origin x d n e)
  have hi := sheet_source x d n hn e
  have hm := correctedGeneratorChart_mem x d n hn G₀ law₀ k₀ _ hi
  obtain ⟨L,hL,hd⟩ := sheet_pos_deriv x d n hn e
  refine (positive_local (X:=↥Y₀) _ _ ha hz
    (correctedGeneratorChart x d n hn G₀ law₀ k₀ (I₀ o₀)) hm L hL hd).trans ?_
  exact (clip_same x d n hn o₀ (sheet_interior x d n hn e) k₀ hi).symm

#print axioms sheet_pos_deriv
#print axioms sheet_positive
end Knot036.Membrane
end
