import K036CapDiagonalIncoming
import K036CapDiagonalOutgoing
import K036SourceExtensionality
import K036CompactDiagonal
import OutgoingMass
import LeftBackEnergy
import SliceGreen036
import CoordinateSymbol
import AddedMove
import SignedGerm036
import ClosedCoreDiagonal
import PeriodExact036
import PeriodSum036
import PositiveChart036
import RationalAbs036
import TwoLog036
import MiddleSign036
import RationalReps036
import CastRead036
import RawTests036
import ThomSign036
import ChainSupport036
import ConeRegularSite036
import SurfaceMarks036
import TopAdditive036
import FinitePositive036
import CoherentSign036
import LiftIndependence036
import SmallPrism036
import PrismAffine036
import VolumeWitness036
import TestDensity036
import PairRepresentative036
import SquareRead036
import SheetOrigin036
import SegmentEdge036
import LegGeometry036
import PolarSlide036
import TestStokes036
import NativeDifferential036
import NativeStokes036
import GaussDegree036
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

def sheetSign : ℝ := actualDoubleGeneratorCalibration x d n hn k₀ (G₀ k₀ (I₀ o₀))

theorem sheet_sign_sq : sheetSign x d n hn e ^ 2 = 1 := law₀.2.1 k₀ _

theorem sheet_sign_read : sheetSign x d n hn e = actualBallChartCalibration b₀ 0 := by
  letI := capFilledChartedSpace x d n hn
  refine (canonicalInteriorCalibration_eq x d n hn o₀ (sheet_interior x d n hn e)).trans ?_
  let H := modelWithCornersEuclideanHalfSpace 4
  let a := capFilledCoverChart x d n e.val
  change actualFilledCoordinateCalibration x d n o₀ (H.symm (H (a o₀))) = _
  rw [H.left_inv]
  change actualCoverChartCalibration x d n e.val (a.symm (a o₀)) = _
  rw [a.left_inv (capFilledCoverChart_mem_source x d n _)]
  change actualBallChartCalibration b₀ (capBranchedProjection x d n o₀).val = _
  rw [sheet_zero_base]

theorem sheet_coords_near :
    ∀ᶠ v in 𝓝 (0:E4),
      (G₀ k₀) (sheetInc x d n hn e (intoOrigin v)) =
      tangentNormalSplit4 ((actualBallAmbientChart b₀).ambient v) := by
  letI := capFilledChartedSpace x d n hn
  let H := modelWithCornersEuclideanHalfSpace 4
  let a := capFilledCoverChart x d n e.val
  let j : C(E4,CapFilledCarrier x d n) := (originBallSheet x d n e).comp intoOrigin
  have ha : j 0 ∈ a.source := by
    rw [show j 0 = o₀ from sheet_origin x d n e]
    exact capFilledCoverChart_mem_source x d n _
  have h : ∀ᶠ v in 𝓝 (0:E4), j v ∈ a.source := (a.open_source.preimage j.continuous).mem_nhds ha
  have hv : ∀ᶠ v in 𝓝 (0:E4), ‖v‖ < 1/4 :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds (by norm_num)
  filter_upwards [h,hv] with v h1 h2
  have h3 : (capBranchedProjection x d n (j v)).val = v :=
    (originBallSheet_projection x d n e _).trans (intoOrigin_val v h2)
  have h4 : j v ∉ B₀ := by
    have hw : ‖(capBranchedProjection x d n (j v)).val‖ < 1 := by rw [h3]; linarith
    exact fun hbad => hbad (capInteriorOpen_of_norm_lt_one x d n hn (j v) hw)
  rw [canonicalDoubleGenerators_interior]
  refine (actualDoubleInteriorChart_forward x d n hn true o₀ (j v) ⟨h1,h4⟩).trans ?_
  apply congrArg tangentNormalSplit4
  have h5 : H (a (j v)) = (actualBallAmbientChart b₀).ambient
      (capBranchedProjection x d n (a.symm (a (j v)))).val :=
    actualCoverChart_model_base_readback x d n e.val _ (a.map_source h1)
  rw [a.left_inv h1,h3] at h5
  exact h5

#print axioms sheetSign
#print axioms sheet_sign_sq
#print axioms sheet_sign_read
#print axioms sheet_coords_near
end Knot036.Membrane
end
