import TwelvePrimal
import OutgoingRetainedBand
import TwinSquare
import OriginalPhysicalSquare
import TrivialKernel036
import SlidePoint036
import SignedWedge036
import AngularLocations036
import AbsolutePair036
import ChangeMark036
import LiftingForms036
import OneTest036
import SurfaceJoin036
import SectionPath036
import ClassEquivalence036
import ClockNormalization036
import ComposeGerms036
import PolarReference036
import ProjectedWedge036
import NativeChain036
import SurfaceRep036
import TestCoefficient036
import RawSquare036
import RawTest036
import TopPatch036
import TwoThom036
import OriginShift036
import ModelPairing036
import TwoLinearAction036
import PolarLifting036
import CrossInduction036
import CastTwo036
import FrameMarked036
import AngularLeg036
import UnitCup036
import ChartRay036
import ChartDivergence036
import ExceptionalMatrix036
import RealTopCup036
import RationalAW036
import BallAngles036
import RatKronecker036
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


open SourceCapFilledChartedSpace SourceActualCapInteriorModel SourceActualCapInteriorMembership
open SourceCapOriginBall SourceActualCapSlitSheets SourceActualBallSmoothAtlas
open KnotHolonomy.Geometry.SeifertRadialPushIn
open scoped Manifold
variable (e : CapSlitCoverFiber x d n)
local notation "o₀" => (capCoverInclusion x d n e.val)
local notation "k₀" => (Sum.inl (true,o₀) : ActualDoubleGenerator x d n hn)

def sheetInc : C(↥OriginBall, Y₀) :=
  ⟨fun v => I₀ ((originBallSheet x d n e).toFun v),
    (GC01.inclusion_continuous B₀ true).comp (originBallSheet x d n e).continuous⟩

theorem sheet_injective : Function.Injective (sheetInc x d n hn e) := by
  intro u v h
  have he : (originBallSheet x d n e).toFun u = (originBallSheet x d n e).toFun v :=
    (GC01.inclusion_injective B₀ true) h
  exact Subtype.ext ((originBallSheet_projection x d n e u).symm.trans
    ((congrArg (fun z => (capBranchedProjection x d n z).val) he).trans
      (originBallSheet_projection x d n e v)))

theorem sheet_origin : (originBallSheet x d n e).toFun (intoOrigin 0) = o₀ := by
  have h : intoOrigin 0 = (⟨0, by norm_num [OriginBall, Metric.mem_ball]⟩ : ↥OriginBall) :=
    Subtype.ext ((intoOrigin_zero 0).mpr rfl)
  rw [h]
  exact originBallSheet_zero x d n e

theorem sheet_zero_base : (capBranchedProjection x d n o₀).val = 0 := by
  have h := originBallSheet_projection x d n e (intoOrigin 0)
  exact ((congrArg (fun q => (capBranchedProjection x d n q).val)
    (sheet_origin x d n e)).symm.trans h).trans ((intoOrigin_zero 0).mpr rfl)

theorem sheet_interior : o₀ ∉ B₀ := by
  have h : ‖(capBranchedProjection x d n o₀).val‖ < 1 := by
    rw [sheet_zero_base,norm_zero]
    exact zero_lt_one
  exact fun hbad => hbad (capInteriorOpen_of_norm_lt_one x d n hn o₀ h)

theorem sheet_source : I₀ o₀ ∈ (G₀ k₀).source := by
  rw [canonicalDoubleGenerators_interior]
  exact actualDoubleInteriorChart_center x d n hn true o₀ (sheet_interior x d n hn e)

#print axioms sheetInc
#print axioms sheet_injective
#print axioms sheet_origin
#print axioms sheet_zero_base
#print axioms sheet_interior
#print axioms sheet_source
end Knot036.Membrane
end
