import MakeScalar036
import ThreeTest036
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

open SourceOriginalCubePunctureChains001
local instance : TopologicalSpace OriginalPuncture :=
  inferInstanceAs (TopologicalSpace ↥originalPunctureSet)
local notation "K" => chainComplexQ (Circle × Circle)
local notation "R" => rationalCoefficient
local notation "r" => originalSquareProductTorusMap
local notation "g" => originalTorusCircleMap
local notation "y" => originalCubeUVPositiveCycleQ
local notation "v" => originalTorus2CycleQ
local notation "w" => integralElementQ 3 originalRadialClockTorusBoundaryI
local notation "Hr" => HomologicalComplex.homologyMap (chainMap (r)) 2
local notation "Hg" => HomologicalComplex.homologyMap (chainMap (g)) 2

theorem clock_boundary :
    (w) ≫ (K).d 3 2 =
    originalCubeUVChainQ ≫ (chainMap (r)).f 2 - originalTorus2ChainQ ≫ (chainMap (g)).f 2 := by
  have h1 := integralElementQ_boundary 2 originalRadialClockTorusBoundaryI
  rw [originalRadialClockTorusBoundaryI_boundary, integralElementQ_sub,
    ← integralElementQ_naturality, originalCircleTorus_product_rational_chain] at h1
  exact h1

theorem clock_classes :
    (y) ≫ (chainComplexQ ↑(U ∩ V)).homologyπ 2 ≫ (Hr) =
      originalTorus2ClassMapQ ≫ (Hg) := by
  have h : (y) ≫ HomologicalComplex.cyclesMap (chainMap (r)) 2 -
      (v) ≫ HomologicalComplex.cyclesMap (chainMap (g)) 2 = (w) ≫ (K).toCycles 3 2 := by
    apply (cancel_mono ((K).iCycles 2)).mp
    rw [Preadditive.sub_comp, Category.assoc, Category.assoc, Category.assoc,
      HomologicalComplex.cyclesMap_i,HomologicalComplex.cyclesMap_i, HomologicalComplex.toCycles_i,
      ← Category.assoc,originalCubeUVPositiveCycleQ_i,← Category.assoc (v),
      originalTorus2CycleQ_iCycles,clock_boundary]
  change _ = ((v) ≫ _ ) ≫ (Hg)
  rw [Category.assoc,HomologicalComplex.homologyπ_naturality,HomologicalComplex.homologyπ_naturality,
    ← Category.assoc,← Category.assoc]
  exact sub_eq_zero.mp (by rw [← Preadditive.sub_comp,h,Category.assoc,
    HomologicalComplex.toCycles_comp_homologyπ,Limits.comp_zero])

theorem clock_normal :
    (complexRelativeToTorus (R)).hom originalComplexCubeFourClassQ =
      -originalCircleTorus2ClassQ := by
  have h := ConcreteCategory.congr_hom clock_classes (ULift.up (1:ℚ))
  refine originalComplexCubeFourClassQ_torus_value.trans ?_
  exact congrArg Neg.neg h

#print axioms clock_boundary
#print axioms clock_classes
#print axioms clock_normal
end Knot036.Membrane
end
