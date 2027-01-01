import MP05985OrderedThresholdHomotopy
import MP05986ActualNumberedClockV3
import SC36SourceInertia
import AddedCapsRead
import RetainedBackEnergy
import IncomingZone
import TargetMatch
import FlatTargetMatch036
import PositiveSheet036
import CochainOff036
import OrdinaryExtension036
import TopEval036
import PointMultiplicity036
import ClampedSeed036
import ActualCycle036
import ExactPole036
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

open SourceCapAngularNormalBox SourceCapSmallRadialBody SourceActualCapSlitSheets SourceCapOriginBall
open KnotHolonomy.Dots.SharedGeometry

@[reducible] private def sphereTopologyM : TopologicalSpace TauCeti.Sphere2 :=
  inferInstanceAs (TopologicalSpace ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
@[reducible] private def coreTopologyM (x : TargetSpectralPoint) (d : SourceWorkingDisk x) :
    TopologicalSpace (CapInteriorCore x d) :=
  inferInstanceAs (TopologicalSpace ↥(SourceIntrinsicCollarClamp.capClampCore x d))

attribute [local instance] sphereTopologyM coreTopologyM

open P040Sphere

open DG08 CurrentCoefficients MP01Port SC36P035 MP05986
open SourceCapClockwiseDeck SourceCapSourceNormalSign
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open KnotHolonomy.Handoff20261011.IntegralHurewiczPhysicalBasis
open scoped TensorProduct
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
local notation "l₁" => (currentOriginalOrderedSurfaceLoop x)
local notation "cw₁" => (capClockwiseSlitIndex x d n)
local notation "amp₁" => (capIntersectionAmplitude x d)

theorem numbered_same (e : CapSlitCoverFiber x d n) (i : Fin 2) :
    capCycle x d n hn e (l₁ i) =
    (HomologicalComplex.homologyMap (chainMap (forgetActualInterior x d n hn)) 2).hom
      ((currentInteriorAdjacentClass x d n hn (cw₁ e) e
        (MP05982.currentCoreLoop x d (MP05985.originalOrderedCoreCircle x d i))).hom (ULift.up (1:ℚ))) := by
  have hw := MP05982.actualAngular_currentAdjacentClass x d (MP05985.originalOrderedCoreCircle x d i)
    n hn e amp₁ (capIntersectionAmplitude_pos x d) (capIntersectionAmplitude_bound x d)
  have ha := capFiniteAngularSphereClass_original x d n hn e amp₁ (capIntersectionAmplitude_pos x d)
    (capIntersectionAmplitude_bound x d) (l₁ i)
  refine (ConcreteCategory.congr_hom ha.symm (ULift.up (1:ℚ))).trans ?_
  k036_done ConcreteCategory.congr_hom hw (ULift.up (1:ℚ))

#print axioms numbered_same
end Knot036.Membrane
end
