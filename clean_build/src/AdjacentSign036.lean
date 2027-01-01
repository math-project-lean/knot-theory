import MP05985OrderedThresholdHomotopy
import MP05986ActualNumberedClockV3
import SC25CanonicalInteriorSign
import SC36SourceInertia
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

theorem basis_read (b : Bool) (i j : Fin 2) :
    capSignedSourceForm x b (loopClassZ (l₁ i)) (loopClassZ (l₁ j)) =
      if b = true then sourceW x i j else sourceW x j i := by
  let V := targetCarrierIntegralBasis x.m (by have := x.hm; omega)
  have hl (k : Fin 2) : loopClassZ (l₁ k) = V k :=
    (targetCarrierIntegralBasis_loopClass x.m _ k).symm
  rw [hl,hl,original_kappa_matrix]
  change (Matrix.toBilin V _) _ _ = _
  cases b <;> simp [Matrix.toBilin_apply, Module.Basis.repr_self, Finsupp.single_apply, ite_mul, mul_ite]

theorem adj_neg (e f : CurrentRadialOriginFiber x d n)
    (L : C(Circle,↥(ActualInteriorMouthSource x d))) :
    currentInteriorAdjacentClass x d n hn e f L = - currentInteriorAdjacentClass x d n hn f e L := by
  have ha : currentInteriorAdjacentCycle x d n hn e f L =
      -currentInteriorAdjacentCycle x d n hn f e L := by
    apply (cancel_mono (HomologicalComplex.iCycles (chainComplexQ (ActualCapInterior x d n hn)) 2)).mp
    rw [Preadditive.neg_comp,currentInteriorAdjacentCycle_iCycles,currentInteriorAdjacentCycle_iCycles,neg_sub]
  unfold currentInteriorAdjacentClass
  rw [ha,Preadditive.neg_comp]

#print axioms basis_read
#print axioms adj_neg
end Knot036.Membrane
end
