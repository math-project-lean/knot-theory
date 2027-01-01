import ClockFourier036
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
local notation "φ₁" => (currentNumberedRadialSheet x d n hn)
local notation "prev₁" => (currentPreviousSheet n)
local notation "cw₁" => (capClockwiseSlitIndex x d n)

theorem sheet_eq_pos [NeZero n] (j k : Fin n) (hk : 0 < k.val) (h : sourceNormalSign x d = 1) :
    φ₁ j = cw₁ (φ₁ k) ↔ j + 1 = k := by
  rw [clockwise_positive_numbered x d n hn k hk h]
  have hp := previous_add_one n hn k hk
  constructor
  · intro he
    rw [(φ₁).injective he]
    exact hp
  · intro he
    exact congrArg φ₁ (add_right_cancel (he.trans hp.symm))

theorem sheet_eq_neg [NeZero n] (j k : Fin n) (hj : 0 < j.val) (hk : 0 < k.val)
    (h : sourceNormalSign x d = -1) :
    φ₁ (prev₁ j) = cw₁ (φ₁ (prev₁ k)) ↔ k + 1 = j := by
  rw [clockwise_negative_numbered x d n hn k hk h]
  have hp := previous_add_one n hn j hj
  constructor
  · intro he
    rw [← (φ₁).injective he]
    exact hp
  · intro he
    exact congrArg φ₁ (add_right_cancel (hp.trans he.symm))

include hn in
theorem prev_eq [NeZero n] (j k : Fin n) (hj : 0 < j.val) (hk : 0 < k.val) :
    prev₁ j = prev₁ k ↔ j = k := by
  constructor
  · intro he
    exact (previous_add_one n hn j hj).symm.trans
      ((congrArg (· + (1:Fin n)) he).trans (previous_add_one n hn k hk))
  · exact congrArg prev₁

#print axioms sheet_eq_pos
#print axioms sheet_eq_neg
#print axioms prev_eq
end Knot036.Membrane
end
