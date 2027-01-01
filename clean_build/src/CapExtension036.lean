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

local notation "U₂" => ((awQChains (capTop x d n)).homology 2)
local notation "R₂" => ((dualQ (actualCapPair x d n hn)).homology 2)
local notation "h₂" => (PD11.originalPhysicalDuality x d n hn)
local notation "J₂" => ((HomologicalComplex.homologyMap (firstCopyChain x d n hn) 2).hom)
local notation "E₂" => (currentH2CObject (CapFilledCarrier x d n))

def extendCap (c : U₂) : E₂ := (SC20Actual.filledH2CoefficientExtension x d n).hom ((1:ℂ) ⊗ₜ[ℚ] c)

theorem extend_dual (c : R₂) :
    extendCap x d n (h₂ c) = (show (ℂ ⊗[ℚ] ↥R₂) ≃ₗ[ℂ] ↥E₂ from P029SC28.D_Z x d n hn) ((1:ℂ) ⊗ₜ[ℚ] c) := by
  rfl

theorem extend_same (u v : U₂) :
    SC28.Q_Z x d n hn (extendCap x d n u) (extendCap x d n v) =
      originalIntersectionPairing x d n hn (J₂ u) (J₂ v) := by
  have he (w : U₂) : extendCap x d n w = (show (ℂ ⊗[ℚ] ↥R₂) ≃ₗ[ℂ] ↥E₂ from P029SC28.D_Z x d n hn) ((1:ℂ) ⊗ₜ[ℚ] (h₂).symm w) := by
    have hl := extend_dual x d n hn ((h₂).symm w)
    rw [LinearEquiv.apply_symm_apply] at hl
    exact hl
  unfold SC28.Q_Z
  rw [he u,he v]
  let U : ℂ ⊗[ℚ] ↥R₂ := (1:ℂ) ⊗ₜ[ℚ] (h₂).symm u
  let V : ℂ ⊗[ℚ] ↥R₂ := (1:ℂ) ⊗ₜ[ℚ] (h₂).symm v
  refine (P029SC28.Q_Z_D_Z x d n hn U V).trans ?_
  refine (PD12.originalPhysicalHermitian_tmul x d n hn 1 1 ((h₂).symm u) ((h₂).symm v)).trans ?_
  rw [star_one,one_mul,one_mul]
  exact (P040DG07.originalIntersectionPairing_physical x d n hn u v).symm

#print axioms extendCap
#print axioms extend_dual
#print axioms extend_same
end Knot036.Membrane
end
