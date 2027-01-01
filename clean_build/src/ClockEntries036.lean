import SheetNeighbors036
import CapGram036
import CapExtension036
import FlatDualColumn036
import NumberedPole036
import FlatDeckIdentity036
import PhysicalNatural036
import PulledOperator036
import TangentRead036
import LinearNeutral036
import ConeSlope036
import AngularPairing036

universe uRaw36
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
local notation "l₁" => (currentOriginalOrderedSurfaceLoop x)
local notation "cw₁" => (capClockwiseSlitIndex x d n)

local notation "U₂" => ((awQChains (capTop x d n)).homology 2)


local notation "E₃" => (fun j i => currentFilledComplexMembrane x d n hn j i)
local notation "Q₃" => (Qform x d n hn)
local notation "K₃" => (fun (j : CapSlitCoverFiber x d n) (i : Fin 2) =>
    extendCap x d n (capCycle x d n hn j (l₁ i)))
local notation "W₃" => (fun i j => (sourceW x i j : ℂ))
open scoped Classical

theorem neg_coefficient (u : U₂) :
    extendCap x d n (-u) = - extendCap x d n u := by
  unfold extendCap
  rw [TensorProduct.tmul_neg,map_neg]

theorem two_entries (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega) (h : ActualPairingRealizationGoal)
    (e f : CapSlitCoverFiber x d n) (i l : Fin 2) :
    Q₃ (K₃ e i) (K₃ f l) =
    (if e = f then W₃ i l + W₃ l i else 0) -
      (if e = cw₁ f then W₃ i l else 0) -
      (if cw₁ e = f then W₃ l i else 0) := by
  have he := angular_pairing x d n hn e f (l₁ i) (l₁ l) raw h
  refine (Qform_eq x d n hn _ _).trans
    ((extend_same x d n hn (capCycle x d n hn e (l₁ i)) (capCycle x d n hn f (l₁ l))).trans (he.trans ?_))
  simp only [basis_read, Bool.false_eq_true, if_false, if_true]
  split_ifs <;> push_cast <;> ring

theorem same_entry (j : Fin n) (i : Fin 2) (hj : 0 < j.val) (hk : sourceNormalSign x d = 1) :
    K₃ (φ₁ j) i = E₃ j i := by
  dsimp only
  rw [numbered_positive x d n hn j i hj hk]
  rfl

theorem reverse_entry (j : Fin n) (i : Fin 2) (hj : 0 < j.val) (hk : sourceNormalSign x d = -1) :
    K₃ (φ₁ (prev₁ j)) i = - E₃ j i := by
  dsimp only
  rw [numbered_negative x d n hn j i hj hk,neg_coefficient]
  rfl

#print axioms neg_coefficient
#print axioms two_entries
#print axioms same_entry
#print axioms reverse_entry
end Knot036.Membrane
end
