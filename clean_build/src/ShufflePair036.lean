import K036IncomingRetainedTensor
import FlatSourceDeckObservation036
import K036CylinderIncoming
import NeutralOp036
import RecoverSource036
import CapClosedOutside
import EraseActual
import IncomingCapGap
import PhysicalMixed
import DualColumn
import ExactPole036
import RecoverTarget036
import OppositeExact036
import ClosedIntersection036
import SheetOrbit036
import ClearSheet036
import FoldSheet036
import RowsIntegrable036
import TwoCurlRows036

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
local notation "Σ₂" => (↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))

@[reducible] private def sphereTopologyM : TopologicalSpace TauCeti.Sphere2 :=
  inferInstanceAs (TopologicalSpace ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
@[reducible] private def coreTopologyM (x : TargetSpectralPoint) (d : SourceWorkingDisk x) :
    TopologicalSpace (CapInteriorCore x d) :=
  inferInstanceAs (TopologicalSpace ↥(SourceIntrinsicCollarClamp.capClampCore x d))

attribute [local instance] sphereTopologyM coreTopologyM

local notation "Ω" => (Σ₂ × Σ₂)
open P040Sphere

open SourceCapClockwiseDeck SourceActualCapMembraneCycle
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (e f : CapSlitCoverFiber x d n) {p q : CapSurface x} (γ : Path p p) (η : Path q q)
local notation "Y₀" => (doubleTop x d n hn)
local notation "amp₀" => (capIntersectionAmplitude x d)
local notation "K₀" => (coincidences x d n hn e f γ η)
local notation "φ₀" => (capFiniteAngularSphereMap x d n hn e amp₀
  (capIntersectionAmplitude_pos x d) (capIntersectionAmplitude_bound x d) γ)
local notation "ψ₀" => (capFiniteAngularSphereMap x d n hn f (2 * amp₀)
  (capIntersectionDouble_pos x d) (capIntersectionDouble_bound x d) η)

local notation "P₀" => (pairMap x d n hn e f γ η)
local notation "J₀" => (pair_avoid x d n hn e f γ η)
local notation "A₀" => (supportMap coeff 4 K₀ actualDiagonal P₀ J₀)
variable (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "τ₀" => (originalAmbientThomEvaluation x d n hn raw)
local notation "T₀" => (TopCat.of Σ₂)
local notation "s₀" => (originalSphereChain)
local notation "c₀" => (absoluteShuffleClass22 T₀ T₀ s₀ s₀ originalSphereChain_closed originalSphereChain_closed)
open scoped Classical

open TE03.PureAW

theorem shuffled_pairing :
    (τ₀ (A₀ ((absoluteRestriction Ω 4 K₀).hom c₀)) : ℂ) =
      originalIntersectionPairing x d n hn
        ((HomologicalComplex.homologyMap (qPush (TopCat.ofHom (firstMap x d n hn e γ))) 2).hom
          DG08.currentPositiveSphereGenerator)
        ((HomologicalComplex.homologyMap (qPush (TopCat.ofHom (secondMap x d n hn f η))) 2).hom
          DG08.currentPositiveSphereGenerator) := by
  let a := TopCat.ofHom (firstMap x d n hn e γ)
  let b := TopCat.ofHom (secondMap x d n hn f η)
  have hs := absoluteRestriction_support_natural (TopCat.of Ω) (TopCat.of (Y₀ × Y₀))
    K₀ actualDiagonal P₀ J₀ 4 c₀
  have hnat := absoluteShuffleClass22_natural a b s₀ s₀ originalSphereChain_closed originalSphereChain_closed
  change (HomologicalComplex.homologyMap (qPush (TopCat.ofHom P₀)) 4).hom c₀ = _ at hnat
  rw [hnat] at hs
  have hp := originalAmbientThom_pairing x d n hn raw
    (((originalChainPush a).f 2).hom s₀)
    (((originalChainPush b).f 2).hom s₀)
    (absolute_push_closed a 1 s₀ originalSphereChain_closed) (absolute_push_closed b 1 s₀ originalSphereChain_closed)
  have hm := (congrArg (fun q : ℚ => (q:ℂ)) (congrArg τ₀ hs)).trans hp
  have hx : absoluteCycleClass T₀ 1 s₀ originalSphereChain_closed =
      DG08.currentPositiveSphereGenerator := originalSphereChain_class
  rw [←absoluteCycleClass_push a 1 s₀ originalSphereChain_closed,←absoluteCycleClass_push b 1 s₀ originalSphereChain_closed,hx] at hm
  exact hm

#print axioms shuffled_pairing
end Knot036.Membrane
end
