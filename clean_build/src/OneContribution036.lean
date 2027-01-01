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
import SheetValue036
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
local notation "F₀" => (coincidences_finite x d n hn e f γ η)
local notation "J₀" => (pair_avoid x d n hn e f γ η)
local notation "A₀" => (supportMap coeff 4 K₀ actualDiagonal P₀ J₀)
variable (raw : ASDSetup.Raw.{uRaw36} d.disk n x.omega)
local notation "τ₀" => (originalAmbientThomEvaluation x d n hn raw)
local notation "T₀" => (TopCat.of Σ₂)
local notation "s₀" => (originalSphereChain)
local notation "c₀" => (absoluteShuffleClass22 T₀ T₀ s₀ s₀ originalSphereChain_closed originalSphereChain_closed)
local notation "Q₀" => (fun b => (↑(capSignedSourceForm x b (loopClassZ γ) (loopClassZ η)) : ℚ))
open scoped Classical
@[reducible] private def sphereT1M : T1Space TauCeti.Sphere2 :=
  inferInstanceAs (T1Space Σ₂)
attribute [local instance] sphereT1M


theorem sheet_difference_value (h : ActualPairingRealizationGoal)
    (b c : Bool) (g : CapSlitCoverFiber x d n)
    (k : C(E4,Y₀ × Y₀))
    (hk : MapsTo k {(0:E4)}ᶜ actualDiagonalᶜ)
    (he : k = shiftPair (sheetInc x d n hn g) (diskPiece x d γ amp₀ b leftC)
             (diskPiece x d η (2*amp₀) c rightC)) :
    τ₀ (supportMap coeff 4 {0} actualDiagonal k hk unitFour) = Q₀ (!c) := by
  letI : T2Space (↥Y₀) := GC01.actualAuxiliaryDouble_hausdorff x d n hn
  subst k
  rw [shift_support _ (sheet_injective x d n hn g) _ _ _ (coneDiff_avoid x d γ η b c)
    (diskPiece_zero x d γ _ _ _) (diskPiece_zero x d η _ _ _) (diskPiece_diff x d γ η b c n g) hk]
  rw [coneDiff_sign x d γ η b c h,map_smul,map_smul,sheet_value,smul_eq_mul,mul_one]

theorem contribution_value [DecidableEq ↥K₀] (h : ActualPairingRealizationGoal) (bc : ↥(sharedSheets x d n e f)) :
    let z := polePairs x d n hn e f γ η bc
    τ₀ (A₀ (finitePointContribution coeff (X:=Ω) 4 K₀ F₀ z
      ((absoluteRestriction Ω 4 {z.val}).hom c₀))) =
    (if bc.val.1 = bc.val.2 then (1:ℚ) else -1) * Q₀ (!bc.val.2) := by
  let z := polePairs x d n hn e f γ η bc
  let σ : ℤ := if bc.val.1 = bc.val.2 then 1 else -1
  obtain ⟨i,hi,h0,hu,he⟩ := pole_param x d n hn e f γ η bc
  have hp : ∀ ha : MapsTo i {(0:E4)}ᶜ {z.val}ᶜ,
      supportMap coeff 4 {0} {z.val} i ha unitFour =
      σ • (absoluteRestriction Ω 4 {z.val}).hom c₀ := by
    intro ha
    exact (hu ha).trans (congrArg (σ • ·) (originalSphereProduct_positive z.val)).symm
  have hsv : σ * σ = 1 := by unfold σ; split <;> norm_num
  have hi' : MapsTo i {(0:E4)}ᶜ (K₀)ᶜ := fun v hv hl => hv ((hi v).mp hl)
  have ht := point_readback (X:=Ω) K₀ F₀ z i hi h0 σ hsv _ hp actualDiagonal P₀ J₀ ((J₀).comp hi')
  have hw := sheet_difference_value x d n hn γ η raw h bc.val.1 bc.val.2
    (capFiniteBodyIndex x d n e bc.val.1) _ ((J₀).comp hi') he
  refine (congrArg τ₀ ht).trans ?_
  rw [map_zsmul,hw]
  by_cases hk : bc.val.1 = bc.val.2 <;> simp [σ, hk]

#print axioms sheet_difference_value
#print axioms contribution_value
end Knot036.Membrane
end
