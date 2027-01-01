import K036IncomingMassChart
import CylinderTargetInverse
import RightBackEnergy
import RetainedClosedOutside
import CapClosedSquare
import ReadSupport036
import LocalGreen036
import TangentEvaluation036
import PureTerms036
import NativeCube036
import OpenComparison036
import ColourPrimitive036
import PoleSign036
import TwoDisks036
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

def capLift : C(CapFilledCarrier x d n,Y₀) :=
  ⟨GC01.inclusion (GC01.actualBoundary x d n hn) true, GC01.inclusion_continuous _ _⟩

def firstMap : C(Σ₂,Y₀) := (capLift x d n hn).comp φ₀
def secondMap : C(Σ₂,Y₀) := (capLift x d n hn).comp ψ₀

def pairMap : C(Ω,Y₀ × Y₀) :=
  ⟨fun w => (firstMap x d n hn e γ w.1, secondMap x d n hn f η w.2),
    ((firstMap x d n hn e γ).continuous.comp continuous_fst).prodMk
      ((secondMap x d n hn f η).continuous.comp continuous_snd)⟩

theorem pair_avoid :
    MapsTo (pairMap x d n hn e f γ η) (K₀)ᶜ actualDiagonalᶜ := by
  intro w hw h
  exact hw (GC01.inclusion_injective (GC01.actualBoundary x d n hn) true h)

theorem switch_origin (bc : ↥(sharedSheets x d n e f))
    (i : C(E4,Ω))
    (hf : ∀ v, (φ₀).toFun (i v).1 =
      (capSmallAngularDisk x d n (capFiniteBodyIndex x d n e bc.val.1)
        (capFiniteBodyOffset amp₀ bc.val.1) (capOriginalInteriorCircle x d γ)).toFun (diskPart (leftC v)))
    (hg : ∀ v, (ψ₀).toFun (i v).2 =
      (capSmallAngularDisk x d n (capFiniteBodyIndex x d n f bc.val.2)
        (capFiniteBodyOffset (2 * amp₀) bc.val.2) (capOriginalInteriorCircle x d η)).toFun (diskPart (rightC v))) :
    (pairMap x d n hn e f γ η).comp i =
      shiftPair (sheetInc x d n hn (capFiniteBodyIndex x d n e bc.val.1))
        (diskPiece x d γ amp₀ bc.val.1 leftC) (diskPiece x d η (2 * amp₀) bc.val.2 rightC) := by
  apply ContinuousMap.ext
  intro v
  apply Prod.ext
  · exact congrArg (capLift x d n hn) (hf v)
  · have hs : capFiniteBodyIndex x d n e bc.val.1 = capFiniteBodyIndex x d n f bc.val.2 := bc.property
    have ht := hg v
    rw [← hs] at ht
    exact congrArg (capLift x d n hn) ht

#print axioms capLift
#print axioms firstMap
#print axioms secondMap
#print axioms pairMap
#print axioms pair_avoid
#print axioms switch_origin
end Knot036.Membrane
end
