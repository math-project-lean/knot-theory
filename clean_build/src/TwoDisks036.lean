import SheetOrigin036
import PoleSummation036
import PatchIndex036
import TopTest036
import NativeHomotopy036
import GridTests036
import TraceTerms036
import JoinedCells036
import SmoothPrimitive036
import AxisTranslation036
import SliceFrame036
import ConeDegree036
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

open SourceCapClockwiseDeck SourceActualCapMembraneCycle
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (e f : CapSlitCoverFiber x d n) {p q : CapSurface x} (γ : Path p p) (η : Path q q)
local notation "amp₀" => (capIntersectionAmplitude x d)
local notation "φ₀" => (capFiniteAngularSphereMap x d n hn e amp₀
  (capIntersectionAmplitude_pos x d) (capIntersectionAmplitude_bound x d) γ)
local notation "ψ₀" => (capFiniteAngularSphereMap x d n hn f (2 * amp₀)
  (capIntersectionDouble_pos x d) (capIntersectionDouble_bound x d) η)

def diskPiece (a : ℝ) (b : Bool) (L : E4 →L[ℝ] ℂ) : C(E4,↥OriginBall) :=
  (smallAngularDisk x d (capFiniteBodyOffset a b) (capOriginalInteriorCircle x d γ)).comp
    ⟨fun v => diskPart (L v),diskPart_continuous.comp L.continuous⟩

theorem diskPiece_zero (a : ℝ) (b : Bool) (L : E4 →L[ℝ] ℂ) : (diskPiece x d γ a b L 0).val = 0 := by
  let u := diskPart (L 0)
  have h : u.val = 0 := (diskPart_zero _).mpr (map_zero L)
  change (1/4:ℝ) • SourceCircleRadialCone.circleRadialCone
    (capAngularSphereLoop x d (capFiniteBodyOffset a b) (capOriginalInteriorCircle x d γ)) u.val = 0
  rw [h]
  simp [SourceCircleRadialCone.circleRadialCone]

theorem diskPiece_diff (b c : Bool) (r : ℕ) (j : CapSlitCoverFiber x d r) :
    ∀ᶠ v in 𝓝 (0:E4), coneDiff x d γ η b c v =
      (diskPiece x d η (2*amp₀) c rightC v).val - (diskPiece x d γ amp₀ b leftC v).val := by
  have h₁ : ∀ᶠ v in 𝓝 (0:E4), ‖leftC v‖ < 1 :=
    leftC.continuous.continuousAt.norm.eventually (gt_mem_nhds (by simp))
  have h₂ : ∀ᶠ v in 𝓝 (0:E4), ‖rightC v‖ < 1 :=
    rightC.continuous.continuousAt.norm.eventually (gt_mem_nhds (by simp))
  filter_upwards [h₁,h₂] with v hv hw
  have he := polar_value x d γ η r j b c (diskPart (leftC v)) (diskPart (rightC v))
  rw [diskPart_val _ hv,diskPart_val _ hw] at he
  exact (coneDiff_read x d γ η b c v).trans he

theorem slit_inj : Function.Injective (capClockwiseSlitIndex x d n) := by
  intro i j h
  exact Subtype.ext ((capClockwiseDeck x d n).injective (congrArg Subtype.val h))

#print axioms diskPiece
#print axioms diskPiece_zero
#print axioms diskPiece_diff
#print axioms slit_inj
end Knot036.Membrane
end
