import K036IncomingDeep
import K036OutgoingDeep
import K036OriginalDiagonal
import K036OutgoingMixed
import K036CapDiagonalIncoming
import K036CapDiagonalOutgoing
import K036SourceExtensionality
import K036CompactDiagonal
import EvalT036
import TwoGauge036
import AbsRead036
import MiddleTrace036
import TopLine036
import SquareLaws036
import TraceInduction036
import PrismLifts036
import OffEvaluation036
import SplitTop036
import RelativeSpan036
import LiftCycle036
import ExtendScalar036
import CompactSimplex036
import ExceptionalSquare036
import PathCochain036
import FlatOneForm036
import SignAt036
import FlatTwoForm036
import BilateralDisk036
import SphereSlope036
import WeakClosure036
import GlobalGerm036
import LegSlide036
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
local notation "Z₂" => (↥ComplexUnitDisk)

@[reducible] private def sphereTopologyM : TopologicalSpace TauCeti.Sphere2 :=
  inferInstanceAs (TopologicalSpace ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
@[reducible] private def coreTopologyM (x : TargetSpectralPoint) (d : SourceWorkingDisk x) :
    TopologicalSpace (CapInteriorCore x d) :=
  inferInstanceAs (TopologicalSpace ↥(SourceIntrinsicCollarClamp.capClampCore x d))

attribute [local instance] sphereTopologyM coreTopologyM

open P040Sphere
variable (F G : C(unitInterval × Z₂, Σ₂)) (b c : Bool)

def tslice (s : unitInterval) : C(E4, Σ₂ × Σ₂) :=
  ⟨fun w => diskPair F G (s,w),
    (diskPair F G).continuous.comp (continuous_const.prodMk continuous_id)⟩

private def packStereo (z : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : E4 :=
  !₂[z.1 0,z.1 1,z.2 0,z.2 1]

private theorem centered_value (p q i j : Σ₂) :
    (actualSourceChart (p,q)) (i,j) =
      packStereo (spherePositiveChart p i, spherePositiveChart q j) -
      packStereo (spherePositiveChart p p, spherePositiveChart q q) :=
  rfl

theorem pole_deriv
    (hF : ∀ u, (F (1,u)).val = poleModel b u.val)
    (hG : ∀ u, (G (1,u)).val = poleModel c u.val) (p q : Σ₂) :
    ∃ L : E4 ≃L[ℝ] E4,
      HasFDerivAt (fun w => actualSourceChart (p,q) (tslice F G 1 w)) L.toContinuousLinearMap 0 ∧
      (SignType.sign (LinearMap.det L.toLinearEquiv.toLinearMap) : ℤ) =
        (if b = c then 1 else -1) := by
  obtain ⟨L,hd,hsg⟩ := stereoPair_deriv b c (slopeSign p) (slopeSign q) (slope_ne _) (slope_ne _)
  let m : E4 := packStereo (spherePositiveChart p p, spherePositiveChart q q)
  refine ⟨L,(hd.sub_const m).congr_of_eventuallyEq ?_,hsg⟩
  have h₁ : ∀ᶠ v in 𝓝 (0:E4), ‖leftC v‖ < 1 :=
    leftC.continuous.continuousAt.norm.eventually (gt_mem_nhds (by simp))
  have h₂ : ∀ᶠ v in 𝓝 (0:E4), ‖rightC v‖ < 1 :=
    rightC.continuous.continuousAt.norm.eventually (gt_mem_nhds (by simp))
  filter_upwards [h₁,h₂] with v hv hw
  let u := diskPart (leftC v)
  let w := diskPart (rightC v)
  change actualSourceChart (p,q) (F (1,u),G (1,w)) = stereoPair b c (slopeSign p) (slopeSign q) v - m
  rw [centered_value,pole_read _ p b _ (hF u),pole_read _ q c _ (hG w)]
  have hu : u.val = leftC v := diskPart_val _ hv
  have hw' : w.val = rightC v := diskPart_val _ hw
  rw [hu,hw']
  rfl

#print axioms tslice
#print axioms pole_deriv
end Knot036.Membrane
end
