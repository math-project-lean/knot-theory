import K036CapDiagonalIncoming
import K036CapDiagonalOutgoing
import K036SourceExtensionality
import K036CompactDiagonal
import OutgoingMass
import LeftBackEnergy
import SliceGreen036
import CoordinateSymbol
import AddedMove
import ClosedCoreDiagonal
import PeriodExact036
import PeriodSum036
import PositiveChart036
import RationalAbs036
import TwoLog036
import MiddleSign036
import RationalReps036
import CastRead036
import RawTests036
import ThomSign036
import ChainSupport036
import ConeRegularSite036
import SurfaceMarks036
import TopAdditive036
import FinitePositive036
import CoherentSign036
import LiftIndependence036
import SmallPrism036
import PrismAffine036
import VolumeWitness036
import TestDensity036
import PairRepresentative036
import SquareRead036
import SegmentEdge036
import LegGeometry036
import PolarSlide036
import TestStokes036
import NativeDifferential036
import NativeStokes036
import GaussDegree036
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

theorem disk_slide (x : TargetSpectralPoint) (d : SourceWorkingDisk x) {p : CapSurface x}
    (γ : Path p p) (b : Bool) :
    ∃ F : C(unitInterval × Z₂, Σ₂),
    (∀ (n : ℕ) (hn : 0<n) (e : CapSlitCoverFiber x d n)
      (a : ℝ) (ha : 0<a) (haw : a ≤ capAngularBoxWidth x d) (u : Z₂),
      (capFiniteAngularSphereMap x d n hn e a ha haw γ).toFun (F (0,u)) =
      (capSmallAngularDisk x d n (capFiniteBodyIndex x d n e b)
        (capFiniteBodyOffset a b) (capOriginalInteriorCircle x d γ)).toFun u) ∧
    (∀ u, (F (1,u)).val = poleModel b u.val) ∧
    (∀ s u k, F (s,u) = pole k ↔ u.val = 0 ∧ k = b) := by
  obtain ⟨F,hf,he,hp⟩ := polar_slide b (legClock x d γ b)
    (leg_zero x d γ b) (leg_inside x d γ b)
  refine ⟨F,?_,he,hp⟩
  intro n hn e a ha haw u
  obtain ⟨t,z,rfl⟩ := polar_onto u
  exact (congrArg (capFiniteAngularSphereMap x d n hn e a ha haw γ).toFun
    (hf t z)).trans (leg_link x d γ b n hn e a ha haw t z)

theorem polar_value (x : TargetSpectralPoint) (d : SourceWorkingDisk x)
    {p q : CapSurface x} (γ : Path p p) (η : Path q q)
    (n : ℕ) (g : CapSlitCoverFiber x d n) (e f : Bool) (u v : Z₂) :
    (capActualSmallDifference x d γ η e f).toFun (u.val,v.val) =
      ((smallAngularDisk x d (capFiniteBodyOffset (2 * capIntersectionAmplitude x d) f)
        (capOriginalInteriorCircle x d η)).toFun v).val -
      ((smallAngularDisk x d (capFiniteBodyOffset (capIntersectionAmplitude x d) e)
        (capOriginalInteriorCircle x d γ)).toFun u).val := by
  obtain ⟨t,z,rfl⟩ := polar_onto u
  obtain ⟨r,w,rfl⟩ := polar_onto v
  let m := capIntersectionAmplitude x d
  have hh := capActualSmallDifference_readback x d n g g γ η e f t r z w
  have h1 := capSmallAngularDisk_finite_body x d n g m (capIntersectionAmplitude_pos x d)
    (capIntersectionAmplitude_bound x d) γ e t z
  have h2 := capSmallAngularDisk_finite_body x d n g (2*m) (capIntersectionDouble_pos x d)
    (capIntersectionDouble_bound x d) η f r w
  have H (j : CapSlitCoverFiber x d n) (b : ℝ) (L : C(Circle,CapSurface x)) (a : Z₂) :
      (capBranchedProjection x d n ((capSmallAngularDisk x d n j b L).toFun a)).val =
        ((smallAngularDisk x d b L).toFun a).val :=
    originBallSheet_projection x d n j _
  refine hh.trans (congrArg₂ (fun y z : E4 => y-z) ?_ ?_)
  · exact (congrArg (fun u => (capBranchedProjection x d n u).val) h2.symm).trans (H _ _ _ _)
  · exact (congrArg (fun u => (capBranchedProjection x d n u).val) h1.symm).trans (H _ _ _ _)

#print axioms disk_slide
#print axioms polar_value
end Knot036.Membrane
end
