import P019NativeClocks
import P019ClockOutgoingDegree
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P019Clock
open GP041070 GP041071 GP041072 GP031055 GP031059
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualIncomingUnknotCollar001 SourceActualCapInteriorCollar
open SourceActualCapSphereCoordinates SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open KnotHolonomy.ContractRevision20261110.SourceOriginalAxisAmbientOrientation
local notation "V4" => KnotHolonomy.Dots.SharedGeometry.E4
local notation "V3" => EuclideanSpace ℝ (Fin 3)
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045V2
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031044Record
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031046
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031047
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031048
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031049
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031050
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031051
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045Divisor
open SourceActualSeifertCap SourceActualTwoCapGluing001 SourceOpenCollarGluing
open _root_.Topology
attribute [local instance] quotientTopology
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.Geometry.SurfaceLocalGeometry
local notation "V2" => EuclideanSpace ℝ (Fin 2)
local notation "I2" => 𝓡 2
local notation "I4" => 𝓡 4
open SourceActualTwoCapDivisor001
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031045ReadbackV2
universe u
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031052

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open SourceActualIncomingBallNative001 SourceNativeComplexCover
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809

open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031060
open Geometry.GG02.FieldTransport809 Geometry.GG02.NormalizedFamily809 Geometry.GG02.FullFamily809
open Geometry.GG06.Rescue809
open KnotHolonomy.FullContracts20261013.ASDGeometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031062
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.GP031063
open Geometry.GG02.Outgoing809
open SourceCapBranchedCarrier SourceActualCapCyclicCover SourceActualCapNormalCharts
open GP031057 GP031065 GP031061
variable (n : ℕ) (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n)
variable (D7 : GG07Data x d n S hn)
local instance : ChartedSpace V2 (OriginalSigma x d S.completion) := originalSigmaChartedSpace x d S.completion
local instance : ChartedSpace V4 (ActualTwoCapAttachment x d S.completion) :=
  GP031066SharedAtlas.actualPieceChartedSpace x d S.completion

open GP031067Consumer GP041075 GP041078
open P019NormalBundle P019NormalIncomingCalibration
open TE09NormalDensity
variable (P : GP03Data x d n S hn D7)

open P019OutgoingClock P019OutgoingClockQuotient P019NormalOutgoingCalibration
open KnotHolonomy.Dots.Development.ReferenceConnection
open SourceActualCapLocalNativeTube SourceCapNativeTubeDiffeomorph
open KnotHolonomy.Topology.CircleFundamentalGroup

/-- A genuine source point of the unchanged finite D7 over the specified
physical point, with its actual positive arrow to every other representative. -/
def D7PhysicalPointCovered (y : ActualTwoCapAttachment x d S.completion) : Prop :=
  ∃ (i : Fin D7.charts.finite.size) (v : V4),
    v ∈ D7.native.domain i ∧ D7.native.projection i v = y ∧
    ∀ (j : Fin D7.charts.finite.size) (w : V4),
      w ∈ D7.native.domain j → D7.native.projection j w = y →
      ∃ a : D7.native.Arrow,
        D7.native.sourceChart a = i ∧ D7.native.targetChart a = j ∧
        v ∈ D7.native.arrowDomain a ∧ D7.native.arrow a v = w ∧
        0 < LinearMap.det (D7.native.derivative a v).toLinearEquiv.toLinearMap

/-- Nonvacuous use of the original native cover and its actual lift completeness.
No hypothesis selecting an endpoint slot occurs in this statement. -/
theorem same_D7_physical_point_covered (y : ActualTwoCapAttachment x d S.completion) :
    D7PhysicalPointCovered x d n S hn D7 y := by
  obtain ⟨i, v, hv, hproj⟩ := D7.native.covers y
  refine ⟨i, v, hv, hproj, ?_⟩
  intro j w hw hp
  apply D7.actual_positive_lift i j v w
  · simpa only [D7.literal_domain] using hv
  · simpa only [D7.literal_domain] using hw
  · simpa only [D7.literal_projection] using hproj.trans hp.symm

/-- Every point of the actual incoming punctured circle is covered by an actual
source point of the unchanged D7, without a conditional endpoint index. -/
theorem incoming_physical_circle_covered (z : physicalIncomingDisk)
    (r : ℝ) (hr : 0 < r) (c : Circle)
    (hw : r • (c : ℂ) ∈ incomingNormalWindow z) :
    D7PhysicalPointCovered x d n S hn D7
      (Geometry.GP942.Rescue809.incomingInclusion x d S.completion
        (incomingNativeBallMap n (incomingNormalPoint z (r • (c : ℂ)) hw))) ∧
    incomingNormalPoint z (r • (c : ℂ)) hw ∉ incomingCapDivisor ∧
    ‖incomingNormalCoordinate
      (incomingNativeBallMap n (incomingNormalPoint z (r • (c : ℂ)) hw)).val‖ = r := by
  exact ⟨same_D7_physical_point_covered x d n S hn D7 _,
    incoming_circle_non_axis z r hr c hw, incoming_actual_circle_radius n z r hr c hw⟩

/-- Actual incoming positive-radius degree n and actual D7 source witnesses
for the whole same physical circle are produced together. -/
theorem incoming_physical_degree_covered (z : physicalIncomingDisk) :
    ∃ (r : ℝ) (hr : 0 < r)
      (hwin : ∀ c : Circle, r • (c : ℂ) ∈ incomingNormalWindow z),
      circlePi1EquivInt
        (FundamentalGroup.mapOfEq (actualIncomingCircleMap n z r hr hwin)
          (actualIncomingCircleMap_one n z r hr hwin) positiveClass) =
        Multiplicative.ofAdd (n : ℤ) ∧
      ∀ c : Circle,
        D7PhysicalPointCovered x d n S hn D7
          (Geometry.GP942.Rescue809.incomingInclusion x d S.completion
            (incomingNativeBallMap n (incomingNormalPoint z (r • (c : ℂ)) (hwin c)))) ∧
        incomingNormalPoint z (r • (c : ℂ)) (hwin c) ∉ incomingCapDivisor ∧
        ‖incomingNormalCoordinate
          (incomingNativeBallMap n (incomingNormalPoint z (r • (c : ℂ)) (hwin c))).val‖ = r := by
  obtain ⟨r, hr, hwin, hdeg⟩ := actual_incoming_degree_exists n z
  exact ⟨r, hr, hwin, hdeg, fun c => incoming_physical_circle_covered x d n S hn D7 z r hr c (hwin c)⟩

/-- The actual outgoing physical projection point in the original X, retaining
its literal original cap projection and attachment-ball membership. -/
def outgoingPhysicalProjection (p : CapSurface x) (a : CapFullChartDomain x d p)
    (hphysical : (projectionInTube x d n p a).val.val ∈ capAttachmentBall x d) :
    ActualTwoCapAttachment x d S.completion :=
  outgoingInclusion x d S.completion ⟨(projectionInTube x d n p a).val.val, hphysical⟩

theorem outgoing_physical_projection_covered (p : CapSurface x) (a : CapFullChartDomain x d p)
    (hphysical : (projectionInTube x d n p a).val.val ∈ capAttachmentBall x d) :
    D7PhysicalPointCovered x d n S hn D7 (outgoingPhysicalProjection x d n S p a hphysical) :=
  same_D7_physical_point_covered x d n S hn D7 _

#print axioms same_D7_physical_point_covered
#print axioms incoming_physical_degree_covered
#print axioms outgoing_physical_projection_covered
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P019Clock
