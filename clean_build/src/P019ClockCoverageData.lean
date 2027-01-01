import P019ClockOutgoingPhysicalCircle
import P019ClockIncomingGivenArrow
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

open P019NormalOutgoingWindow

/-- Actual pointwise D7 coverage and positive arrows for whole physical
punctured endpoint circles, with their same native radius and induced degree. -/
structure D7ClockCoverageData : Prop where
  original_cover (y : ActualTwoCapAttachment x d S.completion) :
      D7PhysicalPointCovered x d n S hn D7 y
  incoming_whole_circle (z : physicalIncomingDisk) :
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
            (incomingNativeBallMap n (incomingNormalPoint z (r • (c : ℂ)) (hwin c))).val‖ = r
  outgoing_whole_circle (p : CapSurface x) (z : outgoingParameterOpen x d)
      (hz : z.val ∈ capSmoothSurfaceOpen x d p) :
      ∃ (r : ℝ) (hr : 0 < r) (hR : r < outgoingPhysicalRadius x d z),
        circlePi1EquivInt
          (FundamentalGroup.mapOfEq
            (actualOutgoingPositiveCircleMap x d n S hn D7 P p z hz r hr
              (hR.trans (outgoingPhysicalRadius_lt_native x d z)))
            (actualOutgoingPositiveCircleMap_one x d n S hn D7 P p z hz r hr
              (hR.trans (outgoingPhysicalRadius_lt_native x d z))) positiveClass) =
          Multiplicative.ofAdd (n : ℤ) ∧
        ∀ c : Circle,
          D7PhysicalPointCovered x d n S hn D7
            (outgoingPhysicalCirclePoint x d n S hn D7 P p z hz r hr hR c) ∧
          normalComplexCLM (outgoingPositiveCircleParameter x d n S hn D7 P p z hz r hr
            (hR.trans (outgoingPhysicalRadius_lt_native x d z)) c).2.val ≠ 0 ∧
          ‖outgoingPositivePhysicalClock x d n S hn D7 P z p
            (projectionInTube x d n p
              (outgoingPositiveCircleParameter x d n S hn D7 P p z hz r hr
                (hR.trans (outgoingPhysicalRadius_lt_native x d z)) c))‖ = r
  incoming_target_punctured (z : physicalIncomingDisk)
      (r : ℝ) (hr : 0 < r) (c : Circle)
      (hw : r • (c : ℂ) ∈ incomingNormalWindow z) :
      incomingNativeBallMap n (incomingNormalPoint z (r • (c : ℂ)) hw) ∉ incomingCapDivisor
  outgoing_target_punctured (p : CapSurface x) (z : outgoingParameterOpen x d)
      (hz : z.val ∈ capSmoothSurfaceOpen x d p) (r : ℝ) (hr : 0 < r)
      (hR : r < capLocalNativeRadius x d) (c : Circle) :
      (projectionInTube x d n p
        (outgoingPositiveCircleParameter x d n S hn D7 P p z hz r hr hR c)).val.val ∉
        sourceCapDivisor x d
  incoming_given_arrow
      (a : D7.native.Arrow) (i j : Fin D7.charts.finite.size)
      (hs : D7.native.sourceChart a = i) (ht : D7.native.targetChart a = j)
      (center center' : incomingCapBall)
      (hi : D7.charts.finite.index i = Sum.inr (Sum.inl center))
      (hj : D7.charts.finite.index j = Sum.inr (Sum.inl center'))
      (z z' : physicalIncomingDisk) (r r' : ℝ) (hr : 0 < r) (hr' : 0 < r')
      (c c' : Circle) (hw : r • (c : ℂ) ∈ incomingNormalWindow z)
      (hw' : r' • (c' : ℂ) ∈ incomingNormalWindow z')
      (ha : (incomingNormalPoint z (r • (c : ℂ)) hw).val ∈ D7.native.arrowDomain a)
      (hact : D7.native.arrow a (incomingNormalPoint z (r • (c : ℂ)) hw).val =
        (incomingNormalPoint z' (r' • (c' : ℂ)) hw').val) :
      r = r' ∧ nativeCircleMap n c = nativeCircleMap n c' ∧
      0 < LinearMap.det (D7.native.derivative a
        (incomingNormalPoint z (r • (c : ℂ)) hw).val).toLinearEquiv.toLinearMap

/-- The original native cover supplies all witnesses without an endpoint-slot assumption. -/
theorem actualD7ClockCoverageData : D7ClockCoverageData x d n S hn D7 P where
  original_cover := same_D7_physical_point_covered x d n S hn D7
  incoming_whole_circle := incoming_physical_degree_covered x d n S hn D7
  outgoing_whole_circle := outgoing_physical_degree_covered x d n S hn D7 P
  incoming_target_punctured := incoming_actual_projection_not_divisor n
  outgoing_target_punctured := outgoing_positive_projection_not_divisor x d n S hn D7 P
  incoming_given_arrow := same_D7_incoming_given_arrow_clock x d n S hn D7

#print axioms actualD7ClockCoverageData
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P019Clock
