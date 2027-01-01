import P019ClockSelectedLift
import P019OutgoingClockSelected
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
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


open P019OutgoingClockSelected P019NormalOutgoingWindow SourceActualCapContractibleCharts

/-- One original selected D7 source contains an entire continuous outgoing
native circle. Its literal projection is the actual physical cap circle. -/
theorem outgoing_selected_native_circle
    (g : ∀ _z : CapFilledCarrier x d n, V4 →L[ℝ] V4 →L[ℝ] ℝ)
    (D5 : GG05Data x d n S hn g D7.charts.beta) (z : outgoingParameterOpen x d) :
    ∃ (L : OriginalClockLift x d n S hn D7 (outgoingSourceIndex x d n S z)
      (outgoingSourceCurve x d n S hn D7 P z 0))
      (r : ℝ) (hr : 0 < r) (hR : r < outgoingPhysicalRadius x d z)
      (hcircle : ∀ c : Circle, outgoingSourceCurve x d n S hn D7 P z (r • (c : ℂ)) ∈ L.map.source),
      (∀ c : Circle,
        selectedCircleSource x d n S hn D7 L (outgoingSourceCurve x d n S hn D7 P z) r hcircle c ∈
          D7.native.domain L.index ∧
        D7.native.projection L.index
          (selectedCircleSource x d n S hn D7 L (outgoingSourceCurve x d n S hn D7 P z) r hcircle c) =
          outgoingPhysicalCirclePoint x d n S hn D7 P z.val z
            (capContractibleChart_self x d z.val) r hr hR c) ∧
      circlePi1EquivInt (FundamentalGroup.mapOfEq
        (actualOutgoingPositiveCircleMap x d n S hn D7 P z.val z
          (capContractibleChart_self x d z.val) r hr
          (hR.trans (outgoingPhysicalRadius_lt_native x d z)))
        (actualOutgoingPositiveCircleMap_one x d n S hn D7 P z.val z
          (capContractibleChart_self x d z.val) r hr
          (hR.trans (outgoingPhysicalRadius_lt_native x d z))) positiveClass) =
        Multiplicative.ofAdd (n : ℤ) := by
  let L := actualOriginalClockLift x d n S hn D7 g D5 (outgoingSourceIndex x d n S z)
    (outgoingSourceCurve x d n S hn D7 P z 0)
    (outgoingSourceCurve_zero_mem x d n S hn D7 P z)
  obtain ⟨epsilon, he, hdisc⟩ := OriginalClockLift.small_disc x d n S hn D7
    L (outgoingSourceCurve x d n S hn D7 P z) rfl
  obtain ⟨r, hr, hrbound⟩ := exists_between
    (lt_min he (outgoingPhysicalRadius_pos x d z))
  have hR := hrbound.trans_le (min_le_right epsilon (outgoingPhysicalRadius x d z))
  have hre := hrbound.trans_le (min_le_left epsilon (outgoingPhysicalRadius x d z))
  have hcircle : ∀ c : Circle,
      outgoingSourceCurve x d n S hn D7 P z (r • (c : ℂ)) ∈ L.map.source := by
    intro c
    apply hdisc
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, Circle.norm_coe, mul_one]
    exact hre
  refine ⟨L, r, hr, hR, hcircle, ?_, ?_⟩
  · intro c
    refine ⟨selectedCircleSource_mem x d n S hn D7 L
      (outgoingSourceCurve x d n S hn D7 P z) r hcircle c, ?_⟩
    rw [selectedCircleSource_projection]
    exact outgoingSourceCurve_circle_projection x d n S hn D7 P z r hr hR c
      (L.source_subset (hcircle c))
  · exact actual_outgoing_positive_circle_degree x d n S hn D7 P z.val z
      (capContractibleChart_self x d z.val) r hr
      (hR.trans (outgoingPhysicalRadius_lt_native x d z))

#print axioms outgoing_selected_native_circle
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P019Clock
