import P019ClockSelectedLift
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

/-- The original incoming normal disc parametrization in the unchanged
physical native source coordinates. -/
def incomingNativeNormalDisc (z : physicalIncomingDisk) : C(ℂ, V4) where
  toFun w := physicalPlaneIn z.val + incomingNormalEmbedding w
  continuous_toFun := continuous_const.add incomingNormalEmbedding.continuous

def incomingFullIndex (z : physicalIncomingDisk) : Normalized809Index x d n S :=
  Sum.inr (Sum.inl (incomingDiskToBall z))

theorem incoming_native_disc_axis_mem (z : physicalIncomingDisk) :
    incomingNativeNormalDisc z 0 ∈
      (normalized809Family x d n S hn D7.charts.beta (incomingFullIndex x d n S z)).domain := by
  change physicalPlaneIn z.val + incomingNormalEmbedding 0 ∈
    (incoming863InverseChart (incomingDiskToBall z)).source
  rw [map_zero, add_zero, (incoming949_chart_exact (incomingDiskToBall z)).1]
  exact (incomingDiskToBall z).property

theorem incoming_lift_source_window (z : physicalIncomingDisk)
    (L : OriginalClockLift x d n S hn D7 (incomingFullIndex x d n S z)
      (incomingNativeNormalDisc z 0)) (w : ℂ)
    (hw : incomingNativeNormalDisc z w ∈ L.map.source) : w ∈ incomingNormalWindow z := by
  have h := L.source_subset hw
  change physicalPlaneIn z.val + incomingNormalEmbedding w ∈
    (incoming863InverseChart (incomingDiskToBall z)).source at h
  rw [(incoming949_chart_exact (incomingDiskToBall z)).1] at h
  exact h

/-- One actual selected D7 chart carries a whole continuous transported native
source circle. Its literal projection is the original physical incoming circle,
and its actual normalized positive clock has induced degree n. -/
theorem incoming_selected_native_circle
    (g : ∀ _z : CapFilledCarrier x d n, V4 →L[ℝ] V4 →L[ℝ] ℝ)
    (D5 : GG05Data x d n S hn g D7.charts.beta) (z : physicalIncomingDisk) :
    ∃ (L : OriginalClockLift x d n S hn D7 (incomingFullIndex x d n S z)
      (incomingNativeNormalDisc z 0))
      (r : ℝ) (hr : 0 < r)
      (hcircle : ∀ c : Circle, incomingNativeNormalDisc z (r • (c : ℂ)) ∈ L.map.source)
      (hwin : ∀ c : Circle, r • (c : ℂ) ∈ incomingNormalWindow z),
      (∀ c : Circle,
        selectedCircleSource x d n S hn D7 L (incomingNativeNormalDisc z) r hcircle c ∈
          D7.native.domain L.index ∧
        D7.native.projection L.index
          (selectedCircleSource x d n S hn D7 L (incomingNativeNormalDisc z) r hcircle c) =
          Geometry.GP942.Rescue809.incomingInclusion x d S.completion
            (incomingNativeBallMap n (incomingNormalPoint z (r • (c : ℂ)) (hwin c)))) ∧
      circlePi1EquivInt
        (FundamentalGroup.mapOfEq (actualIncomingCircleMap n z r hr hwin)
          (actualIncomingCircleMap_one n z r hr hwin) positiveClass) =
        Multiplicative.ofAdd (n : ℤ) := by
  let L := actualOriginalClockLift x d n S hn D7 g D5 (incomingFullIndex x d n S z)
    (incomingNativeNormalDisc z 0) (incoming_native_disc_axis_mem x d n S hn D7 z)
  obtain ⟨epsilon, he, hdisc⟩ := OriginalClockLift.small_disc x d n S hn D7
    L (incomingNativeNormalDisc z) rfl
  let r : ℝ := epsilon / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hcircle : ∀ c : Circle, incomingNativeNormalDisc z (r • (c : ℂ)) ∈ L.map.source := by
    intro c
    apply hdisc
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, Circle.norm_coe, mul_one]
    dsimp [r]
    linarith
  have hwin : ∀ c : Circle, r • (c : ℂ) ∈ incomingNormalWindow z :=
    fun c => incoming_lift_source_window x d n S hn D7 z L _ (hcircle c)
  refine ⟨L, r, hr, hcircle, hwin, ?_, actual_incoming_circle_degree n z r hr hwin⟩
  intro c
  refine ⟨selectedCircleSource_mem x d n S hn D7 L (incomingNativeNormalDisc z) r hcircle c, ?_⟩
  rw [selectedCircleSource_projection]
  change incoming949Projection x d n S (incomingDiskToBall z)
    (incomingNormalPoint z (r • (c : ℂ)) (hwin c)).val = _
  exact incoming_projection_ball_readback x d n S (incomingDiskToBall z) _

#print axioms incoming_selected_native_circle
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P019Clock
