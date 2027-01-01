import P019ClockIncomingSelected
import P019ClockOutgoingSelected
import P019ClockSelectedReadout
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

/-- An actual incoming degree-n clock on one genuinely selected source of
D7, obtained by a positive smooth local native coordinate change at the axis.
The degree map reads D7's literal projection through the original physical
inverse, at the original positive radius. -/
def IncomingSelectedNativeClock (z : physicalIncomingDisk) : Prop :=
  ∃ (L : OriginalClockLift x d n S hn D7 (incomingFullIndex x d n S z)
      (incomingNativeNormalDisc z 0))
    (r : ℝ) (hr : 0 < r)
    (hcircle : ∀ c : Circle, incomingNativeNormalDisc z (r • (c : ℂ)) ∈ L.map.source)
    (hwin : ∀ c : Circle, r • (c : ℂ) ∈ incomingNormalWindow z)
    (hp : ∀ c : Circle,
      D7.native.projection L.index
        (selectedCircleSource x d n S hn D7 L (incomingNativeNormalDisc z) r hcircle c) =
        Geometry.GP942.Rescue809.incomingInclusion x d S.completion
          (incomingNativeBallMap n (incomingNormalPoint z (r • (c : ℂ)) (hwin c)))),
    (∀ c : Circle,
      selectedCircleSource x d n S hn D7 L (incomingNativeNormalDisc z) r hcircle c ∈
        D7.native.domain L.index) ∧
    circlePi1EquivInt (FundamentalGroup.mapOfEq
      (selectedIncomingCircleMap x d n S hn D7 z r hr hwin L.index
        (selectedCircleSource x d n S hn D7 L (incomingNativeNormalDisc z) r hcircle) hp)
      (selectedIncomingCircleMap_one x d n S hn D7 z r hr hwin L.index
        (selectedCircleSource x d n S hn D7 L (incomingNativeNormalDisc z) r hcircle) hp)
      positiveClass) = Multiplicative.ofAdd (n : ℤ)

/-- An actual outgoing degree-n clock on one genuinely selected D7 source.
Its circle lies in the original physical cap window; both normal correction
and inverse readout are the original ones fixed by the same positive quotient. -/
def OutgoingSelectedNativeClock (z : outgoingParameterOpen x d) : Prop :=
  ∃ (L : OriginalClockLift x d n S hn D7 (outgoingSourceIndex x d n S z)
      (outgoingSourceCurve x d n S hn D7 P z 0))
    (r : ℝ) (hr : 0 < r) (hR : r < outgoingPhysicalRadius x d z)
    (hcircle : ∀ c : Circle,
      outgoingSourceCurve x d n S hn D7 P z (r • (c : ℂ)) ∈ L.map.source)
    (hp : ∀ c : Circle,
      D7.native.projection L.index
        (selectedCircleSource x d n S hn D7 L (outgoingSourceCurve x d n S hn D7 P z) r hcircle c) =
        outgoingPhysicalCirclePoint x d n S hn D7 P z.val z
          (capContractibleChart_self x d z.val) r hr hR c),
    (∀ c : Circle,
      selectedCircleSource x d n S hn D7 L (outgoingSourceCurve x d n S hn D7 P z) r hcircle c ∈
        D7.native.domain L.index) ∧
    circlePi1EquivInt (FundamentalGroup.mapOfEq
      (selectedOutgoingCircleMap x d n S hn D7 P z r hr hR L.index
        (selectedCircleSource x d n S hn D7 L (outgoingSourceCurve x d n S hn D7 P z) r hcircle) hp)
      (selectedOutgoingCircleMap_one x d n S hn D7 P z r hr hR L.index
        (selectedCircleSource x d n S hn D7 L (outgoingSourceCurve x d n S hn D7 P z) r hcircle) hp)
      positiveClass) = Multiplicative.ofAdd (n : ℤ)

/-- Metric-independent geometric certificate for both ends of the original
selected native atlas. No selected endpoint-index hypothesis is required. -/
structure SelectedNativeClockData : Prop where
  incoming : ∀ z : physicalIncomingDisk, IncomingSelectedNativeClock x d n S hn D7 z
  outgoing : ∀ z : outgoingParameterOpen x d, OutgoingSelectedNativeClock x d n S hn D7 P z

theorem actualIncomingSelectedNativeClock
    (g : ∀ _z : CapFilledCarrier x d n, V4 →L[ℝ] V4 →L[ℝ] ℝ)
    (D5 : GG05Data x d n S hn g D7.charts.beta) (z : physicalIncomingDisk) :
    IncomingSelectedNativeClock x d n S hn D7 z := by
  obtain ⟨L, r, hr, hcircle, hwin, hproj, _⟩ :=
    incoming_selected_native_circle x d n S hn D7 g D5 z
  let hp := fun c => (hproj c).2
  refine ⟨L, r, hr, hcircle, hwin, hp, fun c => (hproj c).1, ?_⟩
  exact selectedIncomingCircleMap_degree x d n S hn D7 z r hr hwin L.index
    (selectedCircleSource x d n S hn D7 L (incomingNativeNormalDisc z) r hcircle) hp

theorem actualOutgoingSelectedNativeClock
    (g : ∀ _z : CapFilledCarrier x d n, V4 →L[ℝ] V4 →L[ℝ] ℝ)
    (D5 : GG05Data x d n S hn g D7.charts.beta) (z : outgoingParameterOpen x d) :
    OutgoingSelectedNativeClock x d n S hn D7 P z := by
  obtain ⟨L, r, hr, hR, hcircle, hproj, _⟩ :=
    outgoing_selected_native_circle x d n S hn D7 P g D5 z
  let hp := fun c => (hproj c).2
  refine ⟨L, r, hr, hR, hcircle, hp, fun c => (hproj c).1, ?_⟩
  exact selectedOutgoingCircleMap_degree x d n S hn D7 P z r hr hR L.index
    (selectedCircleSource x d n S hn D7 L (outgoingSourceCurve x d n S hn D7 P z) r hcircle) hp

/-- All extra construction inputs are the original g and GG05 proof from the
same B-tuple. The resulting certificate retains precisely x,d,n,S,hn,D7,P. -/
theorem actualSelectedNativeClockData
    (g : ∀ _z : CapFilledCarrier x d n, V4 →L[ℝ] V4 →L[ℝ] ℝ)
    (D5 : GG05Data x d n S hn g D7.charts.beta) :
    SelectedNativeClockData x d n S hn D7 P where
  incoming := actualIncomingSelectedNativeClock x d n S hn D7 g D5
  outgoing := actualOutgoingSelectedNativeClock x d n S hn D7 P g D5

#print axioms actualIncomingSelectedNativeClock
#print axioms actualOutgoingSelectedNativeClock
#print axioms actualSelectedNativeClockData
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P019Clock
