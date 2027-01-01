import P019AdoptedAtlasIdentity
import P019NormalData
import P019RetainedData
import P019OutgoingClockData
import P019NormalOverlapClocks
import P019ClockCoverageData
import P019MixedArrowClocks
import P019ClockSelectedData
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold
open scoped ContDiff Manifold InnerProductSpace
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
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

open GP031067Consumer GP041070 GP041071 GP041073 GP031059
open TE09PhysicalNormal TE09NormalDensity
open Bundle Topology
open scoped Bundle

variable (P : GP03Data x d n S hn D7)
local instance : IsManifold I2 ∞ (OriginalSigma x d S.completion) :=
  (GP031067.actual_closed_surface_law x d n S).2.1


/-- GP04's complete normal/clock output, on the unchanged original physical
carrier, inclusion, ordinary atlas, D7, and GP03 proof. Receiver-specific
constructions such as a metric exponential, intersections, and theta equations
are intentionally not fields of this normal-bundle contract. -/
structure GP04Data : Prop where
  ordinary_atlas : (actualGP02 x d n S).ordinaryCharts =
    GP031066SharedAtlas.actualPieceChartedSpace x d S.completion
  ambient_orientation : ∀ (q : ActualTwoCapAttachment x d S.completion) (w : Fin 4 → V4),
    (actualGP02 x d n S).positive q w ↔ GP041071.positiveQuotientFrame x d S.completion q w
  normal : P019NormalData.NormalData x d n S hn D7 P
  incoming : P019Clock.IncomingClockData x d n S hn D7 P
  outgoing : P019OutgoingClock.OutgoingClockData x d n S hn D7 P
  retained : P019RetainedData.RetainedClockData x d n S hn D7 P
  overlap : P019NormalOverlapClocks.NormalOverlapData x d n S hn D7 P
  coverage : P019Clock.D7ClockCoverageData x d n S hn D7 P
  mixed : P019MixedArrowClocks.MixedArrowClockData x d n S hn D7 P
  selected : P019Clock.SelectedNativeClockData x d n S hn D7 P

namespace GP04

/-- The GP04 data are constructed from the same locked original inputs;
there is no additional SOURCE, metric, clock, or degree hypothesis. -/
theorem actual
    (g : ∀ _z : CapFilledCarrier x d n, V4 →L[ℝ] V4 →L[ℝ] ℝ)
    (D5 : GG05Data x d n S hn g D7.charts.beta) : GP04Data x d n S hn D7 P where
  ordinary_atlas := P019AdoptedExact.atlas_eq x d n S
  ambient_orientation := P019AdoptedExact.ray_iff x d n S
  normal := P019NormalData.actualNormalData x d n S hn D7 P
  incoming := P019Clock.actualIncomingClockData x d n S hn D7 P
  outgoing := P019OutgoingClock.actualOutgoingClockData x d n S hn D7 P
  retained := P019RetainedData.actualRetainedClockData x d n S hn D7 P
  overlap := P019NormalOverlapClocks.actualNormalOverlapData x d n S hn D7 P
  coverage := P019Clock.actualD7ClockCoverageData x d n S hn D7 P
  mixed := P019MixedArrowClocks.actualMixedArrowClockData x d n S hn D7 P
  selected := P019Clock.actualSelectedNativeClockData x d n S hn D7 P g D5

/-- An explicit specialization of the entire output at n = 2. -/
theorem actual_degree_two
    (S2 : ASDSetup.Raw.{u} d.disk 2 x.omega)
    (D2 : GG07Data x d 2 S2 (by decide))
    (P2 : GP03Data x d 2 S2 (by decide) D2)
    (g2 : ∀ _z : CapFilledCarrier x d 2, V4 →L[ℝ] V4 →L[ℝ] ℝ)
    (D5 : GG05Data x d 2 S2 (by decide) g2 D2.charts.beta) :
    GP04Data x d 2 S2 (by decide) D2 P2 :=
  actual x d 2 S2 (by decide) D2 P2 g2 D5

end GP04

#print axioms GP04.actual
#print axioms GP04.actual_degree_two
end KnotHolonomy.ContractRevision20261117.SourceForward0306
