import P012WholeOriginal
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG11
import P026GG28IncomingDeck
import P026GG28OutgoingDeck

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology MeasureTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02.G5R812
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap SourceCapBranchedCarrier SourceActualCollarIdentification
open KnotHolonomy.ContractRevision20261110
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001 SourceActualIncomingAttachment001 SourceActualTwoCapGluing001
open SourceActualTwoCapComplement SourceActualTwoCapShrunkCover
open GG01
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk) (n : ℕ)
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapDivisor001
open KnotHolonomy.ContractRevision20261109.SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GP01
open KnotHolonomy.Geometry KnotHolonomy.ContractRevision20261020.PositiveWeightSupply Completion
open Manifold
open scoped ContDiff Manifold
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis NormalCone
open GG13 GG17
open MeasureTheory
universe u
variable (S : ASDSetup.Raw.{u} d.disk n x.omega)
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.Dots.Development ReferenceConnection SingularAnalysis.NormalCone
open GG13CoverNative GG17 GG20 GG24 GG25Canonical
open KnotHolonomy.ContractRevision20261109.SourceNativeProductAngleCover
open KnotHolonomy.ContractRevision20261020 NativeOriginalConeCoverMetric NativeNormalCoverMetricRegularity
open ASDNormalConventions SourceCapBranchedCarrier SourceActualSeifertCap

open KnotHolonomy.ContractRevision20261110.SourceActualTwoCapMetricPieces001
open GG06 GG25Canonical
open SourceCapFullDiskTransition SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
open KnotHolonomy.ContractRevision20261110.SourceActualCapOrdinaryMetric001
open scoped BigOperators
open SourceActualTwoCapMeasurePartition SourceActualIncomingMetricWindows001
open SourceActualIncomingPhysicalMeasure001 SourceActualIncomingMetricDescent001
open SourceActualTwoCapMetricPieces001 SourceActualCapOrdinaryMetric001
open SourceActualTwoCapMetricRefinement002
open KnotHolonomy.ContractRevision20261111
open SourceActualTwoCapMeasureTransport001 SourceActualOutgoingMeasureSeam004
open SourceActualIncomingMeasureSeam005 SourceActualTwoCapDirectFiniteMeasure001
open SourceActualTwoCapActualPhysicalMeasure006 SourceActualTwoCapPieceDiffeomorph001

open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
open SourceUnknotNormalCoordinates SourceCapBranchedTopology SourceNativeDiskPositiveLift
open SourceNativeDiskWinding SourceNativeDiskRadial SourceNativeProductAngleCover
set_option allowUnsafeReducibility true in
attribute [local reducible] axisBox fullDisk
open SourceCapFilledDeckSmooth SourceCapFilledDeckPeriod
open SourceActualCapInteriorModel SourceActualCapInteriorMembership

open SourceOpenInclusionSmooth001

open SourceCapFilledCompact SourceCapFilledHausdorff

local instance (G:Completion.Geometry d.disk) : TopologicalSpace (ActualTwoCapAttachment x d G) := originalNativeFilledAttachmentTopology x d G


open Geometry.GG02 SourceActualCapEvenlyCovered
open scoped ENNReal
open SourceActualIncomingBallNative001
local instance : MeasurableSpace incomingCapBall := borel _
local instance : BorelSpace incomingCapBall := ⟨rfl⟩


open GG09Selected1061
local instance : MeasurableSpace (ActualTwoCapAttachment x d S.completion) := borel _
local instance : BorelSpace (ActualTwoCapAttachment x d S.completion) := ⟨rfl⟩

open Geometry.GG02.Outgoing809 Geometry.GG02.OriginalWeight809

open SourceCornerChartMeasure

open GG08Reentry1031

open Geometry.GG06.Rescue809 Geometry.GG02.OriginalFrame809
open Geometry.GG02.Reentry983 Geometry.GG02.Reentry984 Geometry.GG02.Reentry987
open Geometry.GG02.OriginalBeta809 GG08Reentry1029

open Geometry.GG02.Reentry996 Geometry.GG13 Geometry.GG17
open KnotHolonomy.ContractRevision20261109 SourceFiniteFourier SourceActualCapNativeCoverTransition
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.Dots.Development.ReferenceConnection (normalComplexCLM)



namespace P026GG28AtlasLocality
open Registry809
open Geometry.GG02.Outgoing809 Geometry.GG02.OriginalFrame809
open Geometry.GG02.NormalizedFamily809 Geometry.GG02.FieldTransport809
open P026GG28DeckLinear P026GG28OutgoingDeck P026GG28IncomingDeck
open SourceActualCapNormalCharts

/-- Local rigidity of genuine projection lifts for the stated original chart. -/
def HasLocalDeckLifts {M : Type*} [TopologicalSpace M] (C : Native949ChartData M) : Prop :=
  ∀ (U : Set E4), IsOpen U → ∀ (f : E4 → E4), ContDiffOn ℝ ∞ f U →
    U ⊆ C.domain → MapsTo f U C.domain →
    (∀ z ∈ U, C.projection (f z) = C.projection z) →
    ∀ z ∈ U, ∃ k : ZMod C.order, f =ᶠ[𝓝 z] C.deck k

theorem order_one_has_local_deck_lifts {M : Type*} [TopologicalSpace M]
    (C : Native949ChartData M) (one : C.order = 1) : HasLocalDeckLifts C := by
  let : Subsingleton (ZMod C.order) := by rw [one]; infer_instance
  intro U oU f hf source target projection z hz
  have nearU : ∀ᶠ w in 𝓝 z, w ∈ U := oU.mem_nhds hz
  refine ⟨0, nearU.mono ?_⟩
  intro w hw
  obtain ⟨k, hk⟩ := (C.projection_fibres w (f w) (source hw) (target hw)).mp
    (projection w hw).symm
  have zero : k = 0 := Subsingleton.elim _ _
  rw [zero] at hk
  exact hk.symm

theorem outgoing_axis_has_local_deck_lifts (hn : 0 < n) (p : CapSurface x)
    (hm : (Sum.inr p : CapFilledCarrier x d n) ∈ actual962FullPiece x d n) :
    HasLocalDeckLifts (outgoing809NormalizedChart x d n S hn ⟨Sum.inr p, hm⟩) := by
  let q : actual962FullPiece x d n := ⟨Sum.inr p, hm⟩
  let C := outgoing809NormalizedChart x d n S hn q
  let e := (retained950NativeGauge
    (actual950OutgoingWeight x d n hn q (outgoing809SignData x d n S hn q).center)).symm
  intro U oU f hf source target projection z hz
  have readback : ∀ k : ZMod n, ∀ w ∈ C.domain,
      C.deck k w = conjugatedDeck n e k w := by
    intro k w hw
    change e.symm ((actual962ChartAtAxis x d n S hn p hm).deck k (e w)) =
      e.symm (retained949Deck n k (e w))
    rw [outgoing_axis_deck_readback x d n S hn p hm k (e w) hw.1]
  have orbit : ∀ w ∈ U, ∃ k : ZMod n, f w = conjugatedDeck n e k w := by
    intro w hw
    obtain ⟨k, hk⟩ := (C.projection_fibres w (f w) (source hw) (target hw)).mp
      (projection w hw).symm
    exact ⟨k, hk.symm.trans (readback k w (source hw))⟩
  obtain ⟨k, near⟩ := original_rotation_branch_locality n hn e U oU f hf orbit z hz
  refine ⟨k, ?_⟩
  filter_upwards [near, oU.mem_nhds hz] with w he hw
  exact he.trans (readback k w (source hw)).symm

theorem outgoing_has_local_deck_lifts (hn : 0 < n) (q : actual962FullPiece x d n) :
    HasLocalDeckLifts (outgoing809NormalizedChart x d n S hn q) := by
  rcases q with ⟨q | q, hq⟩
  · exact order_one_has_local_deck_lifts _ rfl
  · exact outgoing_axis_has_local_deck_lifts x d n S hn q hq

/-- Every member of the actual original 809 family satisfies local deck
rigidity, including all incoming, outgoing, retained and ordinary cases. -/
theorem normalized_has_local_deck_lifts (hn : 0 < n) (β : ℝ)
    (i : Normalized809Index x d n S) :
    HasLocalDeckLifts (normalized809Family x d n S hn β i) := by
  rcases i with q | q | q | q
  · exact outgoing_has_local_deck_lifts x d n S hn q
  · exact incoming_self_lift_locally_deck x d n S hn q
  · exact retained_normalized_self_lift_locally_deck x d n S hn β q.1 q.2
  · exact order_one_has_local_deck_lifts _ rfl

/-- The exact finite GG07 selection retains every original chart-local law. -/
theorem selected_has_local_deck_lifts (hn : 0 < n) (D : GG07Data x d n S hn)
    (i : Fin D.charts.finite.size) : HasLocalDeckLifts (D.charts.chart i) :=
  normalized_has_local_deck_lifts x d n S hn D.charts.beta (D.charts.finite.index i)

#print axioms selected_has_local_deck_lifts
#print axioms normalized_has_local_deck_lifts
end P026GG28AtlasLocality
end KnotHolonomy.ContractRevision20261117.SourceForward0306
