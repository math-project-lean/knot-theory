import P037AuxiliaryGlobalMetric
import P037PieceDeckMetric
import P037FiniteDeckMetric

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
open Set Function Filter Topology Manifold
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037AuxiliaryDeckMetric
open P037GlobalMetric P037AuxiliaryGlobalMetric P037DeckMetric P037OriginalFlat P037ActualNative
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceOpenCollarGluing SourceActualCapSphereRegularity
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualIncomingMetricDeck001
open Geometry.GG41 Geometry.GG41Original Geometry.GG41Product Geometry.GG25Canonical
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary P037IncomingAuxiliary
open P037IncomingGeometry P037Postings

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor) (hS : S.GeometryConditions) [NeZero n]

section Incoming
local notation "N" => ActualIncomingNativeCap x d

theorem incoming_generator (p : N) (v w : E4) :
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le;
    incomingTensor x d n hn S anchor B hS (positiveDeck x d n p)
      (mfderiv (𝓡 4) (𝓡 4) (positiveDeck x d n) p v)
      (mfderiv (𝓡 4) (𝓡 4) (positiveDeck x d n) p w) =
      incomingTensor x d n hn S anchor B hS p v w := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  have hc : p ∈ range (capPoint x d) ∪
      range (P037IncomingShort.shortTailPoint x d B.gamma B.gamma_lt_width.le) := by
    rw [P037IncomingShort.cap_shortTail_cover x d B.gamma B.gamma_pos B.gamma_lt_width.le]
    trivial
  rcases hc with ⟨a,rfl⟩ | ⟨q,rfl⟩
  · exact isometry_on_posting (𝓡 4) (𝓡 4)
      (shortCapPosting x d B.gamma B.gamma_pos B.gamma_lt_width.le)
      (shortCapPosting_source x d B.gamma B.gamma_pos B.gamma_lt_width.le)
      (P037IncomingMetric.capMetric x d n hn S) (incomingTensor x d n hn S anchor B hS)
      (incoming_cap_readback x d n hn S anchor B hS)
      (positiveDeck x d n) (nativeRotation_short_smooth x d B.gamma B.gamma_pos B.gamma_lt_width.le (deckCircle n 1))
      (incomingMetricDeck n 1) (incomingMetricDeck n 1).contMDiff
      (positiveDeck_cap x d n) (incoming_cap_generator x d n hn S) a v w
  · exact isometry_on_posting (𝓡 4) SphereTimeModel
      (shortTailPosting x d B.gamma B.gamma_pos B.gamma_lt_width.le)
      (shortTailPosting_source x d B.gamma B.gamma_pos B.gamma_lt_width.le)
      (P037IncomingMetric.tailMetric x d n hn S anchor B) (incomingTensor x d n hn S anchor B hS)
      (incoming_tail_readback x d n hn S anchor B hS)
      (positiveDeck x d n) (nativeRotation_short_smooth x d B.gamma B.gamma_pos B.gamma_lt_width.le (deckCircle n 1))
      (shortTailRotation B.gamma (deckCircle n 1))
      ((GG39bActualDeck.incomingPositive_smooth n).prodMap contMDiff_id)
      (nativeRotation_shortTail x d B.gamma B.gamma_lt_width.le (deckCircle n 1))
      (incoming_tail_generator x d n hn S anchor B) q v w

theorem incoming_global_chart (k : ZMod n) (i j) (z : NativeE 4)
    (hz :
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le;
    z ∈ (globalDeckChange (𝓡 4) (incomingMatchedCharts x d S anchor hn B)
      (shortFiniteDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le n) k i j).source)
    (v w : NativeE 4) :
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le;
    (P037IncomingMetric.nativeMetric x d n hn S anchor B hS).tensor j
      (globalDeckChange (𝓡 4) (incomingMatchedCharts x d S anchor hn B)
        (shortFiniteDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le n) k i j z)
      (fderiv ℝ (globalDeckChange (𝓡 4) (incomingMatchedCharts x d S anchor hn B)
        (shortFiniteDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le n) k i j) z v)
      (fderiv ℝ (globalDeckChange (𝓡 4) (incomingMatchedCharts x d S anchor hn B)
        (shortFiniteDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le n) k i j) z w) =
      (P037IncomingMetric.nativeMetric x d n hn S anchor B hS).tensor i z v w := by
  letI := P037IncomingShort.chartedSpace x d B.gamma B.gamma_pos B.gamma_lt_width.le
  apply tangent_isometry_coordinates (𝓡 4) (incomingMatchedCharts x d S anchor hn B)
    (P037IncomingShort.charts_cover x d B.gamma B.gamma_pos B.gamma_lt_width.le)
    (P037IncomingMetric.nativeMetric x d n hn S anchor B hS)
    (shortFiniteDiffeomorph x d B.gamma B.gamma_pos B.gamma_lt_width.le n k)
    (fun p a b => ?_) i j z hz v w
  exact nativeFinite_metric (𝓡 4) (positiveDeck x d n)
    (nativeRotation_short_smooth x d B.gamma B.gamma_pos B.gamma_lt_width.le (deckCircle n 1))
    (positiveDeck_period x d n (NeZero.pos n))
    (incomingTensor x d n hn S anchor B hS) (incoming_generator x d n hn S anchor B hS) k p a b
end Incoming

section Outgoing
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "K" => modelWithCornersEuclideanHalfSpace 4
local instance : ChartedSpace (EuclideanHalfSpace 4) (CapFilledCarrier x d n) :=
  capFilledChartedSpace x d n (NeZero.pos n)
local instance : ChartedSpace BoundaryCoord (OutgoingBoundary x d n) :=
  outgoingBoundaryChartedSpace x d n (NeZero.pos n)

theorem outgoing_generator (p : N) (v w : E4) :
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B;
    outgoingTensor x d n hn S anchor B hS (outgoingActualPositiveDeck x d n hn p)
      (mfderiv (𝓡 4) (𝓡 4) (outgoingActualPositiveDeck x d n hn) p v)
      (mfderiv (𝓡 4) (𝓡 4) (outgoingActualPositiveDeck x d n hn) p w) =
      outgoingTensor x d n hn S anchor B hS p v w := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  have hc : p ∈ range (leftInclusion (outgoingActualNativeOverlap x d n hn)) ∪
      range (actualGG40SignedTailPosting x d n hn S anchor B) := by
    rw [actualGG40SignedTailPosting_cover];trivial
  rcases hc with ⟨a,rfl⟩ | ⟨q,rfl⟩
  · exact isometry_on_posting (𝓡 4) K (outgoingCapPosting x d n hn S anchor B hS)
      (outgoingCapPosting_source x d n hn S anchor B hS)
      (P037OutgoingMetric.capMetric x d n hn S anchor B) (outgoingTensor x d n hn S anchor B hS)
      (outgoing_cap_readback x d n hn S anchor B hS)
      (outgoingActualPositiveDeck x d n hn) (P037OutgoingDeck.positiveDeck_smooth x d n hn S anchor B hS)
      (outgoingActualPositiveDeckInterior x d n) (P037OutgoingDeck.capDeck_smooth x d n)
      (outgoingActualPositiveDeck_on_left x d n hn)
      (outgoing_cap_generator x d n hn S anchor B) a v w
  · exact isometry_on_posting (𝓡 4) OutgoingNativeProductModel (outgoingTailPosting x d n hn S anchor B hS)
      (outgoingTailPosting_source x d n hn S anchor B hS)
      (P037OutgoingMetric.tailMetric x d n hn S anchor B) (outgoingTensor x d n hn S anchor B hS)
      (outgoing_tail_readback x d n hn S anchor B hS)
      (outgoingActualPositiveDeck x d n hn) (P037OutgoingDeck.positiveDeck_smooth x d n hn S anchor B hS)
      (P037OutgoingDeck.shortTailDeck x d n hn S anchor B)
      (P037OutgoingDeck.shortTailDeck_smooth x d n hn S anchor B)
      (P037OutgoingDeck.shortTailDeck_posting x d n hn S anchor B)
      (outgoing_tail_generator x d n hn S anchor B) q v w

theorem outgoing_global_chart (k : ZMod n) (i j) (z : NativeE 4)
    (hz :
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B;
    z ∈ (globalDeckChange (𝓡 4) (outgoingMatchedCharts x d S hS anchor hn B)
      (outgoingCapFiniteDiffeomorph x d S hS anchor hn B) k i j).source)
    (v w : NativeE 4) :
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B;
    (P037OutgoingMetric.nativeMetric x d n hn S anchor B hS).tensor j
      (globalDeckChange (𝓡 4) (outgoingMatchedCharts x d S hS anchor hn B)
        (outgoingCapFiniteDiffeomorph x d S hS anchor hn B) k i j z)
      (fderiv ℝ (globalDeckChange (𝓡 4) (outgoingMatchedCharts x d S hS anchor hn B)
        (outgoingCapFiniteDiffeomorph x d S hS anchor hn B) k i j) z v)
      (fderiv ℝ (globalDeckChange (𝓡 4) (outgoingMatchedCharts x d S hS anchor hn B)
        (outgoingCapFiniteDiffeomorph x d S hS anchor hn B) k i j) z w) =
      (P037OutgoingMetric.nativeMetric x d n hn S anchor B hS).tensor i z v w := by
  letI := P037OutgoingAtlas.chartedSpace x d n hn S anchor B
  apply tangent_isometry_coordinates (𝓡 4) (outgoingMatchedCharts x d S hS anchor hn B)
    (P037OutgoingAtlas.charts_cover x d n hn S anchor B)
    (P037OutgoingMetric.nativeMetric x d n hn S anchor B hS)
    (outgoingCapFiniteDiffeomorph x d S hS anchor hn B k) (fun p a b => ?_) i j z hz v w
  exact nativeFinite_metric (𝓡 4) (outgoingActualPositiveDeckHomeomorph x d n hn)
    (P037OutgoingDeck.positiveDeck_smooth x d n hn S anchor B hS)
    (outgoingActualPositiveDeck_iterate_period x d n hn)
    (outgoingTensor x d n hn S anchor B hS) (outgoing_generator x d n hn S anchor B hS) k p a b
end Outgoing

#print axioms incoming_generator
#print axioms outgoing_generator
#print axioms incoming_global_chart
#print axioms outgoing_global_chart
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037AuxiliaryDeckMetric
