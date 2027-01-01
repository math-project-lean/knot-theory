import OriginalOutgoingPuncturedSubtypeLength
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceCapBranchedCarrier SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261110.SourceActualCapOrdinaryMetric001
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMetricMeasure013
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
    (S : ASDSetup.Raw.{u} d.disk n (x.omega : ℝ)) (hn : 0<n) (k : Circle)
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩
variable (g : ∀ z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (sigma : Measure (CapFilledCarrier x d n)) (nu : Measure ClosedBall4)
    (W : TopologicalSpace.Opens (CapFilledCarrier x d n)) (V : TopologicalSpace.Opens ClosedBall4)
    (tuple : ActualOutgoingPhysicalTuple x d n S hn k g sigma nu W V)

include tuple
theorem exactR013OutgoingDeck_readback : originalOutgoingDeckMetricInvariant x d n hn g := by
  exact tuple.2.2.2.1

theorem exactR013OutgoingOrdinaryJoinedLength
    (U : Set (originalOutgoingOrdinaryUpstairsOpen x d n))
    (a b : originalOutgoingOrdinaryUpstairsOpen x d n) (l : ℝ) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ambientPathLength (𝓡∂ 4) (originalOutgoingOrdinaryRestriction x d n hn g) U a b l →
    ambientPathLength (𝓡 4) (actualOutgoingMetricTensor x d n hn g)
      (originalOutgoingOrdinaryProjection x d n '' U) (originalOutgoingOrdinaryProjection x d n a)
      (originalOutgoingOrdinaryProjection x d n b) l :=
  originalOutgoingOrdinaryCover_joinedLength x d n hn g
    (exactR013OutgoingDeck_readback x d n S hn k g sigma nu W V tuple) U a b l

theorem exactR013OutgoingPuncturedJoinedLength
    (U : Set (originalOutgoingPuncturedOpen x d n))
    (a b : originalOutgoingPuncturedOpen x d n) (l : ℝ) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ambientPathLength (𝓡∂ 4) (originalOpenCapRestriction x d n hn (originalOutgoingPuncturedOpen x d n) g) U a b l →
    ambientPathLength (𝓡∂ 4) (KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetric001.capDownstairsMetric x d n hn g)
      (capBranchedProjection x d n '' (Subtype.val '' U)) (capBranchedProjection x d n a.val)
      (capBranchedProjection x d n b.val) l :=
  originalOutgoingPuncturedProjection_joinedLength x d n hn g
    (exactR013OutgoingDeck_readback x d n S hn k g sigma nu W V tuple) U a b l
#print axioms exactR013OutgoingDeck_readback
#print axioms exactR013OutgoingOrdinaryJoinedLength
#print axioms exactR013OutgoingPuncturedJoinedLength
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
