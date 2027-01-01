import AxisMetricContinuityUniqueness
import OutgoingRegularMetricConditional
import Outgoing720ActualGlobalAxisDistance
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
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
theorem originalOutgoing_actual_regular_metric_readback
    (M : MetricSpace ClosedBall4)
    (a b : CapFilledCarrier x d n)
    (ha : a∈range (capCoverInclusion x d n)) (hb : b∈range (capCoverInclusion x d n)) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ∀ (pull : ∀ a b, M.toEMetricSpace.edist (capBranchedProjection x d n a) (capBranchedProjection x d n b)=
      finiteDeckDistance n (SourceCapFullDiskTransition.capFilledPositiveDeck x d n)
        (ambientIntrinsic (𝓡∂ 4) g univ) a b),
    M.toEMetricSpace.edist (capBranchedProjection x d n a) (capBranchedProjection x d n b)=
      ambientIntrinsic (𝓡∂ 4) (KnotHolonomy.ContractRevision20261110.SourceActualCapProjectionMetric001.capDownstairsMetric x d n hn g)
        (SourceActualCapEvenlyCovered.capPuncturedBallOpen x d)
        (capBranchedProjection x d n a) (capBranchedProjection x d n b) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro pull
  apply Outgoing717.original_outgoing_quotient_eq_regular_of_global_deletion x d n hn g
    tuple.2.2.2.1 M a b ha hb tuple.2.2.1 pull
  intro u v hu hv
  have hu' : u∉range (capBranchInclusion x d n) := by
    rwa [originalOutgoingPuncture_range_readback] at hu
  have hv' : v∉range (capBranchInclusion x d n) := by
    rwa [originalOutgoingPuncture_range_readback] at hv
  have h := outgoing720_actual_global_axisDistance x d n hn g tuple.2.1 ⊤ u v hu' hv' tuple.2.2.1.continuous
  simpa only [TopologicalSpace.Opens.coe_top, ←compl_eq_univ_diff, ←originalOutgoingPuncture_range_readback x d n] using h
#print axioms originalOutgoing_actual_regular_metric_readback
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
