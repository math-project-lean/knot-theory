import ExactR013Outgoing725ChartNullClass
noncomputable section
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold MeasureTheory Bundle
open scoped Topology Manifold ContDiff
open scoped ENNReal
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
variable (g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (sigma : Measure (CapFilledCarrier x d n)) (nu : Measure ClosedBall4)
    (W : TopologicalSpace.Opens (CapFilledCarrier x d n)) (V : TopologicalSpace.Opens ClosedBall4)
    (tuple : ActualOutgoingPhysicalTuple x d n S hn k g sigma nu W V)

open SourceCornerChartMeasure SourceChartMetricDensity SourceCornerChartImageMeasure SourceCornerChartNullMeasure
open SourceCapFilledCompact SourceCapFilledHausdorff
include tuple
theorem exactR013Outgoing725_global_null_iff
    (B : Set (CapFilledCarrier x d n)) (hB : MeasurableSet B) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    sigma B=0 ↔ ∀ p : CapFilledCarrier x d n,
      volume ((cornerChartPoint (𝓡∂ 4) p) ⁻¹' B ∩ cornerChartTarget (𝓡∂ 4) p)=0 := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI : CompactSpace (CapFilledCarrier x d n) := capFilled_compactSpace x d n hn
  letI : T2Space (CapFilledCarrier x d n) := capFilled_t2Space x d n
  constructor
  · intro h p
    exact (exactR013Outgoing725_chart_null_iff x d n S hn k g sigma nu W V tuple p B hB).mp
      (measure_mono_null inter_subset_left h)
  · intro h
    apply measure_zero_of_all_chart_zero (𝓡∂ 4) sigma B hB
    intro p
    rw [Measure.restrict_apply hB]
    exact (exactR013Outgoing725_chart_null_iff x d n S hn k g sigma nu W V tuple p B hB).mpr (h p)
#print axioms exactR013Outgoing725_global_null_iff
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
