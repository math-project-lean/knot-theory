import Outgoing727AxisPlaneVolume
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
open SourceCapBranchedTopology
include tuple
theorem exactR013Outgoing727_sigma_axis :
    sigma (Set.range (capBranchInclusion x d n))=0 := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  have op := capCoverInclusion_range_isOpen x d n
  rw [originalOutgoingPuncture_range_readback] at op
  have meas : MeasurableSet (Set.range (capBranchInclusion x d n)) := by
    simpa only [compl_compl] using op.isClosed_compl.measurableSet
  apply (exactR013Outgoing725_global_null_iff x d n S hn k g sigma nu W V tuple _ meas).mpr
  intro p
  apply measure_mono_null (t:=outgoing727AxisPlane) _ outgoing727_axis_plane_volume
  intro w hw
  exact outgoing727_actual_chart_axis_coordinates x d n hn p w hw.2 hw.1
#print axioms exactR013Outgoing727_sigma_axis
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
