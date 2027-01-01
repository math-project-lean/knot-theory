import Finite722BallPreimage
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

include tuple
theorem exactR013Outgoing722_set_mass
    (E : Set ClosedBall4) (hE : MeasurableSet E) :
    (n : ℝ≥0∞)*nu E=sigma (capBranchedProjection x d n ⁻¹' E) := by
  have scale : (n : ℝ≥0∞) • nu=Measure.map (capBranchedProjection x d n) sigma :=
    tuple.2.2.2.2.2.2.2.2.2.1
  have eq := congrArg (fun μ : Measure ClosedBall4=>μ E) scale
  rw [Measure.smul_apply,Measure.map_apply] at eq
  · exact eq
  · exact SourceCapBranchedTopology.capBranchedProjection_continuous x d n |>.measurable
  · exact hE
#print axioms exactR013Outgoing722_set_mass
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
