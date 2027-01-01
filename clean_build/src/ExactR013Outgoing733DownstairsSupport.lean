import ExactR013Outgoing733OpenSupport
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
theorem exactR013Outgoing733_nu_open_pos
    (U : Set ClosedBall4) (hU : IsOpen U) (hne : U.Nonempty) : 0 < nu U := by
  obtain ⟨y,hy⟩ := hne
  obtain ⟨a,ha⟩ := SourceCapProjectionMatchingNeighborhood.capBranchedProjection_surjective x d n y
  have hp := exactR013Outgoing733_sigma_open_pos x d n S hn k g sigma nu W V tuple
    (capBranchedProjection x d n ⁻¹' U)
    (hU.preimage (SourceCapBranchedTopology.capBranchedProjection_continuous x d n))
    ⟨a,by simpa only [Set.mem_preimage,ha] using hy⟩
  rw [← exactR013Outgoing722_set_mass x d n S hn k g sigma nu W V tuple U hU.measurableSet] at hp
  by_contra h
  have hz : nu U=0 := le_antisymm (not_lt.mp h) (bot_le)
  rw [hz,mul_zero] at hp
  exact (lt_irrefl _ hp)
#print axioms exactR013Outgoing733_nu_open_pos
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
