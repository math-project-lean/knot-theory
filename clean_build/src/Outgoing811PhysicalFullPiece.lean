import Outgoing720ActualGlobalAxisDistance
import ExactR013OutgoingGlobalLengthConvergence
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
variable (g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ)
    (sigma : Measure (CapFilledCarrier x d n)) (nu : Measure ClosedBall4)
    (W : TopologicalSpace.Opens (CapFilledCarrier x d n)) (V : TopologicalSpace.Opens ClosedBall4)
    (tuple : ActualOutgoingPhysicalTuple x d n S hn k g sigma nu W V)

include tuple
theorem outgoing811_physical_full_piece
    (F : TopologicalSpace.Opens (CapFilledCarrier x d n)) (P : Set (CapFilledCarrier x d n))
    (puncture : P=(F : Set _) \ range (capBranchInclusion x d n))
    (a b : CapFilledCarrier x d n)
    (ha : a∉range (capBranchInclusion x d n)) (hb : b∉range (capBranchInclusion x d n)) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    ambientIntrinsic (𝓡∂ 4) g P a b=ambientIntrinsic (𝓡∂ 4) g F a b ∧
    ∀ l : ℝ,ambientPathLength (𝓡∂ 4) g F a b l →
    ∃ L : ℕ → ℝ,
      (∀ j,ambientPathLength (𝓡∂ 4) g P a b (L j)) ∧
      (∀ j,|L j-l|<1/((j:ℝ)+1)) ∧ Tendsto L atTop (𝓝 l) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  rw [puncture]
  refine ⟨outgoing720_actual_global_axisDistance x d n hn g tuple.2.1 F a b ha hb tuple.2.2.1.continuous,?_⟩
  exact exactR013Outgoing_actual_global_length_convergence x d n S hn k g sigma nu W V tuple F a b ha hb
#print axioms outgoing811_physical_full_piece
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
