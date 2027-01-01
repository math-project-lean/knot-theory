import Relative819TendstoZero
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

open SourceCapFilledCompact SourceCapFilledHausdorff
include tuple
theorem outgoing819_original_relative_tendsto_zero
    (F : TopologicalSpace.Opens (CapFilledCarrier x d n))
    (q : CapFilledCarrier x d n) (hq : q∈F)
    {ι : Type*} (l : Filter ι) (a b : ι→CapFilledCarrier x d n)
    (ha : Tendsto a l (𝓝 q)) (hb : Tendsto b l (𝓝 q)) :
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    Tendsto (fun i=>ambientIntrinsic (𝓡∂ 4) g F (a i) (b i)) l (𝓝 0) := by
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  letI : CompactSpace (CapFilledCarrier x d n) := capFilled_compactSpace x d n hn
  letI : T2Space (CapFilledCarrier x d n) := capFilled_t2Space x d n
  exact relative819_tendsto_zero (𝓡∂ 4) g tuple.2.1 tuple.2.2.1.continuous
    F F.isOpen q hq l a b ha hb
#print axioms outgoing819_original_relative_tendsto_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
