import Relative827OriginalReadback
import Outgoing819OriginalRelativeTopology
import Intrinsic805PseudoEMetric
import Intrinsic805CompletionTransport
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
theorem outgoing827_relative_completion_iff
    (F : Set (CapFilledCarrier x d n)) (op : IsOpen F) (q : F)
    {ι : Type*} (l : Filter ι) (a : ι→F) :
    let original := Tendsto (fun i=>(a i).val) l (𝓝 q.val)
    letI := capFilledChartedSpace x d n hn
    letI := capFilledIsManifold x d n hn
    let D := intrinsic805PseudoEMetric (𝓡∂ 4) g F
    letI : PseudoEMetricSpace F := D
    letI : EDist F := D.toEDist
    letI : UniformSpace F := D.toUniformSpace
    letI : TopologicalSpace F := D.toUniformSpace.toTopologicalSpace
    original ↔ Tendsto (fun i=>(a i : UniformSpace.Completion F)) l
      (𝓝 (q : UniformSpace.Completion F)) := by
  intro original
  letI := capFilledChartedSpace x d n hn
  letI := capFilledIsManifold x d n hn
  intro D
  letI : PseudoEMetricSpace F := D
  letI : EDist F := D.toEDist
  letI : UniformSpace F := D.toUniformSpace
  letI : TopologicalSpace F := D.toUniformSpace.toTopologicalSpace
  letI : CompactSpace (CapFilledCarrier x d n) := capFilled_compactSpace x d n hn
  letI : T2Space (CapFilledCarrier x d n) := capFilled_t2Space x d n
  constructor
  · intro ha
    have hz := relative819_tendsto_zero (𝓡∂ 4) g tuple.2.1 tuple.2.2.1.continuous
      F op q.val q.property l (fun i=>(a i).val) (fun _=>q.val) ha tendsto_const_nhds
    have h : Tendsto a l (𝓝 q) := tendsto_iff_edist_tendsto_0.mpr hz
    exact (UniformSpace.Completion.continuous_coe F).continuousAt.tendsto.comp h
  · intro ha
    have h : Tendsto a l (𝓝 q) :=
      (UniformSpace.Completion.isUniformInducing_coe F).isInducing.tendsto_nhds_iff.mpr ha
    have hz := tendsto_iff_edist_tendsto_0.mp h
    exact relative827_zero_implies_original (𝓡∂ 4) g tuple.2.1 tuple.2.2.1.continuous
      F q.val l (fun i=>(a i).val) hz
#print axioms outgoing827_relative_completion_iff
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
