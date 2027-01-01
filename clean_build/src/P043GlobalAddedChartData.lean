import P043GlobalAddedChartBase


/-! The original connection and tensor family on an auxiliary finite
selection containing one extra original chart. The metric, D5, D20 and
full model family are supplied by the same original witness. This is only
an internal chart presentation for proving the original norm estimates. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option maxRecDepth 8192
open Set Function Filter Manifold MeasureTheory
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalAddedChartData
open Geometry.GG02.NormalizedFamily809 Geometry.GG41Original GG28Construction
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint ASDCharacteristicNumbers
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u

private theorem tensor_congr {X : Type u} [TopologicalSpace X] (A : NativeAtlasData X)
    (g h : NativeMetricData A) (he : g=h) (i : A.Chart) (z : A.Model) :
    g.tensor i z=h.tensor i z := congrArg (fun G : NativeMetricData A=>G.tensor i z) he

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) [NeZero n] (anchor : Circle)
  (w : P037SameWitness.Paired x d n S hn anchor) (hS : S.GeometryConditions)
  (hAb : EndpointIndexContracts.AbelianBoundary S) (pos : PositiveNormalConvention S)
  (hR : ReductionEndCondition S.bundle S.normalReduction)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local notation "J" => Normalized809Index x d n S
local notation "D7" j => P037PairedNative.atlas x d n S hn anchor w j
local notation "D20" => P026OriginalContext.originalD20 x d n S anchor


set_option maxHeartbeats 60000 in
theorem old_metric (j : J) (i : w.Q.D7.native.Chart) (z : E4) :
    ((D8 x d n S hn anchor w hS j).metric.tensor i.succ z : E4→L[ℝ]E4→L[ℝ]ℝ)=
      P037PairedNative.originalTensorView x d n S hn anchor w i z := by
  have hleft :
      ((D8 x d n S hn anchor w hS j).metric.tensor i.succ z : E4→L[ℝ]E4→L[ℝ]ℝ)=
      ((P037PairedNative.nativeMetricView x d n S hn anchor w hS j).tensor i.succ z : E4→L[ℝ]E4→L[ℝ]ℝ) :=
    tensor_congr (D7 j).native _ _ (metric_read x d n S hn anchor w hS j) i.succ z
  have hright :
      ((P037PairedNative.nativeMetricView x d n S hn anchor w hS j).tensor i.succ z : E4→L[ℝ]E4→L[ℝ]ℝ)=
      P037PairedNative.originalTensorView x d n S hn anchor w i z := by
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro t
    exact P037PairedNative.originalTensorView_read x d n S hn anchor w hS j i z v t
  exact hleft.trans hright

#print axioms old_metric
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043GlobalAddedChartData
