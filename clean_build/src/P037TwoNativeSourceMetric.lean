import P037PairedTwoNativeMetric
import P037PairedNativeTensorView
import P037CalibratedFieldTransport
import P037BandFieldBase

/-! The same added original cap chart has the identical prescribed tensor
in the one-added and two-added finite selections. This removes only the
selection index spelling; the tangent, original metric and coefficient are
unchanged. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096
open Set Function Filter Topology MeasureTheory
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037PairedSourceMetric
open Geometry.GG02.NormalizedFamily809 Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapComplement
open SourceActualTwoCapMetricPieces001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open P037BandFields P037Matching

universe u v
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (w : P037SameWitness.Paired x d n S hn anchor) (hS : S.GeometryConditions)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

/-- Prescribed tensor of an actual original SOURCE chart, independent of
any target cap choice. The single-added index is this exact source chart. -/
def sourceTensor (j : Normalized809Index x d n S) :=
  (P037PairedNative.nativeMetricView x d n S hn anchor w hS j).tensor
    (0 : Fin (w.Q.D7.charts.finite.size+1))

variable (j k : Normalized809Index x d n S) (z : E4)

theorem two_source_metric (v t : E4) :
    (P037PairedTwoNative.nativeMetricView x d n S hn anchor w hS j k).tensor
      (1 : Fin (w.Q.D7.charts.finite.size+1+1)) z v t =
      sourceTensor x d n S hn anchor w hS j z v t := by
  have h1 := congrArg (fun f => f (1 : Fin (w.Q.D7.charts.finite.size+1+1)) z v t)
    (P037PairedTwoNative.nativeMetricView_actualTensor x d n S hn anchor w hS j k)
  have h2 := congrArg (fun f => f (0 : Fin (w.Q.D7.charts.finite.size+1)) z v t)
    (P037PairedNative.nativeMetricView_actualTensor x d n S hn anchor w hS j)
  have hm : GG08Reentry1034.selected1034Tensor x d n S hn w.B.g
      (P037PairedTwoNative.atlas x d n S hn anchor w j k)
      (1 : Fin (w.Q.D7.charts.finite.size+1+1)) z v t =
    GG08Reentry1034.selected1034Tensor x d n S hn w.B.g
      (P037PairedNative.atlas x d n S hn anchor w j)
      (0 : Fin (w.Q.D7.charts.finite.size+1)) z v t := rfl
  exact h1.trans (hm.trans h2.symm)

theorem two_source_tensor :
    (P037PairedTwoNative.nativeMetricView x d n S hn anchor w hS j k).tensor
      (1 : Fin (w.Q.D7.charts.finite.size+1+1)) z =
      sourceTensor x d n S hn anchor w hS j z :=
  ContinuousLinearMap.ext (fun v => ContinuousLinearMap.ext
    (fun t => two_source_metric x d n S hn anchor w hS j k z v t))

#print axioms sourceTensor
#print axioms two_source_metric
#print axioms two_source_tensor
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037PairedSourceMetric
