import P037PairedNativeAtlas

/-! Actual prescribed metrics on auxiliary finite selections of the SAME
original normalized native chart family. Old selected charts retain exactly
their old metric; extra charts use the actual original D5 and physical tuple.
No metric equality, orientation or Hodge result is an input premise. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
open Set Function Filter Topology MeasureTheory
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037PairedNative
open Geometry.GG02.NormalizedFamily809 Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001 SourceActualTwoCapComplement
open SourceActualTwoCapMetricPieces001
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry

universe u v
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (w : P037SameWitness.Paired x d n S hn anchor) (hS : S.GeometryConditions)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
local instance : MeasurableSpace (CapFilledCarrier x d n) := borel _
local instance : BorelSpace (CapFilledCarrier x d n) := ⟨rfl⟩

/-- A named native-metric view hides only the large prescribed-provider
schema in the type; its body is exactly the same actual GG08 metric. -/
def nativeMetricView (j : Normalized809Index x d n S) :
    NativeMetricData (atlas x d n S hn anchor w j).native :=
  (metric x d n S hn anchor w hS j).metric

/-- Named readout of the unchanged actual old selected tensor. -/
def originalTensorView (i : w.Q.D7.native.Chart) (z : E4) : E4 →L[ℝ] E4 →L[ℝ] ℝ :=
  w.Q.D8.metric.tensor i z

theorem originalTensorView_read (j : Normalized809Index x d n S)
    (i : w.Q.D7.native.Chart) (z v t : E4) :
    (nativeMetricView x d n S hn anchor w hS j).tensor i.succ z v t =
      originalTensorView x d n S hn anchor w i z v t :=
  old_metric_unchanged x d n S hn anchor w hS j i z v t

#print axioms nativeMetricView
#print axioms originalTensorView_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037PairedNative
