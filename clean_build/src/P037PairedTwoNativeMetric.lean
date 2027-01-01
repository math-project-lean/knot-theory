import P037PairedTwoNativeCharts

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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037PairedTwoNative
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

def metric (j k : Normalized809Index x d n S) :=
  P037AllNativeMetric.metricForAtlas x d n S hn anchor w.B hS
    (atlas x d n S hn anchor w j k) (w.Q.betaEq.trans w.beta_eq)

/-- The exact original prescribed metric on the two added native charts. -/
def nativeMetricView (j k : Normalized809Index x d n S) :
    NativeMetricData (atlas x d n S hn anchor w j k).native :=
  (metric x d n S hn anchor w hS j k).metric

theorem nativeMetricView_actualTensor (j k : Normalized809Index x d n S) :
    (nativeMetricView x d n S hn anchor w hS j k).tensor =
      GG08Reentry1034.selected1034Tensor x d n S hn w.B.g
        (atlas x d n S hn anchor w j k) :=
  (metric x d n S hn anchor w hS j k).actualTensor

#print axioms metric
#print axioms nativeMetricView
#print axioms nativeMetricView_actualTensor
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037PairedTwoNative
