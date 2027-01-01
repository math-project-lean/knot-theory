import P037PairedNativeMetric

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

theorem old_metric_unchanged (j : Normalized809Index x d n S)
    (i : w.Q.D7.native.Chart) (z v t : E4) :
    (metric x d n S hn anchor w hS j).metric.tensor i.succ z v t =
      w.Q.D8.metric.tensor i z v t := by
  calc
    _ = GG08Reentry1034.selected1034Tensor x d n S hn w.B.g
        (atlas x d n S hn anchor w j) i.succ z v t :=
      congrArg (fun f => f i.succ z v t) (metric x d n S hn anchor w hS j).actualTensor
    _ = GG08Reentry1034.selected1034Tensor x d n S hn w.B.g w.Q.D7 i z v t := rfl
    _ = GG08Reentry1034.selected1034Tensor x d n S hn w.Q.g w.Q.D7 i z v t :=
      congrArg (fun g => GG08Reentry1034.selected1034Tensor x d n S hn g w.Q.D7 i z v t) w.g_eq.symm
    _ = w.Q.D8.metric.tensor i z v t :=
      (congrArg (fun f => f i z v t) w.Q.D8.actualTensor).symm

#print axioms old_metric_unchanged
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037PairedNative
