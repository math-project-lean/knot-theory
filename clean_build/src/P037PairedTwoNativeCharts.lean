import P037AllOriginalNativeMetric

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

def charts (j k : Normalized809Index x d n S) : GG06Data x d n S hn :=
  P037NativeScalarTransfer.augment x d n S hn
    (P037NativeScalarTransfer.augment x d n S hn w.Q.D7.charts j) k

def atlas (j k : Normalized809Index x d n S) : GG07Data x d n S hn :=
  GG07Data.ofRegistered (charts x d n S hn anchor w j k) w.Q.g w.Q.D5


#print axioms atlas
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037PairedTwoNative
