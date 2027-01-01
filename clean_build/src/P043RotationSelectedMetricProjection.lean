import P037TwoNativeSourceMetric

/-! Literal scalar projection of the original normalized SOURCE metric.
This records the existing definition without comparing two large metric
provider records while elaborating a separate expected equality. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 120000
set_option maxRecDepth 8192
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationSelectedMetricProjection
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open Geometry.GG02.NormalizedFamily809
open P037PairedSourceMetric
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n) (anchor : Circle)
  (w : P037SameWitness.Paired x d n S hn anchor) (hS : S.GeometryConditions)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

theorem source_read (j : Normalized809Index x d n S) (z v t : E4) :
    sourceTensor x d n S hn anchor w hS j z v t=
      (P037PairedNative.nativeMetricView x d n S hn anchor w hS j).tensor
        (0 : Fin (w.Q.D7.charts.finite.size+1)) z v t := rfl

#print axioms source_read
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationSelectedMetricProjection
