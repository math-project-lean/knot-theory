import P037TwoNativeSourceMetric
import P037TwoNativeCapMetric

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

theorem two_target_tensor (j k : Normalized809Index x d n S) (y : E4) :
    (P037PairedTwoNative.nativeMetricView x d n S hn anchor w hS j k).tensor
      (0 : Fin (w.Q.D7.charts.finite.size+1+1)) y =
      sourceTensor x d n S hn anchor w hS k y :=
  ContinuousLinearMap.ext (fun v => ContinuousLinearMap.ext
    (fun t => P037FullNativeMatching.two_cap_metric x d n S hn anchor w hS j k y v t))

#print axioms two_target_tensor
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037PairedSourceMetric
