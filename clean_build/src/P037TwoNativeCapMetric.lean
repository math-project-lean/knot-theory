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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037FullNativeMatching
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

variable (j k : Normalized809Index x d n S) (y : E4)

theorem two_cap_metric (v t : E4) :
    (P037PairedTwoNative.nativeMetricView x d n S hn anchor w hS j k).tensor
      (0 : Fin (w.Q.D7.charts.finite.size+1+1)) y v t =
    (P037PairedNative.nativeMetricView x d n S hn anchor w hS k).tensor
      (0 : Fin (w.Q.D7.charts.finite.size+1)) y v t := by
  have h1 := congrArg (fun f => f (0 : Fin (w.Q.D7.charts.finite.size+1+1)) y v t)
    (P037PairedTwoNative.nativeMetricView_actualTensor x d n S hn anchor w hS j k)
  have h2 := congrArg (fun f => f (0 : Fin (w.Q.D7.charts.finite.size+1)) y v t)
    (P037PairedNative.nativeMetricView_actualTensor x d n S hn anchor w hS k)
  have hm : GG08Reentry1034.selected1034Tensor x d n S hn w.B.g
      (P037PairedTwoNative.atlas x d n S hn anchor w j k)
      (0 : Fin (w.Q.D7.charts.finite.size+1+1)) y v t =
    GG08Reentry1034.selected1034Tensor x d n S hn w.B.g
      (P037PairedNative.atlas x d n S hn anchor w k)
      (0 : Fin (w.Q.D7.charts.finite.size+1)) y v t := rfl
  exact h1.trans (hm.trans h2.symm)

variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]

def twoCapToSingle :=
  calibratedScalarOneSD nativeBasis
    ((P037PairedNative.nativeMetricView x d n S hn anchor w hS k).tensor
      (0 : Fin (w.Q.D7.charts.finite.size+1)) y)
    ((P037PairedTwoNative.nativeMetricView x d n S hn anchor w hS j k).tensor
      (0 : Fin (w.Q.D7.charts.finite.size+1+1)) y)
    (ContinuousLinearEquiv.refl ℝ E4) (LinearIsometryEquiv.refl ℝ F)
    1 1 (by simp) (by simp)
    (by change 0 < (1:ℝ) * (LinearMap.id : E4 →ₗ[ℝ] E4).det * 1; simp)
    (fun v t => two_cap_metric x d n S hn anchor w hS j k y v t)

#print axioms two_cap_metric
#print axioms twoCapToSingle
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037FullNativeMatching
