import P037PairedNativeTensorView
import P037IncomingPairedCoordinates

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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037IncomingPaired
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

open P037PairedNative P037IncomingOriginalCap P037IncomingGeometry P030ExactHodge
open KnotHolonomy.ContractRevision20261110 SourceActualIncomingUnknotCollar001
open SourceActualIncomingGlobalMetric001 SourceOpenInclusionSmooth001

variable (center : incomingCapBall) (y : E4)
  (hy : y∈(incomingOriginalChart center).source)

/-- The normalized actual incoming chart and the stored own raw cap metric
are the identical original ball tensor, including every source-axis point. -/
def actual_own_cap_metric (v t : E4) := by
  have h1 := congrArg (fun f => f (0 : Fin (w.Q.D7.charts.finite.size+1)) y v t)
    (nativeMetricView_actualTensor x d n S hn anchor w hS (.inr (.inl center)))
  have h2 : GG08Reentry1034.selected1034Tensor x d n S hn w.B.g
      (atlas x d n S hn anchor w (.inr (.inl center)))
      (0 : Fin (w.Q.D7.charts.finite.size+1)) y v t =
    incomingGlobalTensor x d S hn (incomingOriginalChart center y)
      (mfderiv (𝓡 4) (𝓡 4) (incomingOriginalChart center) y v)
      (mfderiv (𝓡 4) (𝓡 4) (incomingOriginalChart center) y t) := rfl
  have h3 := congrArg (fun L : E4 →L[ℝ] E4 =>
    incomingGlobalTensor x d S hn (incomingOriginalChart center y) (L v) (L t))
    (original_tangent_identity center y hy)
  have h4 := congrArg (fun p : incomingCapBall => incomingGlobalTensor x d S hn p v t)
    (original_point_eq_ball center y hy)
  exact h1.trans (h2.trans (h3.trans (h4.trans
    (actual_cap_tensor x d n S hS hn anchor w.B y (ball_mem center y hy) v t).symm)))

#print axioms actual_own_cap_metric
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037IncomingPaired
