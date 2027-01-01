import P037PairedNativeTensorView
import P037OutgoingOriginalCapHodge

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
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OutgoingPaired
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

open P037PairedNative Geometry.GG02.Outgoing809 Geometry.GG02.Reentry983
open P037BandFields P037Matching P037OriginalFlat
variable [NeZero n]

/-- The added actual outgoing chart uses precisely the retained normalized
1031 tensor of the same physical witness B. -/
theorem normalized_metric (q : actual962FullPiece x d n) (y v t : E4) :
    (nativeMetricView x d n S hn anchor w hS (.inl q)).tensor
      (0 : Fin (w.Q.D7.charts.finite.size+1)) y v t =
    GG08Reentry1031.outgoing1031Tensor x d n S hn w.B.g q y v t := by
  calc
    _ = GG08Reentry1034.selected1034Tensor x d n S hn w.B.g
        (atlas x d n S hn anchor w (.inl q))
        (0 : Fin (w.Q.D7.charts.finite.size+1)) y v t :=
      congrArg (fun f => f (0 : Fin (w.Q.D7.charts.finite.size+1)) y v t)
        (nativeMetricView_actualTensor x d n S hn anchor w hS (.inl q))
    _ = _ := rfl

variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]

def normalizedPacketEquiv (q : actual962FullPiece x d n) (y : E4) :=
  calibratedScalarOneSD nativeBasis
    (GG08Reentry1031.outgoing1031Tensor x d n S hn w.B.g q y)
    ((nativeMetricView x d n S hn anchor w hS (.inl q)).tensor
      (0 : Fin (w.Q.D7.charts.finite.size+1)) y)
    (ContinuousLinearEquiv.refl ℝ E4) (LinearIsometryEquiv.refl ℝ F)
    1 1 (by simp) (by simp)
    (by change 0 < (1:ℝ) * (LinearMap.id : E4 →ₗ[ℝ] E4).det * 1; simp)
    (fun v t => normalized_metric x d n S hn anchor w hS q y v t)

#print axioms normalized_metric
#print axioms normalizedPacketEquiv
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P037OutgoingPaired
