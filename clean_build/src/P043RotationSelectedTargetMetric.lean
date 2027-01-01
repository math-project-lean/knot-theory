import P043RotationSelectedMetricIndex
import P043RotationSelectedMetricProjection

set_option linter.unusedSectionVars false

/-! The unchanged original selected metric equality, isolated from the
genuine target SOURCE binder and target core construction. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationSelectedTarget
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open Geometry.GG02.NormalizedFamily809
open P037PairedSourceMetric
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hS : S.GeometryConditions)
  (anchor : Circle) (hn : 0<n) (w : P037SameWitness.Paired x d n S hn anchor)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

theorem selected_metric (i : w.Q.D7.native.Chart) (z : E4) :
    sourceTensor x d n S hn anchor w hS (w.Q.D7.charts.finite.index i) z=
      w.Q.D8.metric.tensor i z := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro t
  have h0 := congrArg
    (fun f=>f (0 : Fin (w.Q.D7.charts.finite.size+1)) z v t)
    (P037PairedNative.nativeMetricView_actualTensor x d n S hn anchor w hS
      (w.Q.D7.charts.finite.index i))
  have hindex :
      (P037PairedNative.atlas x d n S hn anchor w (w.Q.D7.charts.finite.index i)).charts.finite.index
        (0 : Fin (w.Q.D7.charts.finite.size+1))=w.Q.D7.charts.finite.index i := rfl
  have h1 := congrArg (fun f : E4→E4→L[ℝ]E4→L[ℝ]ℝ=>f z v t)
    (P043RotationSelectedMetricIndex.selected_tensor_index_eq x d n S hn w.B.g
      (P037PairedNative.atlas x d n S hn anchor w (w.Q.D7.charts.finite.index i))
      w.Q.D7 (0 : Fin (w.Q.D7.charts.finite.size+1)) i hindex)
  have h2 := congrArg
    (fun g=>GG08Reentry1034.selected1034Tensor x d n S hn g w.Q.D7 i z v t)
    w.g_eq.symm
  have hfinal := h0.trans (h1.trans (h2.trans
    (congrArg (fun f=>f i z v t) w.Q.D8.actualTensor).symm))
  exact (P043RotationSelectedMetricProjection.source_read x d n S hn anchor w hS
    (w.Q.D7.charts.finite.index i) z v t).trans hfinal

#print axioms selected_metric

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationSelectedTarget
