import Selected1034FullTensorV2

/-! Literal index readback of the unchanged original prescribed metric.
The two finite selections may differ, but the chosen original chart is
the same. No new metric or compatibility input is introduced. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 120000
set_option maxRecDepth 8192
open Set Function
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationSelectedMetricIndex
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open KnotHolonomy.ContractRevision20261110 SourceActualTwoCapGluing001
open Geometry.GG02.NormalizedFamily809
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n)
local instance : TopologicalSpace (ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion

theorem selected_tensor_index_eq
    (g : CapFilledCarrier x d n→E4→L[ℝ]E4→L[ℝ]ℝ)
    (A B : GG07Data x d n S hn) (i : A.native.Chart) (j : B.native.Chart)
    (h : A.charts.finite.index i=B.charts.finite.index j) :
    GG08Reentry1034.selected1034Tensor x d n S hn g A i=
      GG08Reentry1034.selected1034Tensor x d n S hn g B j := by
  unfold GG08Reentry1034.selected1034Tensor
  rw [h]

#print axioms selected_tensor_index_eq
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationSelectedMetricIndex
