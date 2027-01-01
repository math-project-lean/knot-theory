import P015OutgoingCollarOpen
import P015OutgoingNativeRegion

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceActualCapIntrinsicCollar SourceActualCapBoundaryNormalTrivialization
open SourceCapBoundaryRootData SourceCapNativeTubeDiffeomorph SourceActualCapNormalCharts
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

def outgoingFullCapHomeomorph : OutgoingProductCollar x d n ≃ₜ outgoingFilledCapCollarOpen x d n :=
  (outgoingFullProductHomeomorph x d n hn).trans (outgoingGraphCapHomeomorph x d n)

@[simp] theorem outgoingFullCapHomeomorph_apply (z : OutgoingProductCollar x d n) :
    (outgoingFullCapHomeomorph x d n hn z).val = (outgoingFullProductMap x d n z).val.2 := rfl

theorem outgoingSmallTimeToAttachment_isOpenEmbedding (δ : ℝ) (hδ : δ ≤ capAttachmentWidth x d) :
    Topology.IsOpenEmbedding (outgoingSmallTimeToAttachment x d δ hδ) := by
  apply Topology.IsOpenEmbedding.of_comp _ (capAttachmentTimeOpen x d).isOpen.isOpenEmbedding_subtypeVal
  exact (outgoingSmallTime δ).isOpen.isOpenEmbedding_subtypeVal

theorem outgoingNativeSmallProduct_isOpenEmbedding (R : CapMetricRootData x d n)
    (p : CapSurface x) (a₀ : CapSmoothFullDomain x d p) (W : Set (CollarNormalSource x d))
    (hW : IsOpen W) (δ : ℝ) (hδ : δ ≤ capAttachmentWidth x d) :
    Topology.IsOpenEmbedding (outgoingNativeSmallProduct x d n hn R p a₀ W hW δ hδ) :=
  (outgoingNativeBoundaryOpen x d n hn R p a₀ W hW).isOpen.isOpenEmbedding_subtypeVal.prodMap
    (outgoingSmallTimeToAttachment_isOpenEmbedding x d δ hδ)

theorem outgoingNativeSmallCap_isOpenEmbedding (R : CapMetricRootData x d n)
    (p : CapSurface x) (a₀ : CapSmoothFullDomain x d p) (W : Set (CollarNormalSource x d))
    (hW : IsOpen W) (δ : ℝ) (hδ : δ ≤ capAttachmentWidth x d) :
    Topology.IsOpenEmbedding (fun z => (outgoingFullProductMap x d n
      (outgoingNativeSmallProduct x d n hn R p a₀ W hW δ hδ z)).val.2) := by
  have h := (outgoingFilledCapCollarOpen x d n).isOpen.isOpenEmbedding_subtypeVal.comp
    ((outgoingFullCapHomeomorph x d n hn).isOpenEmbedding.comp
      (outgoingNativeSmallProduct_isOpenEmbedding x d n hn R p a₀ W hW δ hδ))
  exact h

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41Original
