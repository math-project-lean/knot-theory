import P015SameOutgoingCollarMeasure

/-! Literal embeddings of smaller time intervals into the unchanged
outgoing collar. The parameter and physical cap map are the old maps. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 250000
open Set Function MeasureTheory Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OutgoingCollarSliceGeometry
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMeasureTransport001
open Geometry.GG41Original Geometry.GG41OutgoingPhysicalMeasure

def timeInclusion {a b : ℝ} (hab : a≤b) : outgoingSmallTime a → outgoingSmallTime b :=
  fun t=>⟨t.val,t.property.1,t.property.2.trans_le hab⟩

theorem timeInclusion_isOpenEmbedding {a b : ℝ} (hab : a≤b) :
    IsOpenEmbedding (timeInclusion hab) := by
  have hsub : (outgoingSmallTime a:Set ℝ)⊆outgoingSmallTime b :=
    fun t ht=>⟨ht.1,ht.2.trans_le hab⟩
  change IsOpenEmbedding (Set.inclusion hsub)
  exact IsOpenEmbedding.inclusion hsub
    ((outgoingSmallTime a).isOpen.preimage continuous_subtype_val)

theorem timeInclusion_comap {a b : ℝ} (hab : a≤b) :
    Measure.comap (timeInclusion hab) (outgoingAcceptedRawTimeMeasure b)=
      outgoingAcceptedRawTimeMeasure a := by
  have he := (timeInclusion_isOpenEmbedding hab).measurableEmbedding
  have hb := MeasurableEmbedding.subtype_coe (outgoingSmallTime b).isOpen.measurableSet
  change Measure.comap (timeInclusion hab)
    (Measure.comap (Subtype.val : outgoingSmallTime b→ℝ) volume)=_
  exact Measure.comap_comap (fun s hs=>he.measurableSet_image.mpr hs)
    hb.injective (fun s hs=>hb.measurableSet_image.mpr hs) (volume:Measure ℝ)

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem physicalCap_isOpenEmbedding (a : ℝ) (ha : a≤capAttachmentWidth x d) :
    IsOpenEmbedding (outgoingPhysicalProductCap x d a ha) := by
  have ht : IsOpenEmbedding (outgoingSmallTimeToAttachment x d a ha) := by
    exact timeInclusion_isOpenEmbedding ha
  exact (outgoingAttachmentClosedPoint_isOpenEmbedding x d).comp
    ((capAttachmentCapPoint_isOpenEmbedding x d).comp
      (IsOpenEmbedding.id.prodMap ht))

theorem physicalCap_comp_inclusion {a b : ℝ}
    (hab : a≤b) (hb : b≤capAttachmentWidth x d) :
    outgoingPhysicalProductCap x d b hb ∘ Prod.map id (timeInclusion hab)=
      outgoingPhysicalProductCap x d a (hab.trans hb) := by
  funext p
  rfl

#print axioms timeInclusion_comap
#print axioms physicalCap_isOpenEmbedding
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OutgoingCollarSliceGeometry

