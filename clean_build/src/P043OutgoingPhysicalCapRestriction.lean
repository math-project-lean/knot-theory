import P043OutgoingPhysicalMeasurePieces


/-! Exact physical outgoing cap restriction. The existing closed-tail
projection square places all remaining mass outside the physical cap. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 180000
open Set Function MeasureTheory
open scoped Topology ENNReal
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OutgoingPhysicalCapRestriction
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261111.SourceActualTwoCapMeasureTransport001
  (outgoingAttachmentMeasure)
open GG40OutgoingAuxiliary Geometry.GG40OutgoingAuxiliary Geometry.GG41Original
open P043OutgoingPhysicalMeasurePieces
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "Q" => ActualOutgoingAuxiliaryPhysicalCap x d
local instance : MeasurableSpace N := borel _
local instance : BorelSpace N := ⟨rfl⟩
local instance : MeasurableSpace Q := borel _
local instance : BorelSpace Q := ⟨rfl⟩
local instance : MeasurableSpace (capAttachmentBall x d) := borel _
local instance : BorelSpace (capAttachmentBall x d) := ⟨rfl⟩
local instance : MeasurableSpace (Geometry.GG25Canonical.originalFullBoundary x d n) := borel _
local instance : BorelSpace (Geometry.GG25Canonical.originalFullBoundary x d n) := ⟨rfl⟩


theorem projected_closed_tail_not_cap (q : OriginalOutgoingNativeClosedTail x d n) :
    outgoingNativeToPhysical x d n hn (actualOutgoingNativeClosedTailMap x d n hn q)∉
      range (leftInclusion (outgoingAuxiliaryOverlap x d)) := by
  rw [outgoingNativeToPhysical_on_closedTail]
  have h := mem_range_self (originalOutgoingClosedTailProjection x d n q)
    (f:=actualOutgoingPhysicalClosedTailMap x d)
  rwa [actualOutgoingPhysicalClosedTailMap_range] at h

theorem restrict_cap :
    (actualGG40PhysicalSeamMeasure x d n hn S anchor B).restrict
      (range (leftInclusion (outgoingAuxiliaryOverlap x d)))=
      Measure.map (leftInclusion (outgoingAuxiliaryOverlap x d))
        (outgoingAttachmentMeasure x d B.nu) := by
  have hset := (leftInclusion_isOpenEmbedding (outgoingAuxiliaryOverlap x d)).isOpen_range.measurableSet
  have hc := (leftInclusion_isOpenEmbedding (outgoingAuxiliaryOverlap x d)).continuous.measurable
  have ht := (actualOutgoingNativeClosedTailMap_isClosedEmbedding x d n hn).isEmbedding.continuous.measurable
  have hp := (outgoingNativeToPhysical_continuous x d n hn).measurable
  have hpre : (outgoingNativeToPhysical x d n hn ∘ actualOutgoingNativeClosedTailMap x d n hn)⁻¹'
      range (leftInclusion (outgoingAuxiliaryOverlap x d))=∅ := by
    ext q
    exact ⟨fun h=>(projected_closed_tail_not_cap x d n hn q h).elim,False.elim⟩
  have hcap : leftInclusion (outgoingAuxiliaryOverlap x d)⁻¹'
      range (leftInclusion (outgoingAuxiliaryOverlap x d))=univ := by
    ext q
    simp only [mem_preimage,mem_range_self,mem_univ]
  rw [whole_eq_cap_add_tail x d n hn S anchor B,Measure.restrict_add,
    Measure.restrict_map hc hset,hcap,Measure.restrict_univ,tail_component,
    Measure.map_map hp ht,Measure.restrict_smul,
    Measure.restrict_map (hp.comp ht) hset,hpre,Measure.restrict_empty,
    Measure.map_zero,smul_zero,add_zero]

#print axioms restrict_cap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043OutgoingPhysicalCapRestriction
