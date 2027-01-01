import P015OutgoingAcceptedSmoothTransfer
import P015OutgoingPhysicalMeasureAccess

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function MeasureTheory
open scoped ContDiff Topology Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41OutgoingPhysicalMeasure
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapBranchedTopology
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261111 SourceActualTwoCapMeasureTransport001
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Geometry.SeifertRadialPushIn (ClosedBall4)
open GG01 GG41Original

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (β : ℝ) (hβb : β ≤ capAttachmentWidth x d)

def outgoingBoundaryPhysicalProjection (y : OutgoingBoundary x d n) : UnitS3 := y.val.2

theorem outgoingBoundaryPhysicalProjection_continuous :
    Continuous (outgoingBoundaryPhysicalProjection x d n) := by
  unfold outgoingBoundaryPhysicalProjection
  fun_prop

/-- Literal original physical cap point with the accepted raw time. -/
def outgoingPhysicalProductCap (z : UnitS3 × outgoingSmallTime β) : ClosedBall4 :=
  outgoingAttachmentClosedPoint x d
    (capAttachmentCapPoint x d (z.1,outgoingSmallTimeToAttachment x d β hβb z.2))

theorem outgoingPhysicalProductCap_continuous :
    Continuous (outgoingPhysicalProductCap x d β hβb) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun z : UnitS3 × outgoingSmallTime β =>
    (capAttachmentCapPoint x d (z.1,outgoingSmallTimeToAttachment x d β hβb z.2)).val)
  exact continuous_subtype_val.comp
    ((capAttachmentCapPoint_isOpenEmbedding x d).continuous.comp
      (continuous_fst.prodMk ((outgoingSmallTimeToAttachment_isOpenEmbedding x d β hβb).continuous.comp
        continuous_snd)))

include hn in
theorem outgoingAcceptedProductCap_isOpenEmbedding :
    Topology.IsOpenEmbedding (outgoingAcceptedProductCap x d n β hβb) := by
  exact (outgoingFilledCapCollarOpen x d n).isOpen.isOpenEmbedding_subtypeVal.comp
    ((outgoingFullCapHomeomorph x d n hn).isOpenEmbedding.comp
      ((Homeomorph.refl (OutgoingBoundary x d n)).isOpenEmbedding.prodMap
        (outgoingSmallTimeToAttachment_isOpenEmbedding x d β hβb)))

theorem outgoingAcceptedProductCap_projection (z : OutgoingBoundary x d n × outgoingSmallTime β) :
    capBranchedProjection x d n (outgoingAcceptedProductCap x d n β hβb z) =
      outgoingPhysicalProductCap x d β hβb (outgoingBoundaryPhysicalProjection x d n z.1,z.2) := by
  apply Subtype.ext
  have h := (outgoingFullProductMap x d n
    (z.1,outgoingSmallTimeToAttachment x d β hβb z.2)).property
  rw [outgoingFullProductMap_parameter] at h
  exact h

def outgoingAcceptedPhysicalCollarSet : Set ClosedBall4 :=
  range (outgoingPhysicalProductCap x d β hβb)

theorem outgoingAcceptedPhysicalCollarSet_isOpen :
    IsOpen (outgoingAcceptedPhysicalCollarSet x d β hβb) := by
  have hE : Topology.IsOpenEmbedding (fun z : UnitS3 × outgoingSmallTime β =>
      (capAttachmentCapPoint x d (z.1,outgoingSmallTimeToAttachment x d β hβb z.2)).val) :=
    Metric.isOpen_ball.isOpenEmbedding_subtypeVal.comp
      ((capAttachmentCapPoint_isOpenEmbedding x d).comp
        ((Homeomorph.refl UnitS3).isOpenEmbedding.prodMap
          (outgoingSmallTimeToAttachment_isOpenEmbedding x d β hβb)))
  have h := hE.isOpen_range.preimage (continuous_subtype_val : Continuous (Subtype.val : ClosedBall4 → E4))
  convert h using 1
  ext z
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨p,rfl⟩
  · rintro ⟨p,hp⟩
    exact ⟨p,Subtype.ext hp⟩

/-- The full native accepted collar is EXACTLY the entire preimage of the
physical raw-time collar under the original branched cap projection. -/
theorem outgoingAcceptedCollar_full_preimage :
    (capBranchedProjection x d n) ⁻¹' outgoingAcceptedPhysicalCollarSet x d β hβb =
      range (outgoingAcceptedProductCap x d n β hβb) := by
  ext a
  constructor
  · rintro ⟨⟨q,s⟩,hqs⟩
    let z : ActualOutgoingFilledSeam x d n :=
      ⟨((q,outgoingSmallTimeToAttachment x d β hβb s),a),
        congrArg Subtype.val hqs.symm⟩
    let w := (outgoingFullProductEquiv x d n).symm z
    have ht : w.2=outgoingSmallTimeToAttachment x d β hβb s :=
      congrArg Prod.snd (outgoingFullProductEquiv_inverse_parameter x d n z)
    have hw : outgoingFullProductMap x d n (w.1,outgoingSmallTimeToAttachment x d β hβb s)=z := by
      rw [← ht]
      exact (outgoingFullProductEquiv x d n).apply_symm_apply z
    exact ⟨(w.1,s),congrArg (fun p : ActualOutgoingFilledSeam x d n => p.val.2) hw⟩
  · rintro ⟨z,rfl⟩
    exact ⟨(outgoingBoundaryPhysicalProjection x d n z.1,z.2),
      (outgoingAcceptedProductCap_projection x d n β hβb z).symm⟩

#print axioms outgoingAcceptedCollar_full_preimage

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41OutgoingPhysicalMeasure
