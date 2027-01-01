import P015OutgoingFixedParameter
import P015OutgoingBoundaryProductDensity

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function MeasureTheory
open scoped ContDiff Topology Manifold ENNReal

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41OutgoingPhysicalMeasure
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment
open KnotHolonomy.Dots.SharedGeometry
open GG41Original GG41Product GG41ProductMeasure

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0<n)
  (β : ℝ) (hβ : 0<β) (hβb : β ≤ capAttachmentWidth x d)
  (i : OutgoingChartIndex x d n hn)

theorem outgoingFixedCapParameter_at_product
    (q : BoundaryCoord) (hq : q∈(outgoingFixedBoundaryChart x d n hn i).target)
    (s : outgoingSmallTime β) :
    outgoingFixedCapParameter x d n hn β hβ hβb i (originalProductCoordinates.symm (q,s.val)) =
      outgoingAcceptedProductCap x d n β hβb ((outgoingFixedBoundaryChart x d n hn i).symm q,s) := by
  let w : outgoingFixedParameterSource x d n hn β i :=
    ⟨originalProductCoordinates.symm (q,s.val),by
      change originalProductCoordinates.symm (q,s.val)∈
        (outgoingFixedParameterSource x d n hn β i : Set E4)
      rw [outgoingFixedParameterSource_eq]
      change (originalProductCoordinates (originalProductCoordinates.symm (q,s.val))).1∈_ ∧
        (originalProductCoordinates (originalProductCoordinates.symm (q,s.val))).2∈_
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact ⟨hq,s.property⟩⟩
  have hp : outgoingFixedParameterProduct x d n hn β i w =
      ((outgoingFixedBoundaryChart x d n hn i).symm q,s) := by
    apply Prod.ext
    · change (outgoingFixedBoundaryChart x d n hn i).symm
        (originalProductCoordinates (originalProductCoordinates.symm (q,s.val))).1 = _
      rw [ContinuousLinearEquiv.apply_symm_apply]
    · apply Subtype.ext
      exact congrArg Prod.snd (originalProductCoordinates.apply_symm_apply (q,s.val))
  exact (outgoingFixedCapParameter_apply x d n hn β hβ hβb i w).trans
    (congrArg (outgoingAcceptedProductCap x d n β hβb) hp)

theorem outgoingFixedCapParameter_image_product
    (U : Set BoundaryCoord) (A : Set (outgoingSmallTime β))
    (hUt : U ⊆ (outgoingFixedBoundaryChart x d n hn i).target) :
    outgoingFixedCapParameter x d n hn β hβ hβb i ''
        (originalProductCoordinates.symm '' (U ×ˢ (Subtype.val '' A))) =
      outgoingAcceptedProductCap x d n β hβb ''
        (((outgoingFixedBoundaryChart x d n hn i).symm '' U) ×ˢ A) := by
  ext z
  constructor
  · rintro ⟨w,⟨⟨q,s⟩,⟨hq,hs⟩,rfl⟩,rfl⟩
    rcases hs with ⟨t,ht,rfl⟩
    exact ⟨((outgoingFixedBoundaryChart x d n hn i).symm q,t),⟨⟨q,hq,rfl⟩,ht⟩,
      (outgoingFixedCapParameter_at_product x d n hn β hβ hβb i q (hUt hq) t).symm⟩
  · rintro ⟨⟨y,t⟩,⟨⟨q,hq,rfl⟩,ht⟩,rfl⟩
    exact ⟨originalProductCoordinates.symm (q,t.val),⟨(q,t.val),⟨hq,⟨t,ht,rfl⟩⟩,rfl⟩,
      outgoingFixedCapParameter_at_product x d n hn β hβ hβb i q (hUt hq) t⟩

theorem outgoingFixedCapParameter_product_subset_source
    (U : Set BoundaryCoord) (A : Set (outgoingSmallTime β))
    (hUt : U ⊆ (outgoingFixedBoundaryChart x d n hn i).target) :
    originalProductCoordinates.symm '' (U ×ˢ (Subtype.val '' A)) ⊆
      (outgoingFixedCapParameter x d n hn β hβ hβb i).source := by
  rw [outgoingFixedCapParameter_source,outgoingFixedParameterSource_eq]
  rintro _ ⟨⟨q,s⟩,⟨hq,hs⟩,rfl⟩
  rcases hs with ⟨t,ht,rfl⟩
  change (originalProductCoordinates (originalProductCoordinates.symm (q,t.val))).1∈_ ∧
    (originalProductCoordinates (originalProductCoordinates.symm (q,t.val))).2∈_
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact ⟨hUt hq,t.property⟩

#print axioms outgoingFixedCapParameter_image_product

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41OutgoingPhysicalMeasure
