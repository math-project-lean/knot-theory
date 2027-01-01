import P015OutgoingOriginalEndMetric

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option linter.style.haveILetI false
open Set Function Filter
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41OutgoingRegularMetric
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Family.KnotComplement
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment
open KnotHolonomy.ContractRevision20261029.ActualNegativeCollarDerivative
open GG41Original GP01

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (β : ℝ)
  (hβb : β ≤ capAttachmentWidth x d)

/-- Inclusion of the same raw time into the original attachment interval has
derivative exactly one, with no change of scale. -/
theorem outgoingSmallTimeToAttachment_mfderiv (s : outgoingSmallTime β) :
    mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (outgoingSmallTimeToAttachment x d β hβb) s =
      ContinuousLinearMap.id ℝ ℝ := by
  have h := mfderiv_comp s
    (((contMDiff_subtype_val (I:=𝓘(ℝ,ℝ)) (n:=∞) (U:=capAttachmentTimeOpen x d)) _).mdifferentiableAt (by simp))
    (((outgoingSmallTimeToAttachment_smooth x d β hβb) s).mdifferentiableAt (by simp))
  rw [GC01.openSubtype_mfderiv_identity] at h
  change mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (Subtype.val : outgoingSmallTime β → ℝ) s =
    mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (outgoingSmallTimeToAttachment x d β hβb) s at h
  rw [GC01.openSubtype_mfderiv_identity] at h
  exact h.symm

theorem outgoingSmallTimeAttachmentShift_smooth :
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞
      (fun s : outgoingSmallTime β => capAttachmentShift x d (outgoingSmallTimeToAttachment x d β hβb s)) :=
  (originalAttachmentShift_smooth x d).comp (outgoingSmallTimeToAttachment_smooth x d β hβb)

/-- The literal original retained clock is 2+s, and its tangent is ds. -/
theorem outgoingSmallTimeAttachmentShift_mfderiv (s : outgoingSmallTime β) (v : ℝ) :
    mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ)
      (fun t : outgoingSmallTime β => capAttachmentShift x d (outgoingSmallTimeToAttachment x d β hβb t)) s v = v := by
  change mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ)
    (capAttachmentShift x d ∘ outgoingSmallTimeToAttachment x d β hβb) s v = v
  rw [mfderiv_comp s
    (((originalAttachmentShift_smooth x d) _).mdifferentiableAt (by simp))
    (((outgoingSmallTimeToAttachment_smooth x d β hβb) s).mdifferentiableAt (by simp))]
  change mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (capAttachmentShift x d)
    (outgoingSmallTimeToAttachment x d β hβb s)
    (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (outgoingSmallTimeToAttachment x d β hβb) s v) = v
  rw [outgoingSmallTimeToAttachment_mfderiv]
  exact actualAttachmentShift_mfderiv x d _ v

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  (I : ModelWithCorners ℝ E H) (b : M → Complement d.representative)
  (hb : ContMDiff I (𝓡 3) ∞ b)

include hb in
/-- The original constant boundary slice has exactly zero raw-time derivative. -/
theorem outgoingBoundaryEnd_raw_mfderiv (y : M) (u : TangentSpace I y) :
    mfderiv I Completion.ambientEndModel
      (fun y : M => (b y,(⟨2,by change (0:ℝ)<2; norm_num⟩ : Completion.PositiveTime))) y u =
      (mfderiv I (𝓡 3) b y u,0) := by
  rw [mfderiv_prodMk ((hb y).mdifferentiableAt (by simp)) mdifferentiableAt_const,mfderiv_const]
  rfl

include hb in
/-- The original product-end parameter preserves the actual boundary derivative
and the unchanged raw attachment-time derivative, on the whole regular domain. -/
theorem outgoingOriginalEndParameter_raw_product_mfderiv
    (z : M × outgoingSmallTime β) (u : TangentSpace (I.prod 𝓘(ℝ,ℝ)) z) :
    mfderiv (I.prod 𝓘(ℝ,ℝ)) Completion.ambientEndModel
      (outgoingOriginalEndParameter x d
        (fun w : M × outgoingSmallTime β =>
          ((b w.1).val,outgoingSmallTimeToAttachment x d β hβb w.2))
        (fun w => (b w.1).property)) z u =
      (mfderiv I (𝓡 3) b z.1 u.1,u.2) := by
  change mfderiv (I.prod 𝓘(ℝ,ℝ)) Completion.ambientEndModel
    (Prod.map b (fun s : outgoingSmallTime β =>
      capAttachmentShift x d (outgoingSmallTimeToAttachment x d β hβb s))) z u = _
  rw [mfderiv_prodMap ((hb z.1).mdifferentiableAt (by simp))
    (((outgoingSmallTimeAttachmentShift_smooth x d β hβb) z.2).mdifferentiableAt (by simp))]
  change (mfderiv I (𝓡 3) b z.1 u.1,
    mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ)
      (fun s : outgoingSmallTime β => capAttachmentShift x d (outgoingSmallTimeToAttachment x d β hβb s))
      z.2 u.2) = _
  rw [outgoingSmallTimeAttachmentShift_mfderiv]

include hb in
theorem outgoingOriginalEndParameter_raw_product_both_slots
    (z : M × outgoingSmallTime β) (u v : TangentSpace (I.prod 𝓘(ℝ,ℝ)) z) :
    let F := outgoingOriginalEndParameter x d
      (fun w : M × outgoingSmallTime β =>
        ((b w.1).val,outgoingSmallTimeToAttachment x d β hβb w.2))
      (fun w => (b w.1).property)
    mfderiv (I.prod 𝓘(ℝ,ℝ)) Completion.ambientEndModel F z u =
      (mfderiv I (𝓡 3) b z.1 u.1,u.2) ∧
    mfderiv (I.prod 𝓘(ℝ,ℝ)) Completion.ambientEndModel F z v =
      (mfderiv I (𝓡 3) b z.1 v.1,v.2) :=
  ⟨outgoingOriginalEndParameter_raw_product_mfderiv x d β hβb I b hb z u,
    outgoingOriginalEndParameter_raw_product_mfderiv x d β hβb I b hb z v⟩

#print axioms outgoingBoundaryEnd_raw_mfderiv
#print axioms outgoingOriginalEndParameter_raw_product_both_slots

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG41OutgoingRegularMetric
