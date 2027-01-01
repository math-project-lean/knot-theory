import P012OutgoingNativeSeamJets

/-!
C0306-039 / GG40 CP001. Physical outgoing auxiliary cap and actual native
overlap readback. The right piece is the genuine unbounded outgoing
boundary product, not the truncated original completion or compact X.
Global metric, native cylinder charts and measures are separate fields.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open Set Function Filter Topology Metric
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary
open Geometry Geometry.GG25Canonical Geometry.GG01 Geometry.GG02 Geometry.GG13 Geometry.GG17
open Geometry.GG25Axis Geometry.GG14 Geometry.GG16 Geometry.GG24Overlap
open Geometry.GG21AdjointConjugation Geometry.GG21PhysicalCoefficient Geometry.GG26CanonicalFibre
open KnotHolonomy.FullContracts20261013 FloerObjects ASDSectors ASDAdjoint ASDGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261020 NativeEndParameterGeometry PositiveWeightSupply
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013.ASDNormalConventions
open P012Original

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def outwardClockDomain : TopologicalSpace.Opens ℝ :=
  ⟨Ioi (-capAttachmentWidth x d),isOpen_Ioi⟩

abbrev OriginalOutgoingCollarParam := UnitS3 × capAttachmentTimeOpen x d

abbrev OriginalOutgoingExtendedProduct := UnitS3 × outwardClockDomain x d

private def reflectReal : ℝ ≃ₜ ℝ where
  toFun := fun t => -t
  invFun := fun t => -t
  left_inv := neg_neg
  right_inv := neg_neg
  continuous_toFun := continuous_neg
  continuous_invFun := continuous_neg

def outgoingProductLeg (p : OriginalOutgoingCollarParam x d) :
    OriginalOutgoingExtendedProduct x d :=
  (p.1,⟨-p.2.val,neg_lt_neg p.2.property.2⟩)

theorem outgoingProductLeg_isOpenEmbedding : IsOpenEmbedding (outgoingProductLeg x d) := by
  apply IsOpenEmbedding.of_comp (outgoingProductLeg x d)
    (IsOpenEmbedding.id.prodMap (outwardClockDomain x d).isOpen.isOpenEmbedding_subtypeVal)
  exact IsOpenEmbedding.id.prodMap
    (reflectReal.isOpenEmbedding.comp
      (capAttachmentTimeOpen x d).isOpen.isOpenEmbedding_subtypeVal)

theorem outgoingProductLeg_range :
    range (outgoingProductLeg x d) =
      {q : OriginalOutgoingExtendedProduct x d | q.2.val < 0} := by
  ext q
  constructor
  · rintro ⟨p,rfl⟩
    change -p.2.val < 0
    exact neg_lt_zero.mpr p.2.property.1
  · intro hq
    change q.2.val < 0 at hq
    have hb : -q.2.val < capAttachmentWidth x d := by
      have h := q.2.property
      change -capAttachmentWidth x d < q.2.val at h
      linarith
    refine ⟨(q.1,⟨-q.2.val,neg_pos.mpr hq,hb⟩),?_⟩
    exact Prod.ext rfl (Subtype.ext (neg_neg q.2.val))

/-- Exact outgoing physical auxiliary overlap: the literal cap chart leg
and the time-reflected leg into the original side's boundary product. -/
def outgoingAuxiliaryOverlap :
    OpenPartialHomeomorph (capAttachmentBall x d) (OriginalOutgoingExtendedProduct x d) := by
  letI : Nonempty (OriginalOutgoingCollarParam x d) := ⟨capAttachmentAnchor x d⟩
  exact ((capAttachmentCapPoint_isOpenEmbedding x d).toOpenPartialHomeomorph
    (capAttachmentCapPoint x d)).symm.trans
      ((outgoingProductLeg_isOpenEmbedding x d).toOpenPartialHomeomorph (outgoingProductLeg x d))

theorem outgoingAuxiliaryOverlap_source :
    (outgoingAuxiliaryOverlap x d).source = range (capAttachmentCapPoint x d) := by
  simp only [outgoingAuxiliaryOverlap,OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.symm_source,IsOpenEmbedding.toOpenPartialHomeomorph_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_target,preimage_univ,inter_univ]

theorem outgoingAuxiliaryOverlap_apply (p : OriginalOutgoingCollarParam x d) :
    outgoingAuxiliaryOverlap x d (capAttachmentCapPoint x d p) = outgoingProductLeg x d p := by
  letI : Nonempty (OriginalOutgoingCollarParam x d) := ⟨capAttachmentAnchor x d⟩
  change outgoingProductLeg x d
    (((capAttachmentCapPoint_isOpenEmbedding x d).toOpenPartialHomeomorph
      (capAttachmentCapPoint x d)).symm (capAttachmentCapPoint x d p)) = _
  rw [(capAttachmentCapPoint_isOpenEmbedding x d).toOpenPartialHomeomorph_left_inv]

abbrev ActualOutgoingAuxiliaryPhysicalCap := GluedCollar (outgoingAuxiliaryOverlap x d)

theorem outgoingAuxiliary_left_right_iff (c : capAttachmentBall x d)
    (t : OriginalOutgoingExtendedProduct x d) :
    leftInclusion (outgoingAuxiliaryOverlap x d) c =
      rightInclusion (outgoingAuxiliaryOverlap x d) t ↔
      ∃ p : OriginalOutgoingCollarParam x d,
        capAttachmentCapPoint x d p = c ∧ outgoingProductLeg x d p = t := by
  rw [left_right_eq_iff, outgoingAuxiliaryOverlap_source]
  constructor
  · rintro ⟨⟨p,rfl⟩,hp⟩
    exact ⟨p,rfl,(outgoingAuxiliaryOverlap_apply x d p).symm.trans hp⟩
  · rintro ⟨p,rfl,rfl⟩
    exact ⟨mem_range_self p,outgoingAuxiliaryOverlap_apply x d p⟩

theorem outgoingAuxiliary_true_outward_not_cap (c : capAttachmentBall x d)
    (t : OriginalOutgoingExtendedProduct x d) (ht : 0 ≤ t.2.val) :
    leftInclusion (outgoingAuxiliaryOverlap x d) c ≠
      rightInclusion (outgoingAuxiliaryOverlap x d) t := by
  intro e
  obtain ⟨p,_,h⟩ := (outgoingAuxiliary_left_right_iff x d c t).mp e
  have hmem : t ∈ range (outgoingProductLeg x d) := ⟨p,h⟩
  rw [outgoingProductLeg_range] at hmem
  exact (not_lt_of_ge ht) hmem

theorem outgoing_overlap_raw_clock (G : Completion.Geometry d.disk)
    (p : OriginalOutgoingCollarParam x d) :
    actualAttachedTime d.disk (originalCollarAmbient x d G true p) =
      2 - (outgoingProductLeg x d p).2.val := by
  change actualAttachedTime d.disk
    (openEndMap (d := d.disk) true (p.1,capAttachmentShift x d p.2)) = 2 - (-p.2.val)
  rw [actualAttachedTime_openEnd_all]
  change 2 + p.2.val = 2 - (-p.2.val)
  ring

def nativeCapProjection {n : ℕ} (z : ActualOutgoingFilledSeam x d n) :
    capAttachmentBall x d :=
  ⟨(capBranchedProjection x d n z.val.2).val, by
    rw [z.property]
    exact (capAttachmentCapPoint x d z.val.1).property⟩

theorem nativeCapProjection_eq_ofActualSeam {n : ℕ} (z : ActualOutgoingFilledSeam x d n) :
    nativeCapProjection x d z = capAttachmentCapPoint x d z.val.1 :=
  Subtype.ext z.property

theorem actual_native_overlap_glues {n : ℕ} (z : ActualOutgoingFilledSeam x d n) :
    leftInclusion (outgoingAuxiliaryOverlap x d) (nativeCapProjection x d z) =
      rightInclusion (outgoingAuxiliaryOverlap x d) (outgoingProductLeg x d z.val.1) := by
  apply (outgoingAuxiliary_left_right_iff x d _ _).mpr
  exact ⟨z.val.1,(nativeCapProjection_eq_ofActualSeam x d z).symm,rfl⟩

section P012ActualCall
universe u
variable {x d} {n : ℕ}
  {S : ASDSetup.Raw.{u} d.disk n x.omega} [NeZero n]
  {hS : S.GeometryConditions} {hAb : AbelianBoundary S}
  {hPositive : PositiveNormalConvention S} {anchor : Circle}
  {D20 : GG20Data x d S anchor}
  {T : TruePhysicalFrameChart x d S hS hAb anchor}
  {g : ∀ _z : CapFilledCarrier x d n,E4 →L[ℝ] E4 →L[ℝ] ℝ} {β : ℝ}
  (Q : SelectedOutgoingGG25Match x d n S hS hAb hPositive anchor D20 T g β)
  (q₀ : axisBox T.a Q.radius)

/-- Use P012's already selected SAME full L and native inverse, including
the branch axis. This is an actual caller, not an existence assumption. -/
theorem actualP012_outgoing_auxiliary_overlap (w : GC03.Coord 4)
    (hw : w ∈ Q.nativeSeamTarget q₀) :
    let z := Q.window.L (boxIncl Q.leWindow (Q.nativeSeamCapCoordinate q₀ w))
    (Q.nativeSeamChart q₀ w = z.val.2) ∧
    (leftInclusion (outgoingAuxiliaryOverlap x d) (nativeCapProjection x d z) =
      rightInclusion (outgoingAuxiliaryOverlap x d) (outgoingProductLeg x d z.val.1)) ∧
    actualAttachedTime d.disk (originalCollarAmbient x d S.completion true z.val.1) =
      2 - (outgoingProductLeg x d z.val.1).2.val := by
  dsimp only
  exact ⟨Q.native_seam_cap_coordinate_actual q₀ w hw,
    actual_native_overlap_glues x d _,
    outgoing_overlap_raw_clock x d S.completion _⟩

end P012ActualCall
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary

set_option pp.universes true
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outwardClockDomain
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingProductLeg
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingProductLeg_isOpenEmbedding
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingProductLeg_range
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingAuxiliaryOverlap
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingAuxiliaryOverlap_source
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingAuxiliaryOverlap_apply
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.ActualOutgoingAuxiliaryPhysicalCap
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingAuxiliary_left_right_iff
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoingAuxiliary_true_outward_not_cap
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.outgoing_overlap_raw_clock
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.nativeCapProjection
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.nativeCapProjection_eq_ofActualSeam
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.actual_native_overlap_glues
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary.actualP012_outgoing_auxiliary_overlap
