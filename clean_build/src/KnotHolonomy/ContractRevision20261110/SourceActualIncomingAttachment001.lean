import KnotHolonomy.ContractRevision20261110.SourceActualIncomingUnknotCollar001
import KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment

/-! Attach the actual fixed incoming unknot four-ball to the same original
completion at the same finite cut as the actual outgoing SOURCE cap.  The
cross graph is closed using the genuine closed collar, with both excluded
endpoints checked.  The two end images are disjoint in the original
quotient, as witnessed by its already constructed end profile. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxRecDepth 4096
open Set Function Manifold Topology Metric
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261110.SourceActualIncomingAttachment001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualCollarIdentification SourceOpenCollarGluing
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

def incomingAttachmentCapPoint (p : UnitS3 × capAttachmentTimeOpen x d) : incomingCapBall :=
  incomingCapPoint (capAttachmentWidth x d) (capAttachmentWidth_pos x d) p

theorem incomingAttachmentCapPoint_isOpenEmbedding :
    IsOpenEmbedding (incomingAttachmentCapPoint x d) :=
  incomingCapPoint_isOpenEmbedding (capAttachmentWidth x d) (capAttachmentWidth_pos x d)

def incomingAttachmentOriginalPoint (p : UnitS3 × capAttachmentTimeOpen x d) :
    capAttachmentOriginalPiece x d G :=
  ⟨(actualEndDiffeomorph G false (p.1,capAttachmentShift x d p.2)).val,by
    change actualAttachedTime d.disk
      (ASDGeometry.openEndMap (d := d.disk) false (p.1,capAttachmentShift x d p.2))
        < (1+capAttachmentWidth x d)+1
    rw [actualAttachedTime_openEnd_all]
    have h := p.2.property.2
    change 2+p.2.val < (1+capAttachmentWidth x d)+1
    linarith⟩

theorem incomingAttachmentOriginalPoint_isOpenEmbedding :
    IsOpenEmbedding (incomingAttachmentOriginalPoint x d G) := by
  apply IsOpenEmbedding.of_comp (incomingAttachmentOriginalPoint x d G)
    (capAttachmentOriginalPiece x d G).isOpen.isOpenEmbedding_subtypeVal
  exact (actualOpenEnd_isOpenEmbedding G false).comp
    (IsOpenEmbedding.id.prodMap (capAttachmentShift_isOpenEmbedding x d))

def actualIncomingOverlap :
    OpenPartialHomeomorph incomingCapBall (capAttachmentOriginalPiece x d G) := by
  letI : Nonempty (UnitS3 × capAttachmentTimeOpen x d) := ⟨capAttachmentAnchor x d⟩
  exact ((incomingAttachmentCapPoint_isOpenEmbedding x d).toOpenPartialHomeomorph
    (incomingAttachmentCapPoint x d)).symm.trans
      ((incomingAttachmentOriginalPoint_isOpenEmbedding x d G).toOpenPartialHomeomorph
        (incomingAttachmentOriginalPoint x d G))

theorem actualIncomingOverlap_source :
    (actualIncomingOverlap x d G).source = range (incomingAttachmentCapPoint x d) := by
  simp only [actualIncomingOverlap,OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.symm_source,IsOpenEmbedding.toOpenPartialHomeomorph_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_target,preimage_univ,inter_univ]

theorem actualIncomingOverlap_on (p : UnitS3 × capAttachmentTimeOpen x d) :
    actualIncomingOverlap x d G (incomingAttachmentCapPoint x d p) =
      incomingAttachmentOriginalPoint x d G p := by
  letI : Nonempty (UnitS3 × capAttachmentTimeOpen x d) := ⟨capAttachmentAnchor x d⟩
  change incomingAttachmentOriginalPoint x d G
    (((incomingAttachmentCapPoint_isOpenEmbedding x d).toOpenPartialHomeomorph
      (incomingAttachmentCapPoint x d)).symm (incomingAttachmentCapPoint x d p)) = _
  rw [(incomingAttachmentCapPoint_isOpenEmbedding x d).toOpenPartialHomeomorph_left_inv]

def actualIncomingClosedPair (p : UnitS3 × Icc (0 : ℝ) (capAttachmentWidth x d)) :
    E4 × Completion.Ambient d.disk :=
  ((1-p.2.val/(2*capAttachmentWidth x d)) • p.1.val,
    (actualEndDiffeomorph G false (p.1,capAttachmentClosedShift x d p.2)).val)

theorem actualIncomingClosedPair_continuous : Continuous (actualIncomingClosedPair x d G) := by
  have ht : Continuous (capAttachmentClosedShift x d) :=
    (continuous_const.add continuous_subtype_val).subtype_mk _
  exact ((continuous_const.sub
      ((continuous_subtype_val.comp continuous_snd).div_const _)).smul
        (continuous_subtype_val.comp continuous_fst)).prodMk
    ((actualOpenEnd_isOpenEmbedding G false).continuous.comp
      (continuous_fst.prodMk (ht.comp continuous_snd)))

theorem actualIncomingClosedPair_isCompact_range :
    IsCompact (range (actualIncomingClosedPair x d G)) :=
  isCompact_range (actualIncomingClosedPair_continuous x d G)

theorem actualIncomingOverlap_crossGraph :
    crossGraph (actualIncomingOverlap x d G) =
      (Prod.map (Subtype.val : incomingCapBall → E4)
        (Subtype.val : capAttachmentOriginalPiece x d G → Completion.Ambient d.disk)) ⁻¹'
        range (actualIncomingClosedPair x d G) := by
  ext z
  constructor
  · rintro ⟨hx,hxy⟩
    rw [actualIncomingOverlap_source] at hx
    obtain ⟨p,hp⟩ := hx
    have hy : incomingAttachmentOriginalPoint x d G p = z.2 := by
      rw [← actualIncomingOverlap_on x d G p,hp]
      exact hxy
    refine ⟨(p.1,⟨p.2.val,p.2.property.1.le,p.2.property.2.le⟩),?_⟩
    apply Prod.ext
    · exact (incomingCapPoint_value _ _ p).symm.trans (congrArg Subtype.val hp)
    · exact congrArg Subtype.val hy
  · rintro ⟨p,hp⟩
    have hx : (actualIncomingClosedPair x d G p).1 = z.1.val := congrArg Prod.fst hp
    have hy : (actualIncomingClosedPair x d G p).2 = z.2.val := congrArg Prod.snd hp
    have hb := capAttachmentWidth_pos x d
    have hlower : 0 < p.2.val := by
      have hz := z.1.property
      change z.1.val ∈ ball (0 : E4) 1 at hz
      rw [mem_ball_zero_iff] at hz
      have h2 : 0 < 2*capAttachmentWidth x d := by linarith
      have hdiv : p.2.val/(2*capAttachmentWidth x d) ≤ (1/2 : ℝ) :=
        (div_le_iff₀ h2).mpr (by have h := p.2.property.2; nlinarith)
      have hr : 0 ≤ 1-p.2.val/(2*capAttachmentWidth x d) := by linarith
      have hn := congrArg norm hx
      change ‖(1-p.2.val/(2*capAttachmentWidth x d)) • p.1.val‖=‖z.1.val‖ at hn
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,
        mem_sphere_zero_iff_norm.mp p.1.property,mul_one] at hn
      have hpdiv : 0 < p.2.val/(2*capAttachmentWidth x d) := by linarith
      exact (div_pos_iff.mp hpdiv).resolve_right (by intro h; linarith [h.2]) |>.1
    have hupper : p.2.val < capAttachmentWidth x d := by
      have h := z.2.property
      change actualAttachedTime d.disk z.2.val < (1+capAttachmentWidth x d)+1 at h
      rw [← hy] at h
      change actualAttachedTime d.disk
        (actualEndDiffeomorph G false (p.1,capAttachmentClosedShift x d p.2)).val
        < (1+capAttachmentWidth x d)+1 at h
      rw [actualEndDiffeomorph_apply_val,actualAttachedTime_openEnd_all] at h
      change 2+p.2.val < (1+capAttachmentWidth x d)+1 at h
      linarith
    let q : UnitS3 × capAttachmentTimeOpen x d := (p.1,⟨p.2.val,hlower,hupper⟩)
    have hq : incomingAttachmentCapPoint x d q = z.1 := by
      apply Subtype.ext
      exact (incomingCapPoint_value _ _ q).trans hx
    have hr : incomingAttachmentOriginalPoint x d G q = z.2 := Subtype.ext hy
    refine ⟨?_,?_⟩
    · rw [actualIncomingOverlap_source]
      exact ⟨q,hq⟩
    · rw [← hq,actualIncomingOverlap_on]
      exact hr

theorem actualIncomingOverlap_crossGraph_isClosed :
    IsClosed (crossGraph (actualIncomingOverlap x d G)) := by
  letI := G.ambientT2
  rw [actualIncomingOverlap_crossGraph]
  exact (actualIncomingClosedPair_isCompact_range x d G).isClosed.preimage
    (continuous_subtype_val.prodMap continuous_subtype_val)

theorem actualIncomingAttachment_divisor_iff (p : UnitS3 × capAttachmentTimeOpen x d) :
    incomingAttachmentCapPoint x d p ∈ incomingCapDivisor ↔
      (incomingAttachmentOriginalPoint x d G p).val ∈ range (Completion.surfaceMap d.disk) :=
  (incomingCapPoint_divisor_iff _ _ p).trans
    (actualEndDiffeomorph_divisor_iff G false (p.1,capAttachmentShift x d p.2)).symm

theorem incomingAttachmentOriginalPoint_ne_outgoing
    (p q : UnitS3 × capAttachmentTimeOpen x d) :
    incomingAttachmentOriginalPoint x d G p ≠ capAttachmentOriginalPoint x d G q := by
  intro h
  have hp : 1 < (capAttachmentShift x d p.2).val := by
    change 1 < 2+p.2.val
    have h := p.2.property.1; linarith
  have hq : 1 < (capAttachmentShift x d q.2).val := by
    change 1 < 2+q.2.val
    have h := q.2.property.1; linarith
  have he := congrArg (actualEndProfile d.disk (fun _ => True)
    (fun side => match side with | false => 0 | true => 1)) (congrArg Subtype.val h)
  change actualEndProfile d.disk _ _
    (ASDGeometry.openEndMap false (p.1,capAttachmentShift x d p.2)) =
      actualEndProfile d.disk _ _
        (ASDGeometry.openEndMap true (q.1,capAttachmentShift x d q.2)) at he
  rw [actualEndProfile_openEnd d.disk _ _ false _ hp,
    actualEndProfile_openEnd d.disk _ _ true _ hq] at he
  simp only [ite_true,zero_mul,one_mul] at he
  change 0 = 2+q.2.val at he
  have h := q.2.property.1
  linarith

#print axioms actualIncomingOverlap_crossGraph_isClosed
#print axioms actualIncomingAttachment_divisor_iff
#print axioms incomingAttachmentOriginalPoint_ne_outgoing
end KnotHolonomy.ContractRevision20261110.SourceActualIncomingAttachment001
