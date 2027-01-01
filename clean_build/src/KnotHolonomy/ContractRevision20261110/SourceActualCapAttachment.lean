import KnotHolonomy.ContractRevision20261109.SourceActualCapOriginalCollar
import KnotHolonomy.ContractRevision20261109.SourceTruncatedCollarGluing

/-!
The literal SOURCE cap is attached to the same original completion.
The cap piece is the open unit ball, the original piece is cut at time
2 + b, and the common parameter is 0 < s < b, where b is half of the
internally supplied actual cap flow width.  The original time is 2+s.

Both excluded endpoints are checked: s=0 lies outside the open cap,
and s=b lies outside the truncated original piece.  Thus the cross
graph is closed, by the compact CLOSED parameter interval, and the
actual quotient is Hausdorff.  The actual divisor is also preserved.
The incoming end is still open.  No closed-heat, bundle, metric,
orientation, operator or index conclusion is asserted in this file.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxRecDepth 4096
open Set Function Manifold Filter Topology Metric
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.Geometry
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceActualSeifertCap
open SourceActualCapSphereCoordinates SourceActualCapSphereRegularity
open SourceActualCapInteriorCollar SourceActualCapOriginalCollar
open SourceActualCollarIdentification SourceTruncatedCollarGluing SourceOpenCollarGluing
open SeifertRadialPushIn (ballDefiner)

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capAttachmentWidth : ℝ := capFlowWidth x d / 2

theorem capAttachmentWidth_pos : 0 < capAttachmentWidth x d :=
  div_pos (actualCapSphereFlowData x d).width_pos (by norm_num)

theorem capAttachmentWidth_lt : capAttachmentWidth x d < capFlowWidth x d := by
  have h := (actualCapSphereFlowData x d).width_pos
  unfold capAttachmentWidth
  linarith

def capAttachmentTimeOpen : TopologicalSpace.Opens ℝ :=
  ⟨Ioo (0 : ℝ) (capAttachmentWidth x d), isOpen_Ioo⟩

def capAttachmentBall (_x : TargetSpectralPoint) (_d : SourceWorkingDisk _x) :
    TopologicalSpace.Opens E4 :=
  ⟨ball (0 : E4) 1, isOpen_ball⟩

def capAttachmentParameter (p : UnitS3 × capAttachmentTimeOpen x d) :
    capInteriorParameterOpen x d :=
  ⟨(p.1,p.2.val),p.2.property.1,p.2.property.2.trans (capAttachmentWidth_lt x d)⟩

theorem capAttachmentParameter_isOpenEmbedding :
    IsOpenEmbedding (capAttachmentParameter x d) := by
  apply IsOpenEmbedding.of_comp (capAttachmentParameter x d)
    (capInteriorParameterOpen x d).isOpen.isOpenEmbedding_subtypeVal
  exact IsOpenEmbedding.id.prodMap
    (capAttachmentTimeOpen x d).isOpen.isOpenEmbedding_subtypeVal

def capAttachmentCapPoint (p : UnitS3 × capAttachmentTimeOpen x d) :
    capAttachmentBall x d :=
  ⟨(capInteriorCollarDiffeomorph x d (capAttachmentParameter x d p)).val,
    capInteriorCollar_inside_ball x d
      (capInteriorCollarDiffeomorph x d (capAttachmentParameter x d p))⟩

theorem capAttachmentCapPoint_isOpenEmbedding :
    IsOpenEmbedding (capAttachmentCapPoint x d) := by
  apply IsOpenEmbedding.of_comp (capAttachmentCapPoint x d)
    (capAttachmentBall x d).isOpen.isOpenEmbedding_subtypeVal
  exact (capInteriorCollarOpen x d).isOpen.isOpenEmbedding_subtypeVal.comp
    ((capInteriorCollarDiffeomorph x d).toHomeomorph.isOpenEmbedding.comp
      (capAttachmentParameter_isOpenEmbedding x d))

def capAttachmentShift (t : capAttachmentTimeOpen x d) : Completion.PositiveTime :=
  ⟨2+t.val,by have h := t.property.1; change 0<2+t.val; linarith⟩

theorem capAttachmentShift_isOpenEmbedding :
    IsOpenEmbedding (capAttachmentShift x d) := by
  apply IsOpenEmbedding.of_comp (capAttachmentShift x d)
    Completion.positiveTimeOpen.isOpen.isOpenEmbedding_subtypeVal
  exact (Homeomorph.addLeft (2 : ℝ)).isOpenEmbedding.comp
    (capAttachmentTimeOpen x d).isOpen.isOpenEmbedding_subtypeVal

variable (G : Completion.Geometry d.disk)

abbrev capAttachmentOriginalPiece := cutOpen G (1+capAttachmentWidth x d)

def capAttachmentOriginalPoint (p : UnitS3 × capAttachmentTimeOpen x d) :
    capAttachmentOriginalPiece x d G :=
  ⟨(actualEndDiffeomorph G true (p.1,capAttachmentShift x d p.2)).val,by
    change actualAttachedTime d.disk
      (ASDGeometry.openEndMap (d := d.disk) true (p.1,capAttachmentShift x d p.2))
        < (1+capAttachmentWidth x d)+1
    rw [actualAttachedTime_openEnd_all]
    have h := p.2.property.2
    change 2+p.2.val < (1+capAttachmentWidth x d)+1
    linarith⟩

theorem capAttachmentOriginalPoint_isOpenEmbedding :
    IsOpenEmbedding (capAttachmentOriginalPoint x d G) := by
  apply IsOpenEmbedding.of_comp (capAttachmentOriginalPoint x d G)
    (capAttachmentOriginalPiece x d G).isOpen.isOpenEmbedding_subtypeVal
  exact (actualOpenEnd_isOpenEmbedding G true).comp
    (IsOpenEmbedding.id.prodMap (capAttachmentShift_isOpenEmbedding x d))

def capAttachmentAnchor : UnitS3 × capAttachmentTimeOpen x d :=
  ((KnotHolonomy.Family.KnotComplement.chosenPoint d.representative).val,
    ⟨capAttachmentWidth x d / 2,by
      have h := capAttachmentWidth_pos x d
      change 0<capAttachmentWidth x d/2 ∧ capAttachmentWidth x d/2<capAttachmentWidth x d
      constructor <;> linarith⟩)

def actualCapOverlap :
    OpenPartialHomeomorph (capAttachmentBall x d) (capAttachmentOriginalPiece x d G) := by
  letI : Nonempty (UnitS3 × capAttachmentTimeOpen x d) := ⟨capAttachmentAnchor x d⟩
  exact ((capAttachmentCapPoint_isOpenEmbedding x d).toOpenPartialHomeomorph
    (capAttachmentCapPoint x d)).symm.trans
      ((capAttachmentOriginalPoint_isOpenEmbedding x d G).toOpenPartialHomeomorph
        (capAttachmentOriginalPoint x d G))

theorem actualCapOverlap_source :
    (actualCapOverlap x d G).source = range (capAttachmentCapPoint x d) := by
  simp only [actualCapOverlap,OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.symm_source,IsOpenEmbedding.toOpenPartialHomeomorph_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_target,preimage_univ,inter_univ]

theorem actualCapOverlap_on (p : UnitS3 × capAttachmentTimeOpen x d) :
    actualCapOverlap x d G (capAttachmentCapPoint x d p) =
      capAttachmentOriginalPoint x d G p := by
  letI : Nonempty (UnitS3 × capAttachmentTimeOpen x d) := ⟨capAttachmentAnchor x d⟩
  change capAttachmentOriginalPoint x d G
    (((capAttachmentCapPoint_isOpenEmbedding x d).toOpenPartialHomeomorph
      (capAttachmentCapPoint x d)).symm (capAttachmentCapPoint x d p)) = _
  rw [(capAttachmentCapPoint_isOpenEmbedding x d).toOpenPartialHomeomorph_left_inv]

def capAttachmentClosedShift (t : Icc (0 : ℝ) (capAttachmentWidth x d)) :
    Completion.PositiveTime :=
  ⟨2+t.val,by have h := t.property.1; change 0<2+t.val; linarith⟩

def actualCapClosedPair (p : UnitS3 × Icc (0 : ℝ) (capAttachmentWidth x d)) :
    E4 × Completion.Ambient d.disk :=
  (capSphereTimeMap x d (p.1,p.2.val),
    (actualEndDiffeomorph G true (p.1,capAttachmentClosedShift x d p.2)).val)

theorem actualCapClosedPair_continuous : Continuous (actualCapClosedPair x d G) := by
  have ht : Continuous (capAttachmentClosedShift x d) :=
    (continuous_const.add continuous_subtype_val).subtype_mk _
  exact ((capSphereTimeMap_contMDiff x d).continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).prodMk
    ((actualOpenEnd_isOpenEmbedding G true).continuous.comp
      (continuous_fst.prodMk (ht.comp continuous_snd)))

theorem actualCapClosedPair_isCompact_range :
    IsCompact (range (actualCapClosedPair x d G)) :=
  isCompact_range (actualCapClosedPair_continuous x d G)

theorem actualCapOverlap_crossGraph :
    crossGraph (actualCapOverlap x d G) =
      (Prod.map (Subtype.val : capAttachmentBall x d → E4)
        (Subtype.val : capAttachmentOriginalPiece x d G → Completion.Ambient d.disk)) ⁻¹'
        range (actualCapClosedPair x d G) := by
  ext z
  constructor
  · rintro ⟨hx,hxy⟩
    rw [actualCapOverlap_source] at hx
    obtain ⟨p,hp⟩ := hx
    have hy : capAttachmentOriginalPoint x d G p = z.2 := by
      rw [← actualCapOverlap_on x d G p,hp]
      exact hxy
    refine ⟨(p.1,⟨p.2.val,p.2.property.1.le,p.2.property.2.le⟩),?_⟩
    exact Prod.ext (congrArg Subtype.val hp) (congrArg Subtype.val hy)
  · rintro ⟨p,hp⟩
    have hx : (actualCapClosedPair x d G p).1 = z.1.val := congrArg Prod.fst hp
    have hy : (actualCapClosedPair x d G p).2 = z.2.val := congrArg Prod.snd hp
    have hfull : (p.1,p.2.val) ∈ capSphereTimeDomain x d := by
      have hpos := (actualCapSphereFlowData x d).width_pos
      exact ⟨by have h := p.2.property.1; change -capFlowWidth x d < p.2.val; linarith,
        p.2.property.2.trans_lt (capAttachmentWidth_lt x d)⟩
    have ht := capSphereTimeMap_time x d (p.1,p.2.val) hfull
    have hlower : 0 < p.2.val := by
      have hz := z.1.property
      change z.1.val ∈ ball (0 : E4) 1 at hz
      rw [mem_ball_zero_iff] at hz
      change capSphereTimeMap x d (p.1,p.2.val)=z.1.val at hx
      rw [hx,ballDefiner,real_inner_self_eq_norm_sq] at ht
      have hn := norm_nonneg z.1.val
      nlinarith
    have hupper : p.2.val < capAttachmentWidth x d := by
      have h := z.2.property
      change actualAttachedTime d.disk z.2.val < (1+capAttachmentWidth x d)+1 at h
      rw [← hy] at h
      change actualAttachedTime d.disk
        (actualEndDiffeomorph G true (p.1,capAttachmentClosedShift x d p.2)).val
        < (1+capAttachmentWidth x d)+1 at h
      rw [actualEndDiffeomorph_apply_val,actualAttachedTime_openEnd_all] at h
      change 2+p.2.val < (1+capAttachmentWidth x d)+1 at h
      linarith
    let q : UnitS3 × capAttachmentTimeOpen x d := (p.1,⟨p.2.val,hlower,hupper⟩)
    have hq : capAttachmentCapPoint x d q = z.1 := Subtype.ext hx
    have hr : capAttachmentOriginalPoint x d G q = z.2 := Subtype.ext hy
    refine ⟨?_,?_⟩
    · rw [actualCapOverlap_source]
      exact ⟨q,hq⟩
    · rw [← hq,actualCapOverlap_on]
      exact hr

theorem actualCapOverlap_crossGraph_isClosed :
    IsClosed (crossGraph (actualCapOverlap x d G)) := by
  letI := G.ambientT2
  rw [actualCapOverlap_crossGraph]
  exact (actualCapClosedPair_isCompact_range x d G).isClosed.preimage
    (continuous_subtype_val.prodMap continuous_subtype_val)

theorem actualCapAttachment_t2Space : T2Space (GluedCollar (actualCapOverlap x d G)) := by
  letI := G.ambientT2
  exact gluedCollar_t2Space_of_closedCrossGraph _
    (actualCapOverlap_crossGraph_isClosed x d G)

theorem actualCapAttachment_divisor_iff (p : UnitS3 × capAttachmentTimeOpen x d) :
    (capAttachmentCapPoint x d p).val ∈ sourceCapDivisor x d ↔
      (capAttachmentOriginalPoint x d G p).val ∈ range (Completion.surfaceMap d.disk) :=
  (capInteriorCollar_divisor_iff x d (capAttachmentParameter x d p)).trans
    (actualEndDiffeomorph_divisor_iff G true (p.1,capAttachmentShift x d p.2)).symm

#print axioms actualCapOverlap_crossGraph
#print axioms actualCapAttachment_t2Space
#print axioms actualCapAttachment_divisor_iff
end KnotHolonomy.ContractRevision20261110.SourceActualCapAttachment
