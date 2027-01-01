import KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
import KnotHolonomy.ContractRevision20261110.SourceActualCapCompactCores001
import KnotHolonomy.ContractRevision20261110.SourceActualCompletionCompactSublevel001

/-! Compactness of the actual two-cap quotient, from three genuine compact
pieces. The proof covers both cap balls using their actual narrow collars,
and covers the rest of the original cut using the actual end-coordinate
decomposition. Compactness is proved, not included as a new Input field. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxRecDepth 4096
open Set Function Manifold Topology Metric
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261110.SourceActualTwoCapCompact001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceOpenCollarGluing SourceActualCollarIdentification
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualIncomingAttachment001 SourceActualTwoCapGluing001
open SourceActualCapCompactCores001 SourceActualCompletionCompactSublevel001

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

def twoCapMiddleTime : ℝ := 2+capAttachmentWidth x d/2

def twoCapMiddleCarrier : Set (Completion.Ambient d.disk) :=
  {q | actualAttachedTime d.disk q≤twoCapMiddleTime x d}

theorem twoCapMiddleCarrier_isCompact : IsCompact (twoCapMiddleCarrier x d) := by
  apply actualAttachedTime_sublevel_isCompact
  have hb := capAttachmentWidth_pos x d
  change 0≤2+capAttachmentWidth x d/2
  linarith

def twoCapMiddlePoint (q : twoCapMiddleCarrier x d) : capAttachmentOriginalPiece x d G :=
  ⟨q.val,by
    have h := q.property
    have hb := capAttachmentWidth_pos x d
    change actualAttachedTime d.disk q.val≤2+capAttachmentWidth x d/2 at h
    change actualAttachedTime d.disk q.val<(1+capAttachmentWidth x d)+1
    linarith⟩

theorem twoCapMiddlePoint_continuous : Continuous (twoCapMiddlePoint x d G) :=
  continuous_subtype_val.subtype_mk _

def twoCapMiddleInclusion (q : twoCapMiddleCarrier x d) : ActualTwoCapAttachment x d G :=
  rightInclusion (actualTwoCapOverlap x d G) (twoCapMiddlePoint x d G q)

theorem twoCapMiddleInclusion_isCompact_range :
    IsCompact (range (twoCapMiddleInclusion x d G)) := by
  letI : CompactSpace (twoCapMiddleCarrier x d) :=
    isCompact_iff_compactSpace.mp (twoCapMiddleCarrier_isCompact x d)
  exact isCompact_range ((rightInclusion_isOpenEmbedding (actualTwoCapOverlap x d G)).continuous.comp
    (twoCapMiddlePoint_continuous x d G))

def actualTwoCapCompactCarrier : Set (ActualTwoCapAttachment x d G) :=
  (leftInclusion (actualTwoCapOverlap x d G) ∘ Sum.inl) '' range (outgoingCapCorePoint x d) ∪
    (leftInclusion (actualTwoCapOverlap x d G) ∘ Sum.inr) '' range incomingCapCorePoint ∪
      range (twoCapMiddleInclusion x d G)

theorem actualTwoCapCompactCarrier_isCompact : IsCompact (actualTwoCapCompactCarrier x d G) := by
  exact ((outgoingCapCorePoint_isCompact_range x d).image
    ((leftInclusion_isOpenEmbedding (actualTwoCapOverlap x d G)).continuous.comp continuous_inl)).union
      ((incomingCapCorePoint_isCompact_range).image
        ((leftInclusion_isOpenEmbedding (actualTwoCapOverlap x d G)).continuous.comp continuous_inr)) |>.union
          (twoCapMiddleInclusion_isCompact_range x d G)

theorem actualTwoCapCompactCarrier_outgoing (y : capAttachmentBall x d) :
    leftInclusion (actualTwoCapOverlap x d G) (.inl y) ∈ actualTwoCapCompactCarrier x d G := by
  rcases outgoingCapCore_or_short_collar x d y with hy | ⟨p,hp,ht⟩
  · exact Or.inl (Or.inl ⟨y,hy,rfl⟩)
  · have hq : (capAttachmentOriginalPoint x d G p).val ∈ twoCapMiddleCarrier x d := by
      change actualAttachedTime d.disk
        (ASDGeometry.openEndMap true (p.1,capAttachmentShift x d p.2))≤twoCapMiddleTime x d
      rw [actualAttachedTime_openEnd_all]
      change 2+p.2.val≤2+capAttachmentWidth x d/2
      linarith
    let q : twoCapMiddleCarrier x d := ⟨_,hq⟩
    refine Or.inr ⟨q,?_⟩
    have he : twoCapMiddlePoint x d G q=capAttachmentOriginalPoint x d G p := Subtype.ext rfl
    change rightInclusion (actualTwoCapOverlap x d G) (twoCapMiddlePoint x d G q)=_
    rw [he,← actualTwoCapAttachment_outgoing_identification,hp]

theorem actualTwoCapCompactCarrier_incoming (y : incomingCapBall) :
    leftInclusion (actualTwoCapOverlap x d G) (.inr y) ∈ actualTwoCapCompactCarrier x d G := by
  rcases incomingCapCore_or_short_collar (capAttachmentWidth x d) (capAttachmentWidth_pos x d) y
    with hy | ⟨p,hp,ht⟩
  · exact Or.inl (Or.inr ⟨y,hy,rfl⟩)
  · have hq : (incomingAttachmentOriginalPoint x d G p).val ∈ twoCapMiddleCarrier x d := by
      change actualAttachedTime d.disk
        (ASDGeometry.openEndMap false (p.1,capAttachmentShift x d p.2))≤twoCapMiddleTime x d
      rw [actualAttachedTime_openEnd_all]
      change 2+p.2.val≤2+capAttachmentWidth x d/2
      linarith
    let q : twoCapMiddleCarrier x d := ⟨_,hq⟩
    refine Or.inr ⟨q,?_⟩
    have he : twoCapMiddlePoint x d G q=incomingAttachmentOriginalPoint x d G p := Subtype.ext rfl
    have hpy : incomingAttachmentCapPoint x d p=y := hp
    change rightInclusion (actualTwoCapOverlap x d G) (twoCapMiddlePoint x d G q)=_
    rw [he,← actualTwoCapAttachment_incoming_identification,hpy]

theorem actualTwoCapCompactCarrier_original (y : capAttachmentOriginalPiece x d G) :
    rightInclusion (actualTwoCapOverlap x d G) y ∈ actualTwoCapCompactCarrier x d G := by
  classical
  by_cases hy : actualAttachedTime d.disk y.val≤twoCapMiddleTime x d
  · exact Or.inr ⟨⟨y.val,hy⟩,congrArg (rightInclusion (actualTwoCapOverlap x d G))
      (Subtype.ext rfl)⟩
  · have hb := capAttachmentWidth_pos x d
    have ht : 0<actualAttachedTime d.disk y.val := by
      change ¬ actualAttachedTime d.disk y.val≤2+capAttachmentWidth x d/2 at hy
      linarith
    obtain ⟨side,p,hp⟩ := exists_actualOpenEnd_of_attachedTime_pos d.disk y.val ht
    have hptime : p.2.val=actualAttachedTime d.disk y.val := by
      rw [←hp,actualAttachedTime_openEnd_all]
    have hlo : 0<p.2.val-2 := by
      rw [hptime]
      change ¬ actualAttachedTime d.disk y.val≤2+capAttachmentWidth x d/2 at hy
      linarith
    have hhi : p.2.val-2<capAttachmentWidth x d := by
      rw [hptime]
      have h := y.property
      change actualAttachedTime d.disk y.val<(1+capAttachmentWidth x d)+1 at h
      linarith
    let q : UnitS3 × capAttachmentTimeOpen x d := (p.1,⟨p.2.val-2,hlo,hhi⟩)
    have hqt : capAttachmentShift x d q.2=p.2 := by
      apply Subtype.ext
      change 2+(p.2.val-2)=p.2.val
      ring
    cases side with
    | false =>
        have he : incomingAttachmentOriginalPoint x d G q=y := by
          apply Subtype.ext
          change ASDGeometry.openEndMap false (q.1,capAttachmentShift x d q.2)=y.val
          rw [hqt]
          exact hp
        rw [←he,←actualTwoCapAttachment_incoming_identification]
        exact actualTwoCapCompactCarrier_incoming x d G _
    | true =>
        have he : capAttachmentOriginalPoint x d G q=y := by
          apply Subtype.ext
          change ASDGeometry.openEndMap true (q.1,capAttachmentShift x d q.2)=y.val
          rw [hqt]
          exact hp
        rw [←he,←actualTwoCapAttachment_outgoing_identification]
        exact actualTwoCapCompactCarrier_outgoing x d G _

theorem actualTwoCapCompactCarrier_eq_univ : actualTwoCapCompactCarrier x d G=univ := by
  apply Set.eq_univ_iff_forall.mpr
  intro q
  refine Quotient.inductionOn q ?_
  rintro ((a | b) | y)
  · exact actualTwoCapCompactCarrier_outgoing x d G a
  · exact actualTwoCapCompactCarrier_incoming x d G b
  · exact actualTwoCapCompactCarrier_original x d G y

theorem actualTwoCapAttachment_compactSpace : CompactSpace (ActualTwoCapAttachment x d G) := by
  refine ⟨?_⟩
  rw [←actualTwoCapCompactCarrier_eq_univ]
  exact actualTwoCapCompactCarrier_isCompact x d G

#print axioms actualTwoCapCompactCarrier_eq_univ
#print axioms actualTwoCapAttachment_compactSpace
end KnotHolonomy.ContractRevision20261110.SourceActualTwoCapCompact001
