import KnotHolonomy.ContractRevision20261110.SourceActualIncomingAttachment001

/-! The two genuine caps are attached simultaneously to the SAME truncated
original completion. The outgoing point is the reviewed SOURCE cap flow;
the incoming point is the fixed unknot radial four-ball. Both original
end maps, their disjointness and their closed cross graphs are used here.
No replacement manifold or abstract closedness field is postulated. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 1024
set_option maxRecDepth 4096
open Set Function Manifold Topology Metric
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109
open SourceEndpointContracts SourceOpenCollarGluing
open SourceActualCapAttachment SourceActualIncomingUnknotCollar001
open SourceActualIncomingAttachment001

private theorem sumElim_openEmbedding {A B C : Type*}
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]
    {f : A → C} {g : B → C} (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
    (hfg : ∀ a b, f a ≠ g b) : IsOpenEmbedding (Sum.elim f g) := by
  refine .of_continuous_injective_isOpenMap (hf.continuous.sumElim hg.continuous) ?_ ?_
  · rintro (a | b) (a' | b') h
    · exact congrArg Sum.inl (hf.injective h)
    · exact False.elim (hfg a b' h)
    · exact False.elim (hfg a' b h.symm)
    · exact congrArg Sum.inr (hg.injective h)
  · intro U hU
    have hi : Sum.elim f g '' U = f '' (Sum.inl ⁻¹' U) ∪ g '' (Sum.inr ⁻¹' U) := by
      ext c
      constructor
      · rintro ⟨a | b,h,hc⟩
        · exact Or.inl ⟨a,h,hc⟩
        · exact Or.inr ⟨b,h,hc⟩
      · rintro (⟨a,h,hc⟩ | ⟨b,h,hc⟩)
        · exact ⟨.inl a,h,hc⟩
        · exact ⟨.inr b,h,hc⟩
    rw [hi]
    exact (hf.isOpenMap _ (hU.preimage continuous_inl)).union
      (hg.isOpenMap _ (hU.preimage continuous_inr))

private theorem crossGraph_eq_range {A B P : Type*}
    [TopologicalSpace A] [TopologicalSpace B]
    (e : OpenPartialHomeomorph A B) (f : P → A) (g : P → B)
    (hsource : e.source = range f) (hon : ∀ p, e (f p)=g p) :
    crossGraph e = range (fun p => (f p,g p)) := by
  ext z
  constructor
  · rintro ⟨hx,hy⟩
    rw [hsource] at hx
    obtain ⟨p,hp⟩ := hx
    refine ⟨p,Prod.ext hp ?_⟩
    change g p=z.2
    rw [← hon p,hp]
    exact hy
  · rintro ⟨p,rfl⟩
    exact ⟨hsource ▸ mem_range_self p,hon p⟩

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk)

abbrev actualTwoCapPieces := capAttachmentBall x d ⊕ incomingCapBall
abbrev actualTwoCapParameters :=
  (UnitS3 × capAttachmentTimeOpen x d) ⊕ (UnitS3 × capAttachmentTimeOpen x d)

def actualTwoCapPoint : actualTwoCapParameters x d → actualTwoCapPieces x d :=
  Sum.elim (fun p => Sum.inl (capAttachmentCapPoint x d p))
    (fun p => Sum.inr (incomingAttachmentCapPoint x d p))

def actualTwoCapOriginalPoint : actualTwoCapParameters x d → capAttachmentOriginalPiece x d G :=
  Sum.elim (capAttachmentOriginalPoint x d G) (incomingAttachmentOriginalPoint x d G)

theorem actualTwoCapPoint_isOpenEmbedding : IsOpenEmbedding (actualTwoCapPoint x d) :=
  sumElim_openEmbedding
    (IsOpenEmbedding.inl.comp (capAttachmentCapPoint_isOpenEmbedding x d))
    (IsOpenEmbedding.inr.comp (incomingAttachmentCapPoint_isOpenEmbedding x d))
    (by intro a b h; cases h)

theorem actualTwoCapOriginalPoint_isOpenEmbedding :
    IsOpenEmbedding (actualTwoCapOriginalPoint x d G) :=
  sumElim_openEmbedding (capAttachmentOriginalPoint_isOpenEmbedding x d G)
    (incomingAttachmentOriginalPoint_isOpenEmbedding x d G)
    (fun a b h => incomingAttachmentOriginalPoint_ne_outgoing x d G b a h.symm)

def actualTwoCapOverlap :
    OpenPartialHomeomorph (actualTwoCapPieces x d) (capAttachmentOriginalPiece x d G) := by
  letI : Nonempty (actualTwoCapParameters x d) := ⟨.inl (capAttachmentAnchor x d)⟩
  exact ((actualTwoCapPoint_isOpenEmbedding x d).toOpenPartialHomeomorph
    (actualTwoCapPoint x d)).symm.trans
      ((actualTwoCapOriginalPoint_isOpenEmbedding x d G).toOpenPartialHomeomorph
        (actualTwoCapOriginalPoint x d G))

theorem actualTwoCapOverlap_source :
    (actualTwoCapOverlap x d G).source = range (actualTwoCapPoint x d) := by
  simp only [actualTwoCapOverlap,OpenPartialHomeomorph.trans_source,
    OpenPartialHomeomorph.symm_source,IsOpenEmbedding.toOpenPartialHomeomorph_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_target,preimage_univ,inter_univ]

theorem actualTwoCapOverlap_on (p : actualTwoCapParameters x d) :
    actualTwoCapOverlap x d G (actualTwoCapPoint x d p) =
      actualTwoCapOriginalPoint x d G p := by
  letI : Nonempty (actualTwoCapParameters x d) := ⟨.inl (capAttachmentAnchor x d)⟩
  change actualTwoCapOriginalPoint x d G
    (((actualTwoCapPoint_isOpenEmbedding x d).toOpenPartialHomeomorph
      (actualTwoCapPoint x d)).symm (actualTwoCapPoint x d p)) = _
  rw [(actualTwoCapPoint_isOpenEmbedding x d).toOpenPartialHomeomorph_left_inv]

theorem actualTwoCapOverlap_crossGraph :
    crossGraph (actualTwoCapOverlap x d G) =
      Prod.map Sum.inl id '' crossGraph (actualCapOverlap x d G) ∪
        Prod.map Sum.inr id '' crossGraph (actualIncomingOverlap x d G) := by
  rw [crossGraph_eq_range _ _ _ (actualTwoCapOverlap_source x d G)
      (actualTwoCapOverlap_on x d G),
    crossGraph_eq_range _ _ _ (actualCapOverlap_source x d G) (actualCapOverlap_on x d G),
    crossGraph_eq_range _ _ _ (actualIncomingOverlap_source x d G)
      (actualIncomingOverlap_on x d G)]
  ext z
  constructor
  · rintro ⟨p | p,rfl⟩
    · exact Or.inl ⟨_,⟨p,rfl⟩,rfl⟩
    · exact Or.inr ⟨_,⟨p,rfl⟩,rfl⟩
  · rintro (⟨y,⟨p,rfl⟩,rfl⟩ | ⟨y,⟨p,rfl⟩,rfl⟩)
    · exact ⟨.inl p,rfl⟩
    · exact ⟨.inr p,rfl⟩

theorem actualTwoCapOverlap_crossGraph_isClosed :
    IsClosed (crossGraph (actualTwoCapOverlap x d G)) := by
  rw [actualTwoCapOverlap_crossGraph]
  exact ((IsClosedEmbedding.inl.prodMap IsClosedEmbedding.id).isClosedMap _
    (actualCapOverlap_crossGraph_isClosed x d G)).union
      ((IsClosedEmbedding.inr.prodMap IsClosedEmbedding.id).isClosedMap _
        (actualIncomingOverlap_crossGraph_isClosed x d G))

abbrev ActualTwoCapAttachment := GluedCollar (actualTwoCapOverlap x d G)

theorem actualTwoCapAttachment_t2Space : T2Space (ActualTwoCapAttachment x d G) := by
  letI := G.ambientT2
  exact gluedCollar_t2Space_of_closedCrossGraph _
    (actualTwoCapOverlap_crossGraph_isClosed x d G)

theorem actualTwoCapAttachment_secondCountable :
    SecondCountableTopology (ActualTwoCapAttachment x d G) := by
  letI := G.ambientSecondCountable
  infer_instance

theorem actualTwoCapAttachment_outgoing_identification
    (p : UnitS3 × capAttachmentTimeOpen x d) :
    leftInclusion (actualTwoCapOverlap x d G) (.inl (capAttachmentCapPoint x d p)) =
      rightInclusion (actualTwoCapOverlap x d G) (capAttachmentOriginalPoint x d G p) := by
  apply (left_right_eq_iff _ _ _).mpr
  refine ⟨?_,actualTwoCapOverlap_on x d G (.inl p)⟩
  rw [actualTwoCapOverlap_source]
  exact ⟨Sum.inl p,rfl⟩

theorem actualTwoCapAttachment_incoming_identification
    (p : UnitS3 × capAttachmentTimeOpen x d) :
    leftInclusion (actualTwoCapOverlap x d G) (.inr (incomingAttachmentCapPoint x d p)) =
      rightInclusion (actualTwoCapOverlap x d G) (incomingAttachmentOriginalPoint x d G p) := by
  apply (left_right_eq_iff _ _ _).mpr
  refine ⟨?_,actualTwoCapOverlap_on x d G (.inr p)⟩
  rw [actualTwoCapOverlap_source]
  exact ⟨Sum.inr p,rfl⟩

#print axioms actualTwoCapAttachment_t2Space
#print axioms actualTwoCapAttachment_outgoing_identification
#print axioms actualTwoCapAttachment_incoming_identification
end KnotHolonomy.ContractRevision20261110.SourceActualTwoCapGluing001
