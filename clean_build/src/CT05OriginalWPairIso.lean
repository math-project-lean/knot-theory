import CT05OriginalWHomeomorph
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT05OriginalWPairIso
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualTwoCapGluing001 SourceOpenCollarGluing
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open GP031045V2 GP031053 CT01CurrentActualAmbientOpenCover CT01CurrentAmbientRetainedOpenSDR
open CT01CurrentFixedClockSeamHomeomorph CT01CurrentAmbientOverlapInclusionsV4
open CT01CurrentSurfaceCompactCoverPullback
open CT05CompactCutPair CT05OriginalInwardPadding CT05OriginalWPositiveSeam CT05OriginalWHomeomorph
attribute [local instance] quotientTopology

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "Clock" => capAttachmentTimeOpen x d
local notation "W" => GlobalBlowup d.disk
local notation "B" => AmbientBoundary d.disk
local notation "U" => ↥(ambientRetainedOpen x d G)
private abbrev chart := ct01CurrentRetainedOpenChart x d G
private abbrev inc (t : Clock) := ct01CurrentRetainedOpenCoreInclusion x d G t

private theorem cut_is_in_original (t : Clock) (w : CT05Cut x d t) :
    w.val ∈ (capAttachmentOriginalPiece x d G : Set (Ambient d.disk)) := by
  have h : actualAttachedTime d.disk w.val ≤ 2+t.val := w.property
  exact h.trans_lt (by linarith [t.property.2])

private theorem cut_inc_eq (t : Clock) (w : CT05Cut x d t) :
    inc x d G t w = chart x d G ⟨w.val,cut_is_in_original x d G t w⟩ := rfl

private theorem cut_inc_injective (t : Clock) : Injective (inc x d G t) := by
  intro a b h
  rw [cut_inc_eq,cut_inc_eq] at h
  exact Subtype.ext (congrArg (fun q : capAttachmentOriginalPiece x d G => q.val) ((chart x d G).injective h))

include G in
private theorem cut_T2 (t : Clock) : T2Space (CT05Cut x d t) := by
  let _ : T2Space (ActualTwoCapAttachment x d G) := ct01_current_quotient_hausdorff x d G
  exact T2Space.of_injective_continuous (cut_inc_injective x d G t) (inc x d G t).continuous

def originalWPositiveCutHomeomorph (t : Clock) : W ≃ₜ CT05Cut x d t := by
  letI : CompactSpace W := globalBlowup_compactSpace d.disk
  letI : T2Space (CT05Cut x d t) := cut_T2 x d G t
  let f := originalWToPositiveCut x d t
  let e := Equiv.ofBijective f (originalW_padding_bijective x d t)
  exact e.toHomeomorphOfContinuousClosed f.continuous f.continuous.isClosedMap

theorem originalWPositiveCutHomeomorph_apply (t : Clock) (w : W) :
    originalWPositiveCutHomeomorph x d G t w = originalWToPositiveCut x d t w := rfl

private theorem padded_boundary_posts (t : Clock) (b : Bool) (θ : UnitS3) :
    (inc x d G t (originalWToPositiveCut x d t (originalBoundaryLabel x d b θ).val)).val =
      (ct01_actual_compact_seam_homeomorph x d G t (if b then Sum.inl θ else Sum.inr θ)).val := by
  have hp (q : lbs) :
      (chart x d G (actualTwoCapOriginalPoint x d G
        (Sum.map (fun θ => (θ,t)) (fun θ => (θ,t)) q))).val =
      (ct01_actual_compact_seam_homeomorph x d G t q).val :=
    (ct01_current_ambient_compact_inclusions_original_posts x d G t q).2.symm.trans
      (ct01_current_ambient_compact_inclusions_readback x d G t
        (ct01_actual_compact_seam_homeomorph x d G t q)).2
  rw [cut_inc_eq]
  cases b
  · have h : (originalWToPositiveCut x d t (originalBoundaryLabel x d false θ).val).val =
      (actualTwoCapOriginalPoint x d G (.inr (θ,t))).val :=
      originalWToPositiveCut_seam x d t false θ
    exact (congrArg (fun p => (chart x d G p).val) (Subtype.ext h)).trans (hp (.inr θ))
  · have h : (originalWToPositiveCut x d t (originalBoundaryLabel x d true θ).val).val =
      (actualTwoCapOriginalPoint x d G (.inl (θ,t))).val :=
      originalWToPositiveCut_seam x d t true θ
    exact (congrArg (fun p => (chart x d G p).val) (Subtype.ext h)).trans (hp (.inl θ))

theorem originalWPositiveCut_boundary_iff (t : Clock) (w : W) :
    w ∈ B ↔ originalWPositiveCutHomeomorph x d G t w ∈ cutSeam x d G t := by
  rw [originalWPositiveCutHomeomorph_apply]
  refine ⟨fun h => originalWToPositiveCut_mapsTo x d G t h,?_⟩
  intro hw
  obtain ⟨a,ha⟩ := hw
  have H (b : Bool) (θ : UnitS3)
      (h : (ct01_actual_compact_seam_homeomorph x d G t (if b then Sum.inl θ else Sum.inr θ)).val =
        (inc x d G t (originalWToPositiveCut x d t w)).val) : w ∈ B := by
    have hh := (padded_boundary_posts x d G t b θ).trans h
    have h1 := cut_inc_injective x d G t (Subtype.ext hh)
    have h2 := (originalW_padding_bijective x d t).injective h1
    exact h2 ▸ (originalBoundaryLabel x d b θ).property
  cases a with
  | inl θ => exact H true θ ha
  | inr θ => exact H false θ ha

def originalWPositiveSeamPairIso (t : Clock) :
    TopPair.ofSubset (X := TopCat.of W) (AmbientBoundary d.disk) ≅
      TopPair.ofSubset (X := TopCat.of (CT05Cut x d t)) (cutSeam x d G t) :=
  TopPair.ofSubsetIso (originalWPositiveCutHomeomorph x d G t)
    (originalWPositiveCut_boundary_iff x d G t)

theorem originalWPositiveSeamPairIso_hom (t : Clock) :
    (originalWPositiveSeamPairIso x d G t).hom = originalWPositiveSeamPairMap x d G t := by
  apply TopPair.hom_ext_of_fst
  ext w
  exact originalWPositiveCutHomeomorph_apply x d G t w

#print axioms originalWPositiveCutHomeomorph
#print axioms originalWPositiveSeamPairIso_hom
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT05OriginalWPairIso
