import CT05OriginalInwardPadding
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT05OriginalWPositiveSeam
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualTwoCapGluing001 SourceOpenCollarGluing
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open GP031045V2 GP031053 CT01CurrentActualAmbientOpenCover CT01CurrentAmbientRetainedOpenSDR
open CT01CurrentFixedClockSeamHomeomorph CT01CurrentAmbientOverlapInclusionsV4
open CT05CompactCutPair CT05OriginalInwardPadding
attribute [local instance] quotientTopology

section Glue
variable {A X Y : Type} [TopologicalSpace A] [TopologicalSpace X] [TopologicalSpace Y]
variable {f₀ f₁ : A → X} (e₀ : IsOpenEmbedding f₀) (e₁ : IsOpenEmbedding f₁)
variable (hD : Disjoint (range f₀) (range f₁)) (k : C(X,Y)) (g₀ g₁ : C(A,Y)) (S : Set A)
variable (hC : IsClosed (f₀ '' S ∪ f₁ '' S))
variable (h₀ : ∀ p, p ∉ S → g₀ p = k (f₀ p))
variable (h₁ : ∀ p, p ∉ S → g₁ p = k (f₁ p))

private def glueFn (x : X) : Y := by
  classical
  exact if h : x ∈ range f₀ then g₀ (e₀.isEmbedding.toHomeomorph.symm ⟨x,h⟩)
    else if h : x ∈ range f₁ then g₁ (e₁.isEmbedding.toHomeomorph.symm ⟨x,h⟩) else k x

private theorem glueFn_zero (p : A) : glueFn e₀ e₁ k g₀ g₁ (f₀ p) = g₀ p := by
  classical
  unfold glueFn
  rw [dite_eq_left (mem_range_self p)]
  exact congrArg g₀ (e₀.isEmbedding.toHomeomorph.symm_apply_apply p)

include hD in
private theorem glueFn_one (p : A) : glueFn e₀ e₁ k g₀ g₁ (f₁ p) = g₁ p := by
  classical
  unfold glueFn
  rw [dite_eq_right (fun h => disjoint_left.mp hD h (mem_range_self p)), dite_eq_left (mem_range_self p)]
  exact congrArg g₁ (e₁.isEmbedding.toHomeomorph.symm_apply_apply p)

private def glue : C(X,Y) := ⟨glueFn e₀ e₁ k g₀ g₁, by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ range f₀
  · apply ContinuousOn.continuousAt _ (e₀.isOpen_range.mem_nhds hx)
    rw [continuousOn_iff_continuous_domRestrict]
    refine (g₀.continuous.comp e₀.isEmbedding.toHomeomorph.symm.continuous).congr ?_
    intro y
    obtain ⟨p,hp⟩ := y.property
    have hy : y = e₀.isEmbedding.toHomeomorph p := Subtype.ext hp.symm
    rw [hy]
    exact ((glueFn_zero e₀ e₁ k g₀ g₁ p).trans
      (congrArg g₀ (e₀.isEmbedding.toHomeomorph.symm_apply_apply p)).symm).symm
  · by_cases hyy : x ∈ range f₁
    · apply ContinuousOn.continuousAt _ (e₁.isOpen_range.mem_nhds hyy)
      rw [continuousOn_iff_continuous_domRestrict]
      refine (g₁.continuous.comp e₁.isEmbedding.toHomeomorph.symm.continuous).congr ?_
      intro y
      obtain ⟨p,hp⟩ := y.property
      have hy : y = e₁.isEmbedding.toHomeomorph p := Subtype.ext hp.symm
      rw [hy]
      exact ((glueFn_one e₀ e₁ hD k g₀ g₁ p).trans
        (congrArg g₁ (e₁.isEmbedding.toHomeomorph.symm_apply_apply p)).symm).symm
    · have hc : x ∈ (f₀ '' S ∪ f₁ '' S)ᶜ := by
        rintro (⟨p,_,hp⟩|⟨p,_,hp⟩)
        · exact hx ⟨p,hp⟩
        · exact hyy ⟨p,hp⟩
      apply k.continuous.continuousAt.congr_of_eventuallyEq
      filter_upwards [hC.isOpen_compl.mem_nhds hc] with y hy
      by_cases h₀y : y ∈ range f₀
      · obtain ⟨p,rfl⟩ := h₀y
        exact (glueFn_zero e₀ e₁ k g₀ g₁ p).trans (h₀ p (fun hp => hy (.inl ⟨p,hp,rfl⟩)))
      · by_cases h₁y : y ∈ range f₁
        · obtain ⟨p,rfl⟩ := h₁y
          exact (glueFn_one e₀ e₁ hD k g₀ g₁ p).trans (h₁ p (fun hp => hy (.inr ⟨p,hp,rfl⟩)))
        · unfold glueFn
          rw [dite_eq_right h₀y,dite_eq_right h₁y]⟩
end Glue

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "Clock" => capAttachmentTimeOpen x d
local notation "Domain" => UnitS3 × CollarTime (globalCollarWidth d.disk)
local notation "W" => GlobalBlowup d.disk

private def unpadded (t : Clock) : C(W,CT05Cut x d t) :=
  ⟨fun w => ⟨ambientCore d.disk w,by change (0:ℝ) ≤ 2+t.val; linarith [t.property.1]⟩,
    (core_continuous _).subtype_mk (fun _ => by change (0:ℝ) ≤ 2+t.val; linarith [t.property.1])⟩

private def support : Set Domain := {p | p.2.val ≤ inwardRadius x d}
private theorem support_compact : IsCompact (support x d) := by
  have hw : (0:ℝ) < globalCollarWidth d.disk := (globalCollarTimeZero d.disk).property.2
  have hr : inwardRadius x d < globalCollarWidth d.disk := by dsimp [inwardRadius]; linarith
  let inc : Set.Icc (0:ℝ) (inwardRadius x d) → CollarTime (globalCollarWidth d.disk) :=
    fun r => ⟨r.val,r.property.1,r.property.2.trans_lt hr⟩
  have hinc : Continuous inc := continuous_subtype_val.subtype_mk _
  let lift : UnitS3 × Set.Icc (0:ℝ) (inwardRadius x d) → Domain :=
    fun p => (p.1,inc p.2)
  have hc : Continuous lift := continuous_fst.prodMk (hinc.comp continuous_snd)
  have h : range lift = support x d := by
    ext p
    constructor
    · rintro ⟨q,rfl⟩
      exact q.2.property.2
    · intro hp
      refine ⟨(p.1,⟨p.2.val,p.2.property.1,hp⟩),?_⟩
      rfl
  exact h ▸ isCompact_range hc

private theorem disjoint_ranges :
    Disjoint (range (globalInnerCollar d.disk)) (range (globalOuterCollar d.disk)) :=
  (global_collar_ranges_disjoint d.disk).symm

def originalWToPositiveCut (t : Clock) : C(W,CT05Cut x d t) :=
  glue (globalInnerCollar_isOpenEmbedding d.disk) (globalOuterCollar_isOpenEmbedding d.disk)
    (disjoint_ranges x d) (unpadded x d t) (actualInwardPad x d false t) (actualInwardPad x d true t)
    (support x d)
    ((((support_compact x d).image (globalInnerCollar_isOpenEmbedding d.disk).continuous).union
      ((support_compact x d).image (globalOuterCollar_isOpenEmbedding d.disk).continuous)).isClosed)
    (fun p hp => Subtype.ext (actualInwardPad_matches_core_beyond_band x d false t p (le_of_not_ge hp)))
    (fun p hp => Subtype.ext (actualInwardPad_matches_core_beyond_band x d true t p (le_of_not_ge hp)))

theorem originalWToPositiveCut_seam (t : Clock) (b : Bool) (θ : UnitS3) :
    (originalWToPositiveCut x d t (originalBoundaryLabel x d b θ).val).val =
      ambientEnd d.disk (originalBoundaryLabel x d b θ,
        ⟨2+t.val,by change (0:ℝ) ≤ 2+t.val; linarith [t.property.1]⟩) := by
  have h := actualInwardPad_boundary_at_positive_seam x d b t θ
  cases b
  · have hh := glueFn_zero (globalInnerCollar_isOpenEmbedding d.disk)
      (globalOuterCollar_isOpenEmbedding d.disk) (unpadded x d t)
      (actualInwardPad x d false t) (actualInwardPad x d true t) (θ,globalCollarTimeZero d.disk)
    exact (congrArg Subtype.val hh).trans h
  · have hh := glueFn_one (globalInnerCollar_isOpenEmbedding d.disk)
      (globalOuterCollar_isOpenEmbedding d.disk) (disjoint_ranges x d) (unpadded x d t)
      (actualInwardPad x d false t) (actualInwardPad x d true t) (θ,globalCollarTimeZero d.disk)
    exact (congrArg Subtype.val hh).trans h

theorem originalWToPositiveCut_mapsTo (t : Clock) :
    MapsTo (originalWToPositiveCut x d t) (AmbientBoundary d.disk) (cutSeam x d G t) := by
  intro w hw
  change w ∈ ModelWithCorners.boundary (GlobalBlowup d.disk) at hw
  rw [global_boundary_collar_ends] at hw
  rcases hw with ⟨θ,rfl⟩|⟨θ,rfl⟩
  · use Sum.inl θ
    have h := originalWToPositiveCut_seam x d t true θ
    have hh := (ct01_current_ambient_compact_inclusions_original_posts x d G t (.inl θ)).2
    have hk := (ct01_current_ambient_compact_inclusions_readback x d G t
      (ct01_actual_compact_seam_homeomorph x d G t (.inl θ))).2
    apply hk.symm.trans (hh.trans _)
    change rightInclusion (actualTwoCapOverlap x d G) (actualTwoCapOriginalPoint x d G (.inl (θ,t))) =
      (ct01CurrentRetainedOpenCoreInclusion x d G t
        (originalWToPositiveCut x d t (globalOuterCollar d.disk (θ,globalCollarTimeZero d.disk)))).val
    change (ct01CurrentRetainedOpenChart x d G (actualTwoCapOriginalPoint x d G (.inl (θ,t)))).val = _
    exact congrArg (fun a => (ct01CurrentRetainedOpenChart x d G a).val) (Subtype.ext h.symm)
  · use Sum.inr θ
    have h := originalWToPositiveCut_seam x d t false θ
    have hh := (ct01_current_ambient_compact_inclusions_original_posts x d G t (.inr θ)).2
    have hk := (ct01_current_ambient_compact_inclusions_readback x d G t
      (ct01_actual_compact_seam_homeomorph x d G t (.inr θ))).2
    apply hk.symm.trans (hh.trans _)
    change rightInclusion (actualTwoCapOverlap x d G) (actualTwoCapOriginalPoint x d G (.inr (θ,t))) =
      (ct01CurrentRetainedOpenCoreInclusion x d G t
        (originalWToPositiveCut x d t (globalInnerCollar d.disk (θ,globalCollarTimeZero d.disk)))).val
    change (ct01CurrentRetainedOpenChart x d G (actualTwoCapOriginalPoint x d G (.inr (θ,t)))).val = _
    exact congrArg (fun a => (ct01CurrentRetainedOpenChart x d G a).val) (Subtype.ext h.symm)

def originalWPositiveSeamPairMap (t : Clock) :=
  TopPair.ofSubsetMap (TopCat.ofHom (originalWToPositiveCut x d t))
    (originalWToPositiveCut_mapsTo x d G t)

#print axioms originalWToPositiveCut_seam
#print axioms originalWPositiveSeamPairMap
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT05OriginalWPositiveSeam
