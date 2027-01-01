import CT06LiteralAbsolutePaddingHomotopy
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT06LiteralGlobalPaddingHomotopy
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualTwoCapGluing001 SourceOpenCollarGluing
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open GP031045V2 GP031053 CT01CurrentActualAmbientOpenCover CT01CurrentAmbientRetainedOpenSDR
open CT01CurrentFixedClockSeamHomeomorph CT01CurrentAmbientOverlapInclusionsV4
open CT05CompactCutPair CT05OriginalInwardPadding CT05OriginalWPositiveSeam CT05OriginalWPaddingReadback
open CT06LiteralAbsolutePaddingHomotopy CT01LiteralRetainedW
open scoped unitInterval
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
local notation "T" => CollarTime (globalCollarWidth d.disk)
local notation "Dom" => (unitInterval × (UnitS3 × T))
local notation "W" => GlobalBlowup d.disk
local notation "FullDom" => (unitInterval × W)
local notation "U" => ↥(ambientRetainedOpen x d G)
local notation "XX" => ActualTwoCapAttachment x d G

private def literalCore (t : Clock) : C(W,CT05Cut x d t) :=
  ⟨fun w => ⟨ambientCore d.disk w,by change (0:ℝ) ≤ 2+t.val; linarith [t.property.1]⟩,
    (core_continuous _).subtype_mk (fun _ => by change (0:ℝ) ≤ 2+t.val; linarith [t.property.1])⟩

private abbrev collarI : Dom → FullDom := Prod.map id (globalInnerCollar d.disk)
private abbrev collarO : Dom → FullDom := Prod.map id (globalOuterCollar d.disk)
private abbrev isI : IsOpenEmbedding (collarI x d) :=
  IsOpenEmbedding.id.prodMap (globalInnerCollar_isOpenEmbedding _)
private abbrev isO : IsOpenEmbedding (collarO x d) :=
  IsOpenEmbedding.id.prodMap (globalOuterCollar_isOpenEmbedding _)

private def support : Set Dom := {p | p.2.2.val ≤ inwardRadius x d}
private theorem support_compact : IsCompact (support x d) := by
  have hw : (0:ℝ) < globalCollarWidth d.disk := (globalCollarTimeZero d.disk).property.2
  have hr : inwardRadius x d < globalCollarWidth d.disk := by dsimp [inwardRadius]; linarith
  let inc : Set.Icc (0:ℝ) (inwardRadius x d) → T :=
    fun r => ⟨r.val,r.property.1,r.property.2.trans_lt hr⟩
  have hinc : Continuous inc := continuous_subtype_val.subtype_mk _
  let lift : unitInterval × (UnitS3 × Set.Icc (0:ℝ) (inwardRadius x d)) → Dom :=
    fun p => (p.1,p.2.1,inc p.2.2)
  have hc : Continuous lift :=
    continuous_fst.prodMk (continuous_snd.fst.prodMk (hinc.comp continuous_snd.snd))
  have h : range lift = support x d := by
    ext p
    constructor
    · rintro ⟨q,rfl⟩
      exact q.2.2.property.2
    · intro hp
      exact ⟨(p.1,p.2.1,⟨p.2.2.val,p.2.2.property.1,hp⟩),rfl⟩
  exact h ▸ isCompact_range hc

private theorem disj : Disjoint (range (collarI x d)) (range (collarO x d)) := by
  rw [disjoint_left]
  rintro p ⟨i,hi⟩ ⟨o,ho⟩
  exact disjoint_left.mp (global_collar_ranges_disjoint d.disk)
    ⟨o.2,congrArg Prod.snd ho⟩ ⟨i.2,congrArg Prod.snd hi⟩

private def paddedHomotopy (t : Clock) : C(FullDom,CT05Cut x d t) :=
  glue (isI x d) (isO x d) (disj x d) ((literalCore x d t).comp ContinuousMap.snd)
    (actualPaddingClockHomotopy x d t false) (actualPaddingClockHomotopy x d t true)
    (support x d)
    ((((support_compact x d).image (isI x d).continuous).union
      ((support_compact x d).image (isO x d).continuous)).isClosed)
    (fun p hp => Subtype.ext (actualPaddingClockHomotopy_off x d t false p (le_of_not_ge hp)))
    (fun p hp => Subtype.ext (actualPaddingClockHomotopy_off x d t true p (le_of_not_ge hp)))

private theorem paddedHomotopy_I (t : Clock) (p : Dom) :
    paddedHomotopy x d t (collarI x d p) = actualPaddingClockHomotopy x d t false p :=
  glueFn_zero (isI x d) (isO x d) ((literalCore x d t).comp ContinuousMap.snd)
    (actualPaddingClockHomotopy x d t false) (actualPaddingClockHomotopy x d t true) p
private theorem paddedHomotopy_O (t : Clock) (p : Dom) :
    paddedHomotopy x d t (collarO x d p) = actualPaddingClockHomotopy x d t true p :=
  glueFn_one (isI x d) (isO x d) (disj x d) ((literalCore x d t).comp ContinuousMap.snd)
    (actualPaddingClockHomotopy x d t false) (actualPaddingClockHomotopy x d t true) p

private theorem paddedHomotopy_outside (t : Clock) (u : unitInterval) (w : W)
    (hI : w ∉ range (globalInnerCollar d.disk)) (hO : w ∉ range (globalOuterCollar d.disk)) :
    paddedHomotopy x d t (u,w) = literalCore x d t w := by
  classical
  change glueFn (isI x d) (isO x d) ((literalCore x d t).comp ContinuousMap.snd)
    (actualPaddingClockHomotopy x d t false) (actualPaddingClockHomotopy x d t true) (u,w) = _
  unfold glueFn
  rw [dite_eq_right (show (u,w) ∉ range (collarI x d) from
    fun ⟨p,h⟩ => hI ⟨p.2,congrArg Prod.snd h⟩),
    dite_eq_right (show (u,w) ∉ range (collarO x d) from
    fun ⟨p,h⟩ => hO ⟨p.2,congrArg Prod.snd h⟩)]
  rfl

private theorem paddedZero (t : Clock) (w : W) : paddedHomotopy x d t (0,w) = literalCore x d t w := by
  by_cases hI : w ∈ range (globalInnerCollar d.disk)
  · obtain ⟨p,rfl⟩ := hI
    exact (paddedHomotopy_I x d t (0,p)).trans (Subtype.ext
      (actualPaddingClockHomotopy_atZero x d t false p))
  · by_cases hO : w ∈ range (globalOuterCollar d.disk)
    · obtain ⟨p,rfl⟩ := hO
      exact (paddedHomotopy_O x d t (0,p)).trans (Subtype.ext
        (actualPaddingClockHomotopy_atZero x d t true p))
    · exact paddedHomotopy_outside x d t 0 w hI hO

private theorem paddedOne (t : Clock) (w : W) :
    paddedHomotopy x d t (1,w) = originalWToPositiveCut x d t w := by
  by_cases hI : w ∈ range (globalInnerCollar d.disk)
  · obtain ⟨p,rfl⟩ := hI
    exact (paddedHomotopy_I x d t (1,p)).trans ((Subtype.ext
      (actualPaddingClockHomotopy_atOne x d t false p)).trans
      (originalW_padding_apply_collar x d t false p).symm)
  · by_cases hO : w ∈ range (globalOuterCollar d.disk)
    · obtain ⟨p,rfl⟩ := hO
      exact (paddedHomotopy_O x d t (1,p)).trans ((Subtype.ext
        (actualPaddingClockHomotopy_atOne x d t true p)).trans
        (originalW_padding_apply_collar x d t true p).symm)
    · exact (paddedHomotopy_outside x d t 1 w hI hO).trans
        (Subtype.ext (originalW_padding_apply_outside x d t w hI hO).symm)

def literalOriginalWToX : C(W,XX) :=
  (ContinuousMap.subtypeVal (ambientRetainedOpen x d G)).comp
    (actual_CT01_retained_W_inclusion x d G)

def paddedOriginalWToX (t : Clock) : C(W,XX) :=
  (ContinuousMap.subtypeVal (ambientRetainedOpen x d G)).comp
    ((ct01CurrentRetainedOpenCoreInclusion x d G t).comp (originalWToPositiveCut x d t))

/-- The two maps into the literal closed original quotient are homotopic.
This is an absolute homotopy, not a claim that the unpadded map is a pair map. -/
def actual_CT06_padded_absolute_homotopy (t : Clock) :
    (literalOriginalWToX x d G).Homotopy (paddedOriginalWToX x d G t) where
  toContinuousMap := (ContinuousMap.subtypeVal (ambientRetainedOpen x d G)).comp
    ((ct01CurrentRetainedOpenCoreInclusion x d G t).comp (paddedHomotopy x d t))
  map_zero_left w := by
    change (ct01CurrentRetainedOpenCoreInclusion x d G t (paddedHomotopy x d t (0,w))).val =
      (actual_CT01_retained_W_inclusion x d G w).val
    rw [paddedZero]
    exact congrArg (fun p : U => p.val) (actual_CT01_W_through_clock_core x d G t w)
  map_one_left w := by
    change (ct01CurrentRetainedOpenCoreInclusion x d G t (paddedHomotopy x d t (1,w))).val =
      (ct01CurrentRetainedOpenCoreInclusion x d G t (originalWToPositiveCut x d t w)).val
    rw [paddedOne]

def actual_CT06_same_CT01_clock_absolute_homotopy (K : CT01Data x d G) :
    (literalOriginalWToX x d G).Homotopy (paddedOriginalWToX x d G K.clock) :=
  actual_CT06_padded_absolute_homotopy x d G K.clock

#print axioms actual_CT06_padded_absolute_homotopy
#print axioms actual_CT06_same_CT01_clock_absolute_homotopy
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT06LiteralGlobalPaddingHomotopy
