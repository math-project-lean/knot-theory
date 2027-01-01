import CT04ActualNamedIntegralHTop
noncomputable section
set_option warningAsError true
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualPaddingBoundaryTrace
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualTwoCapGluing001 SourceOpenCollarGluing
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open GP031045V2 GP031053 CT01CurrentActualAmbientOpenCover CT01CurrentAmbientRetainedOpenSDR
open CT01CurrentFixedClockSeamHomeomorph CT01CurrentAmbientOverlapInclusionsV4
open CT05CompactCutPair CT05OriginalInwardPadding CT05OriginalWPositiveSeam CT05OriginalWPaddingReadback
open CT06LiteralAbsolutePaddingHomotopy CT06LiteralGlobalPaddingHomotopy CT01LiteralRetainedW
open scoped unitInterval Manifold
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


local notation "ρ" => inwardRadius x d
private theorem rho_pos : 0 < ρ := by
  have h : (0:ℝ) < globalCollarWidth d.disk := (globalCollarTimeZero d.disk).property.2
  dsimp [inwardRadius]; linarith

private def signed (p : Dom) : ℝ :=
  (1-p.1.val)*p.2.2.val+p.1.val*min p.2.2.val (2*p.2.2.val-ρ)

private theorem signed_continuous : Continuous (signed x d) := by
  have hu : Continuous (fun p : Dom => p.1.val) := continuous_subtype_val.comp continuous_fst
  have hs : Continuous (fun p : Dom => p.2.2.val) := continuous_subtype_val.comp continuous_snd.snd
  exact ((continuous_const.sub hu).mul hs).add
    (hu.mul (hs.min ((continuous_const.mul hs).sub continuous_const)))

private theorem signed_le (p : Dom) : signed x d p ≤ p.2.2.val := by
  dsimp only [signed]
  nlinarith [mul_nonneg p.1.property.1
    (sub_nonneg.mpr (min_le_left p.2.2.val (2*p.2.2.val-ρ)))]

private def innerH (p : Dom) : T :=
  ⟨max 0 (signed x d p),le_max_left _ _,
    max_lt (lt_of_le_of_lt p.2.2.property.1 p.2.2.property.2)
      ((signed_le x d p).trans_lt p.2.2.property.2)⟩
private def outerH (t : Clock) (p : Dom) : EndTime :=
  ⟨min (2+t.val) (max 0 ((2+t.val)*(-signed x d p/ρ))),
    le_min (by change (0:ℝ) ≤ 2+t.val; linarith [t.property.1]) (le_max_left _ _)⟩

private theorem boundary_cont (b : Bool) : Continuous (originalBoundaryLabel x d b) := by
  apply continuous_induced_rng.mpr
  have h : Continuous (fun θ : UnitS3 => originalInwardCollar x d b (θ,globalCollarTimeZero d.disk)) :=
    (nativeCollarContinuous x d b).comp (continuous_id.prodMk continuous_const)
  cases b <;> exact h

private def coreH (t : Clock) (b : Bool) : C(Dom,CT05Cut x d t) := by
  have c : Continuous (fun p => innerH x d p) :=
    (continuous_const.max (signed_continuous x d)).subtype_mk _
  have h (p : Dom) : ambientCore d.disk (originalInwardCollar x d b (p.2.1,innerH x d p)) ∈ CT05Cut x d t := by
    change (0:ℝ) ≤ 2+t.val
    linarith [t.property.1]
  exact ⟨fun p => ⟨_,h p⟩,((core_continuous _).comp ((nativeCollarContinuous x d b).comp
    (continuous_snd.fst.prodMk c))).subtype_mk h⟩

private def endH (t : Clock) (b : Bool) : C(Dom,CT05Cut x d t) := by
  have c : Continuous (fun p => outerH x d t p) :=
    (continuous_const.min (continuous_const.max (continuous_const.mul
      ((signed_continuous x d).neg.div_const _)))).subtype_mk _
  have e : Continuous (ambientEnd d.disk) := continuous_quot_mk.comp continuous_inr
  have h (p : Dom) : ambientEnd d.disk (originalBoundaryLabel x d b p.2.1,outerH x d t p) ∈ CT05Cut x d t := by
    change (outerH x d t p).val ≤ 2+t.val
    exact min_le_left _ _
  exact ⟨fun p => ⟨_,h p⟩,(e.comp (((boundary_cont x d b).comp continuous_snd.fst).prodMk c)).subtype_mk h⟩

private theorem core_end_join (t : Clock) (b : Bool) (p : Dom) (hp : signed x d p = 0) :
    coreH x d t b p = endH x d t b p := by
  have hi : innerH x d p = globalCollarTimeZero d.disk := Subtype.ext (by
    change max 0 (signed x d p) = 0
    rw [hp,max_self])
  have ho : outerH x d t p = endTimeZero := Subtype.ext (by
    change min (2+t.val) (max 0 ((2+t.val)*(-signed x d p/ρ))) = 0
    simp [hp,min_eq_right (show (0:ℝ) ≤ 2+t.val by linarith [t.property.1])])
  apply Subtype.ext
  change ambientCore d.disk (originalInwardCollar x d b (p.2.1,innerH x d p)) =
    ambientEnd d.disk (originalBoundaryLabel x d b p.2.1,outerH x d t p)
  rw [hi,ho]
  cases b
  · exact core_eq_end_zero _ (innerBoundary d.disk p.2.1)
  · exact core_eq_end_zero _ (outerBoundary d.disk p.2.1)

private def negBand : Set Dom := {p | signed x d p ≤ 0}
private def boundaryTraceClock (t : Clock) (u : unitInterval) : EndTime :=
  ⟨u.val * (2+t.val), by
    change 0 ≤ u.val * (2+t.val)
    exact mul_nonneg u.property.1 (by linarith [t.property.1])⟩

private theorem boundary_scalar (t : Clock) (u : unitInterval) (θ : UnitS3) :
    outerH x d t (u,(θ,globalCollarTimeZero d.disk)) = boundaryTraceClock x d t u := by
  have R := rho_pos x d
  let p : Dom := (u,(θ,globalCollarTimeZero d.disk))
  have hs : signed x d p = -(u.val * ρ) := by
    change (1-u.val)*0+u.val*min 0 (2*0-ρ) = _
    have n : -(ρ) ≤ 0 := by linarith
    simp [min_eq_right n, mul_neg]
  have hd : -signed x d p / ρ = u.val := by
    rw [hs,neg_neg,mul_div_cancel_right₀ _ R.ne']
  have ht : (0:ℝ) ≤ 2+t.val := by linarith [t.property.1]
  apply Subtype.ext
  change min (2+t.val) (max 0 ((2+t.val)*(-signed x d p/ρ))) = u.val*(2+t.val)
  rw [hd,max_eq_right (mul_nonneg ht u.property.1),
    min_eq_right (mul_le_of_le_one_right ht u.property.2),mul_comm]

private theorem arm_boundary (t : Clock) (side : Bool) (u : unitInterval) (θ : UnitS3) :
    (actualPaddingClockHomotopy x d t side (u,(θ,globalCollarTimeZero d.disk))).val =
      ambientEnd d.disk (originalBoundaryLabel x d side θ,boundaryTraceClock x d t u) := by
  let p : Dom := (u,(θ,globalCollarTimeZero d.disk))
  have s0 : signed x d p ≤ 0 := by
    change (1-u.val)*0 + u.val*min 0 (2*0-ρ) ≤ 0
    rw [mul_zero,zero_add]
    exact mul_nonpos_of_nonneg_of_nonpos u.property.1 (min_le_left _ _)
  have h : actualPaddingClockHomotopy x d t side p = endH x d t side p := by
    classical
    change (negBand x d).piecewise (endH x d t side) (coreH x d t side) p = _
    exact piecewise_eq_of_mem (negBand x d) _ _ (show p ∈ negBand x d from s0)
  rw [h]
  change ambientEnd d.disk (originalBoundaryLabel x d side θ,outerH x d t p) = _
  rw [boundary_scalar x d t u θ]

/-- Read the actual already checked global CT05 padding homotopy, at every
homotopy parameter and at the exact original selected boundary label. -/
theorem actual_CT04_literal_padding_all_parameter_boundary_trace (t : Clock)
    (u : unitInterval) (b : AmbientBoundary d.disk) :
    let := actualAmbientTopology x d G
    ∃ h : ambientEnd d.disk (b,boundaryTraceClock x d t u) ∈
        (capAttachmentOriginalPiece x d G : Set (Ambient d.disk)),
      (actual_CT06_padded_absolute_homotopy x d G t) (u,b.val) =
        (ct01CurrentRetainedOpenChart x d G ⟨ambientEnd d.disk (b,boundaryTraceClock x d t u),h⟩).val := by
  let := actualAmbientTopology x d G
  have p : (paddedHomotopy x d t (u,b.val)).val =
      ambientEnd d.disk (b,boundaryTraceClock x d t u) := by
    have hb := b.property
    change b.val ∈ (𝓡∂ 4).boundary (GlobalBlowup d.disk) at hb
    rw [global_boundary_collar_ends d.disk] at hb
    rcases hb with ⟨θ,hθ⟩ | ⟨θ,hθ⟩
    · let lab := originalBoundaryLabel x d true θ
      have e : lab = b := Subtype.ext hθ
      rw [← e]
      have k := paddedHomotopy_O x d t (u,(θ,globalCollarTimeZero d.disk))
      change paddedHomotopy x d t (u,lab.val) =
        actualPaddingClockHomotopy x d t true (u,(θ,globalCollarTimeZero d.disk)) at k
      exact (congrArg Subtype.val k).trans (arm_boundary x d t true u θ)
    · let lab := originalBoundaryLabel x d false θ
      have e : lab = b := Subtype.ext hθ
      rw [← e]
      have k := paddedHomotopy_I x d t (u,(θ,globalCollarTimeZero d.disk))
      change paddedHomotopy x d t (u,lab.val) =
        actualPaddingClockHomotopy x d t false (u,(θ,globalCollarTimeZero d.disk)) at k
      exact (congrArg Subtype.val k).trans (arm_boundary x d t false u θ)
  let q := ct01CurrentRetainedOpenCoreInclusion x d G t (paddedHomotopy x d t (u,b.val))
  have h₀ : (paddedHomotopy x d t (u,b.val)).val ∈
      (capAttachmentOriginalPiece x d G : Set (Ambient d.disk)) := by
    change actualAttachedTime d.disk (paddedHomotopy x d t (u,b.val)).val <
      (1+capAttachmentWidth x d)+1
    have hp := (paddedHomotopy x d t (u,b.val)).property
    change actualAttachedTime d.disk (paddedHomotopy x d t (u,b.val)).val ≤ 2+t.val at hp
    linarith [t.property.2]
  refine ⟨p ▸ h₀,?_⟩
  change q.val = _
  apply congrArg (fun v => (ct01CurrentRetainedOpenChart x d G v).val)
  exact Subtype.ext p

#print axioms actual_CT04_literal_padding_all_parameter_boundary_trace
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualPaddingBoundaryTrace
