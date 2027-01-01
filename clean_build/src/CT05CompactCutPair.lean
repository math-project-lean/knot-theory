import CT05RescaledPairClock
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT05CompactCutPair
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualIncomingAttachment001
open SourceActualTwoCapGluing001 SourceOpenCollarGluing SourceTruncatedCollarGluing
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open GP031045V2 GP031053 CT01CurrentActualAmbientOpenCover CT01CurrentLiteralQuotientCompactSeam
open CT01CurrentAmbientRetainedOpenSDR CT01CurrentAmbientOverlapInclusionsV4
open CT01CurrentFixedClockSeamHomeomorph CT01CurrentLiteralAmbientOverlapV2 CT05RescaledPairClock
attribute [local instance] quotientTopology

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "Clock" => capAttachmentTimeOpen x d
local notation "M" => capAttachmentOriginalPiece x d G
local notation "U" => ↥(ambientRetainedOpen x d G)
local notation "V" => ambientCapsOpen x d G
private abbrev chart := ct01CurrentRetainedOpenChart x d G
local notation "Ov" => actualTwoCapOverlap x d G

abbrev CT05Cut (t : Clock) := originalClosedTruncation x d (2+t.val)
abbrev lbs := UnitS3 ⊕ UnitS3
def clockPost (a : lbs) (s : Clock) : U :=
  (chart x d G) (actualTwoCapOriginalPoint x d G (Sum.map (fun θ => (θ,s)) (fun θ => (θ,s)) a))

def cutPairHomotopy (t : Clock) : C(unitInterval × U,U) := by
  let D := actualRetainedPairClockMap x d t
  have hin (p : unitInterval × U) : D (((chart x d G).symm p.2).val,p.1) ∈ (M : Set (Ambient d.disk)) :=
    (actualCT05RetainedPairClock x d G t).1 _ _ ((chart x d G).symm p.2).property
  exact (⟨(chart x d G),(chart x d G).continuous⟩ : C(M,U)).comp
    ⟨fun p => ⟨D (((chart x d G).symm p.2).val,p.1),hin p⟩,
      (D.continuous.comp ((continuous_subtype_val.comp ((chart x d G).symm.continuous.comp continuous_snd)).prodMk
        continuous_fst)).subtype_mk _⟩

private def nextAmbientClock (t s : Clock) (u : unitInterval) : EndTime :=
  clipCTClockAtSelectedCommonClock (2+t.val) (by linarith [t.property.1]) u
    ⟨2+s.val,by change (0:ℝ) ≤ 2+s.val; linarith [s.property.1]⟩

private def movedClock (t s : Clock) (u : unitInterval) : Clock := by
  have h := retained_clock_rescale_exact (2+t.val) (by linarith [t.property.1])
    ⟨2+s.val,by change (0:ℝ) ≤ 2+s.val; linarith [s.property.1]⟩ u
  have hpos : 2 < (nextAmbientClock x d t s u).val := h.1 (by linarith [s.property.1])
  have hs : 2+s.val < (1+capAttachmentWidth x d)+1 := by linarith [s.property.2]
  have ht : 2+t.val < (1+capAttachmentWidth x d)+1 := by linarith [t.property.2]
  have hbound : (nextAmbientClock x d t s u).val < (1+capAttachmentWidth x d)+1 := by
    change (1-u.val)*(2+s.val)+u.val*min ((2+t.val)*(2+s.val)/2) (2+t.val) < _
    have hu := u.property
    have hm := (min_le_right ((2+t.val)*(2+s.val)/2) (2+t.val)).trans_lt ht
    by_cases hz : u.val = 0
    · simpa [hz] using hs
    · nlinarith [mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hs.le),
        mul_pos (lt_of_le_of_ne hu.1 (Ne.symm hz)) (sub_pos.mpr hm)]
  exact ⟨(nextAmbientClock x d t s u).val-2, by change 0 < _ ∧ _ < _; constructor <;> linarith⟩

private theorem endpoint_movedClock (t s : Clock) : movedClock x d t s 1 = t := by
  apply Subtype.ext
  have h := retained_clock_rescale_exact (2+t.val) (by linarith [t.property.1])
    ⟨2+s.val,by change (0:ℝ) ≤ 2+s.val; linarith [s.property.1]⟩ 1
  change (nextAmbientClock x d t s 1).val-2 = t.val
  have hm : (nextAmbientClock x d t s 1).val = 2+t.val := h.2.2.2.2 (by linarith [s.property.1]) rfl
  linarith

private theorem clockPost_mem (a : lbs) (s : Clock) : (clockPost x d G a s).val ∈ V := by
  let q : actualTwoCapParameters x d := Sum.map (fun θ => (θ,s)) (fun θ => (θ,s)) a
  refine ⟨actualTwoCapPoint x d q,?_⟩
  exact (left_right_eq_iff Ov _ _).mpr
    ⟨actualTwoCapOverlap_source x d G ▸ mem_range_self q,actualTwoCapOverlap_on x d G q⟩

private theorem clockPost_surj (p : U) (hp : p.val ∈ V) :
    ∃ (a : lbs) (s : Clock), clockPost x d G a s = p := by
  let B := ct01_current_actual_ambient_overlap_homeomorph x d G
  let z : ↥(V ∩ ambientRetainedOpen x d G) := ⟨p.val, hp, p.property⟩
  let q := B.symm z
  have hf : leftInclusion Ov (actualTwoCapPoint x d q) = p.val :=
    (ct01_current_actual_ambient_overlap_homeomorph_readback x d G q).symm.trans
      (congrArg Subtype.val (B.apply_symm_apply z))
  have hr := (left_right_eq_iff Ov _ _).mpr
    ⟨actualTwoCapOverlap_source x d G ▸ mem_range_self q,actualTwoCapOverlap_on x d G q⟩
  have h := hr.symm.trans hf
  have he : (chart x d G) (actualTwoCapOriginalPoint x d G q) = p := Subtype.ext h
  cases hq : q with
  | inl b => exact ⟨.inl b.1,b.2,by rw [hq] at he; exact he⟩
  | inr b => exact ⟨.inr b.1,b.2,by rw [hq] at he; exact he⟩

theorem actualCT05ClockedOverlapTracks (t s : Clock) (a : lbs) (u : unitInterval) :
    cutPairHomotopy x d G t (u,clockPost x d G a s) =
      clockPost x d G a (movedClock x d t s u) := by
  let q : actualTwoCapParameters x d := Sum.map (fun θ => (θ,s)) (fun θ => (θ,s)) a
  change (chart x d G) ⟨actualRetainedPairClockMap x d t (((chart x d G).symm ((chart x d G) (actualTwoCapOriginalPoint x d G q))).val,u),_⟩ = _
  simp only [Homeomorph.symm_apply_apply]
  apply congrArg (chart x d G)
  apply Subtype.ext
  have ht : (⟨2+(movedClock x d t s u).val, by
      change (0:ℝ) ≤ 2+(movedClock x d t s u).val
      linarith [(movedClock x d t s u).property.1]⟩ : EndTime) = nextAmbientClock x d t s u := by
    apply Subtype.ext
    change 2+((nextAmbientClock x d t s u).val-2) = _
    ring
  cases a with
  | inl θ =>
    change ambientEnd d.disk (outerBoundary d.disk θ,nextAmbientClock x d t s u) =
      ambientEnd d.disk (outerBoundary d.disk θ,⟨2+(movedClock x d t s u).val,_⟩)
    rw [ht]
  | inr θ =>
    change ambientEnd d.disk (innerBoundary d.disk θ,nextAmbientClock x d t s u) =
      ambientEnd d.disk (innerBoundary d.disk θ,⟨2+(movedClock x d t s u).val,_⟩)
    rw [ht]

private abbrev cutIncl (t : Clock) := ct01CurrentRetainedOpenCoreInclusion x d G t
private abbrev postedSeam (t : Clock) := range (fun a : lbs =>
  (ct01_actual_compact_seam_homeomorph x d G t a).val)
def cutSeam (t : Clock) : Set (CT05Cut x d t) :=
  {w | (cutIncl x d G t w).val ∈ postedSeam x d G t}

private theorem same_post (t : Clock) (a : lbs) :
    (clockPost x d G a t).val = (ct01_actual_compact_seam_homeomorph x d G t a).val := by
  have h := (ct01_current_ambient_compact_inclusions_original_posts x d G t a).2
  have hh := (ct01_current_ambient_compact_inclusions_readback x d G t
    (ct01_actual_compact_seam_homeomorph x d G t a)).2
  exact h.symm.trans hh

private theorem cutIncl_eq_chart (t : Clock) (w : CT05Cut x d t) :
    ∃ hw : w.val ∈ (M : Set (Ambient d.disk)), cutIncl x d G t w = (chart x d G) ⟨w.val,hw⟩ := by
  have h : actualAttachedTime d.disk w.val ≤ 2+t.val := w.property
  have ht : 2+t.val < (1+capAttachmentWidth x d)+1 := by linarith [t.property.2]
  exact ⟨h.trans_lt ht,rfl⟩

theorem actualCT05SameClockCompactCutPair (t : Clock) :
    let j := cutIncl x d G t
    let A := cutSeam x d G t
    let B : Set U := {p | p.val ∈ V}
    ∃ (r : C(U,CT05Cut x d t)) (H : C(unitInterval × U,U))
      (J : C(unitInterval × CT05Cut x d t,CT05Cut x d t)),
      MapsTo j A B ∧ MapsTo r B A ∧
      (∀ p, H (0,p) = p) ∧ (∀ p, H (1,p) = j (r p)) ∧
      (∀ u, MapsTo (fun p => H (u,p)) B B) ∧
      (∀ p, J (0,p) = p) ∧ (∀ p, J (1,p) = r (j p)) ∧
      (∀ u w, w ∈ A → J (u,w) = w) := by
  dsimp only
  let j := cutIncl x d G t
  let D := actualRetainedPairClockMap x d t
  let H := cutPairHomotopy x d G t
  have phys := actualCT05RetainedPairClock x d G t
  let r : C(U,CT05Cut x d t) := ⟨fun p => ⟨D (((chart x d G).symm p).val,1),phys.2.2.2.2.1 _⟩,
    (D.continuous.comp ((continuous_subtype_val.comp (chart x d G).symm.continuous).prodMk continuous_const)).subtype_mk _⟩
  let J : C(unitInterval × CT05Cut x d t,CT05Cut x d t) :=
    ⟨fun p => ⟨D (p.2.val,p.1),phys.2.2.1 _ _ p.2.property⟩,
      (D.continuous.comp ((continuous_subtype_val.comp continuous_snd).prodMk continuous_fst)).subtype_mk _⟩
  have h1 (p : U) : H (1,p) = j (r p) := by
    obtain ⟨hw,hh⟩ := cutIncl_eq_chart x d G t (r p)
    rw [hh]
    rfl
  refine ⟨r,H,J,?_,?_,?_,h1,?_,?_,?_,?_⟩
  · rintro w ⟨a,ha⟩
    change (j w).val ∈ V
    change (ct01_actual_compact_seam_homeomorph x d G t a).val = (j w).val at ha
    rw [← ha,← same_post x d G t a]
    exact clockPost_mem x d G a t
  · intro p hp
    obtain ⟨a,s,hs⟩ := clockPost_surj x d G p hp
    change (j (r p)).val ∈ postedSeam x d G t
    rw [← h1,← hs,actualCT05ClockedOverlapTracks,endpoint_movedClock]
    exact ⟨a,(same_post x d G t a).symm⟩
  · intro p
    change (chart x d G) ⟨D (((chart x d G).symm p).val,0),_⟩ = p
    exact (congrArg (chart x d G) (Subtype.ext (phys.2.2.2.2.2.2 _))).trans ((chart x d G).apply_symm_apply p)
  · intro u p hp
    obtain ⟨a,s,hs⟩ := clockPost_surj x d G p hp
    change (H (u,p)).val ∈ V
    rw [← hs,actualCT05ClockedOverlapTracks]
    exact clockPost_mem x d G _ _
  · intro w
    exact Subtype.ext (phys.2.2.2.2.2.2 _)
  · intro w
    obtain ⟨hw,hh⟩ := cutIncl_eq_chart x d G t w
    change J (1,w) = r (j w)
    rw [hh]
    apply Subtype.ext
    change D (w.val,1) = D (((chart x d G).symm ((chart x d G) ⟨w.val,hw⟩)).val,1)
    rw [(chart x d G).symm_apply_apply]
  · intro u w hw
    apply Subtype.ext
    apply phys.2.2.2.1
    obtain ⟨a,ha⟩ := hw
    obtain ⟨hh,he⟩ := cutIncl_eq_chart x d G t w
    have heq : j w = clockPost x d G a t := Subtype.ext (ha.symm.trans (same_post x d G t a).symm)
    rw [he] at heq
    have Hpt := congrArg (chart x d G).symm heq
    simp only [clockPost, Homeomorph.symm_apply_apply] at Hpt
    have hval := congrArg Subtype.val Hpt
    rw [hval]
    cases a <;> rfl

#print axioms actualCT05ClockedOverlapTracks
#print axioms actualCT05SameClockCompactCutPair
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT05CompactCutPair
