import GG40ActualOutgoingFinalP015Measure
import GG40ActualOutgoingSameNativeSeam
import P015ActualCylinders
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology MeasureTheory
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG40OutgoingAuxiliary
open KnotHolonomy.ContractRevision20261117.SourceForward0306.GG40OutgoingAuxiliary
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceCapBranchedCarrier
open SourceCapFilledChartedSpace SourceCapFilledSmoothManifold SourceOpenCollarGluing
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment
open Geometry.GG25Canonical Geometry.GG01 Geometry.GG41Original Geometry.GG41Product
open Geometry.GG41OutgoingPhysicalMeasure

/-- Raw signed outgoing coordinate, decreasing into the original cap. -/
def gg40NegativeTime (β : ℝ) : TopologicalSpace.Opens ℝ :=
  ⟨Ioo (-β) 0,isOpen_Ioo⟩

def gg40SignedClockReflect (β : ℝ) : gg40NegativeTime β ≃ₜ outgoingSmallTime β where
  toFun t := ⟨-t.val,neg_pos.mpr t.property.2,by linarith only [t.property.1]⟩
  invFun s := ⟨-s.val,neg_lt_neg s.property.2,neg_lt_zero.mpr s.property.1⟩
  left_inv t := Subtype.ext (neg_neg t.val)
  right_inv s := Subtype.ext (neg_neg s.val)
  continuous_toFun := continuous_subtype_val.neg.subtype_mk _
  continuous_invFun := continuous_subtype_val.neg.subtype_mk _

private theorem gg40SignedClockReflect_smooth (β : ℝ) :
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (gg40SignedClockReflect β) := by
  apply (ContMDiff.subtypeVal_comp_iff (outgoingSmallTime β) _).mp
  change ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (fun t : gg40NegativeTime β => -t.val)
  exact (contMDiff_subtype_val (U := gg40NegativeTime β)).neg

private theorem gg40SignedClockReflect_symm_smooth (β : ℝ) :
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (gg40SignedClockReflect β).symm := by
  apply (ContMDiff.subtypeVal_comp_iff (gg40NegativeTime β) _).mp
  change ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) ∞ (fun s : outgoingSmallTime β => -s.val)
  exact (contMDiff_subtype_val (U := outgoingSmallTime β)).neg

theorem gg40SignedClockReflect_mfderiv (β : ℝ) (t : gg40NegativeTime β) :
    mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (gg40SignedClockReflect β) t =
      -(ContinuousLinearMap.id ℝ ℝ) := by
  have h := mfderiv_comp t
    (((contMDiff_subtype_val (I := 𝓘(ℝ,ℝ)) (n := ∞)
      (U := outgoingSmallTime β)) _).mdifferentiableAt (by simp))
    (((gg40SignedClockReflect_smooth β) t).mdifferentiableAt (by simp))
  rw [GC01.openSubtype_mfderiv_identity] at h
  change mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (fun s : gg40NegativeTime β => -s.val) t =
    mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (gg40SignedClockReflect β) t at h
  have hn : (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ)
      (fun s : gg40NegativeTime β => -s.val) t : ℝ →L[ℝ] ℝ) =
      -(ContinuousLinearMap.id ℝ ℝ) := by
    change mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ)
      (-(Subtype.val : gg40NegativeTime β → ℝ)) t = _
    rw [mfderiv_neg,GC01.openSubtype_mfderiv_identity]
  exact h.symm.trans hn

universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (anchor : Circle)
  (B : GG41OriginalSelection x d n S hn anchor)

local notation "Y" => OutgoingBoundary x d n
local notation "N" => ActualOutgoingAuxiliaryNativeCap x d n hn
local notation "NegPatch" => Y × gg40NegativeTime B.gamma
local notation "R" => rightInclusion (outgoingActualNativeOverlap x d n hn)
local notation "J" => OutgoingNativeProductModel
local notation "K" => (modelWithCornersEuclideanHalfSpace 4)

local instance : MeasurableSpace Y := borel _
local instance : BorelSpace Y := ⟨rfl⟩

def actualGG40SignedToRaw (z : NegPatch) : Y × outgoingSmallTime B.gamma :=
  (z.1,gg40SignedClockReflect B.gamma z.2)

private def actualGG40RawToSigned (z : Y × outgoingSmallTime B.gamma) : NegPatch :=
  (z.1,(gg40SignedClockReflect B.gamma).symm z.2)

private theorem actualGG40SignedToRaw_smooth :
    letI := outgoingBoundaryChartedSpace x d n hn
    ContMDiff J J ∞ (actualGG40SignedToRaw x d n hn S anchor B) := by
  letI := outgoingBoundaryChartedSpace x d n hn
  exact contMDiff_fst.prodMk ((gg40SignedClockReflect_smooth B.gamma).comp contMDiff_snd)

private theorem actualGG40RawToSigned_smooth :
    letI := outgoingBoundaryChartedSpace x d n hn
    ContMDiff J J ∞ (actualGG40RawToSigned x d n hn S anchor B) := by
  letI := outgoingBoundaryChartedSpace x d n hn
  exact contMDiff_fst.prodMk ((gg40SignedClockReflect_symm_smooth B.gamma).comp contMDiff_snd)

private theorem actualGG40SignedToRaw_mfderiv (z : NegPatch) (v : GG41Product.Model) :
    letI := outgoingBoundaryChartedSpace x d n hn
    mfderiv J J (actualGG40SignedToRaw x d n hn S anchor B) z v = (v.1,-v.2) := by
  letI := outgoingBoundaryChartedSpace x d n hn
  change mfderiv J J (Prod.map (id : Y → Y) (gg40SignedClockReflect B.gamma)) z v = _
  rw [mfderiv_prodMap mdifferentiableAt_id
    (((gg40SignedClockReflect_smooth B.gamma) z.2).mdifferentiableAt (by simp))]
  change (mfderiv (modelWithCornersSelf ℝ GG41Product.BoundaryCoord)
    (modelWithCornersSelf ℝ GG41Product.BoundaryCoord) (id : Y → Y) z.1 v.1,
    mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) (gg40SignedClockReflect B.gamma) z.2 v.2) = _
  rw [mfderiv_id,gg40SignedClockReflect_mfderiv] <;> rfl

/-- The actual signed overlap map, not a new cap map or a new accepted width. -/
def actualGG40SignedNegativeCap (z : NegPatch) : CapFilledCarrier x d n :=
  outgoingAcceptedProductCap x d n B.gamma B.gamma_lt_width.le
    (actualGG40SignedToRaw x d n hn S anchor B z)

/-- Both changes of coordinates on the open NEGATIVE overlap are smooth.
Zero is inside the right chart, but not in the old cap-interior overlap. -/
def actualGG40SignedNegativeCapDiffeomorph (hS : S.GeometryConditions) :
    letI := capFilledChartedSpace x d n hn
    letI := outgoingBoundaryChartedSpace x d n hn
    Diffeomorph J K NegPatch (outgoingShiftCapOpen x d n hn B.gamma B.gamma_lt_width.le 0) ∞ := by
  letI := capFilledChartedSpace x d n hn
  letI := outgoingBoundaryChartedSpace x d n hn
  let refl : Diffeomorph J J NegPatch (Y × outgoingSmallTime B.gamma) ∞ :=
    { toEquiv := ((Homeomorph.refl Y).prodCongr (gg40SignedClockReflect B.gamma)).toEquiv
      contMDiff_toFun := actualGG40SignedToRaw_smooth x d n hn S anchor B
      contMDiff_invFun := actualGG40RawToSigned_smooth x d n hn S anchor B }
  exact refl.trans (sameOutgoingAcceptedDiffeomorph x d n S hn anchor B hS)

theorem actualGG40SignedNegativeCapDiffeomorph_value (hS : S.GeometryConditions) (z : NegPatch) :
    letI := capFilledChartedSpace x d n hn
    letI := outgoingBoundaryChartedSpace x d n hn
    (actualGG40SignedNegativeCapDiffeomorph x d n hn S anchor B hS z).val =
      actualGG40SignedNegativeCap x d n hn S anchor B z := rfl

theorem actualGG40SignedNegativeCap_eq_gluedPoint (z : NegPatch) :
    actualOutgoingNativeClosedCoreMap x d n hn
      (actualGG40SignedNegativeCap x d n hn S anchor B z) =
    R (z.1,⟨z.2.val,(neg_le_neg B.gamma_lt_width.le).trans_lt z.2.property.1⟩) := by
  let p := actualGG40SignedToRaw x d n hn S anchor B z
  unfold actualGG40SignedNegativeCap
  rw [actualGG40P015Accepted_eq_cp004b x d n B.gamma B.gamma_lt_width.le hn p]
  have e := actualGG40ClosedCore_on_negative_window x d n B.gamma B.gamma_lt_width.le hn p
  refine e.trans ?_
  apply congrArg R
  exact Prod.ext rfl (Subtype.ext (neg_neg z.2.val))

/-- The fixed original B.g pulled across the literal signed overlap agrees
with the same full-cylindrical metric in both slots. -/
theorem actualGG40SignedNegativeCap_metric (hS : S.GeometryConditions)
    (z : NegPatch) (v w : GG41Product.Model) :
    letI := capFilledChartedSpace x d n hn
    letI := outgoingBoundaryChartedSpace x d n hn
    B.g (actualGG40SignedNegativeCap x d n hn S anchor B z)
      (mfderiv J K (actualGG40SignedNegativeCap x d n hn S anchor B) z v)
      (mfderiv J K (actualGG40SignedNegativeCap x d n hn S anchor B) z w) =
      outgoingBoundaryMetric x d n hn B.g z.1 v.1 w.1 + v.2*w.2 := by
  letI := capFilledChartedSpace x d n hn
  letI := outgoingBoundaryChartedSpace x d n hn
  let p := actualGG40SignedToRaw x d n hn S anchor B z
  let F := outgoingAcceptedProductCap x d n B.gamma B.gamma_lt_width.le
  have hF : MDifferentiableAt J K F p :=
    ((sameOutgoingAcceptedProductCap_smooth x d n S hn anchor B hS) p).mdifferentiableAt (by simp)
  have hr : MDifferentiableAt J J (actualGG40SignedToRaw x d n hn S anchor B) z :=
    ((actualGG40SignedToRaw_smooth x d n hn S anchor B) z).mdifferentiableAt (by simp)
  have chain (a : GG41Product.Model) :
      mfderiv J K (actualGG40SignedNegativeCap x d n hn S anchor B) z a =
        mfderiv J K F p (a.1,-a.2) := by
    have hc := mfderiv_comp z hF hr
    change (mfderiv J K (actualGG40SignedNegativeCap x d n hn S anchor B) z :
      GG41Product.Model →L[ℝ] E4) =
      (mfderiv J K F p).comp (mfderiv J J (actualGG40SignedToRaw x d n hn S anchor B) z) at hc
    have ha := congrArg (fun A : GG41Product.Model →L[ℝ] E4 => A a) hc
    change mfderiv J K (actualGG40SignedNegativeCap x d n hn S anchor B) z a =
      mfderiv J K F p (mfderiv J J (actualGG40SignedToRaw x d n hn S anchor B) z a) at ha
    rw [actualGG40SignedToRaw_mfderiv] at ha
    exact ha
  rw [chain v,chain w]
  have h := sameOutgoingAccepted_metric_both_slots x d n S hn anchor B hS
    p (v.1,-v.2) (w.1,-w.2)
  simpa only [F,p,actualGG40SignedNegativeCap,actualGG40SignedToRaw,neg_mul_neg] using h

/-- This open signed ray gives all physical outward times and enough of
the cap side for their exact same-B overlap. Its width is not a fresh choice. -/
def gg40SignedTailTime (β : ℝ) : TopologicalSpace.Opens ℝ :=
  ⟨Ioi (-β),isOpen_Ioi⟩

local notation "SignedTail" => Y × gg40SignedTailTime B.gamma

private def signedTailToReal (q : SignedTail) : Y × ℝ := (q.1,q.2.val)

private theorem signedTailToReal_isOpenEmbedding :
    IsOpenEmbedding (signedTailToReal x d n hn S anchor B) :=
  IsOpenEmbedding.id.prodMap (gg40SignedTailTime B.gamma).isOpen.isOpenEmbedding_subtypeVal

private def signedTailIntoOld (q : SignedTail) : OriginalOutgoingNativeTail x d n :=
  (q.1,⟨q.2.val,(neg_le_neg B.gamma_lt_width.le).trans_lt q.2.property⟩)

def actualGG40SignedTailPosting (q : SignedTail) : N :=
  R (signedTailIntoOld x d n hn S anchor B q)

theorem actualGG40SignedTailPosting_isOpenEmbedding :
    IsOpenEmbedding (actualGG40SignedTailPosting x d n hn S anchor B) := by
  apply (rightInclusion_isOpenEmbedding (outgoingActualNativeOverlap x d n hn)).comp
  apply IsOpenEmbedding.of_comp (signedTailIntoOld x d n hn S anchor B)
    (IsOpenEmbedding.id.prodMap (outwardClockDomain x d).isOpen.isOpenEmbedding_subtypeVal)
  exact signedTailToReal_isOpenEmbedding x d n hn S anchor B

/-- The old cap INTERIOR and the shorter right chart cover the entire same
quotient, including all cap points deeper than the accepted width. -/
theorem actualGG40SignedTailPosting_cover :
    range (leftInclusion (outgoingActualNativeOverlap x d n hn)) ∪
      range (actualGG40SignedTailPosting x d n hn S anchor B) = univ := by
  ext p
  constructor
  · intro _
    exact mem_univ p
  · intro _
    obtain ⟨q,rfl⟩ := collarQuotient_surjective (outgoingActualNativeOverlap x d n hn) p
    rcases q with a | t
    · exact Or.inl ⟨a,rfl⟩
    · by_cases h : -B.gamma < t.2.val
      · exact Or.inr ⟨(t.1,⟨t.2.val,h⟩),rfl⟩
      · have hneg : t.2.val < 0 := (le_of_not_gt h).trans_lt (neg_lt_zero.mpr B.gamma_pos)
        have hmem : t ∈ range (outgoingActualNativeTailLeg x d n) := by
          rw [outgoingActualNativeTailLeg_range]
          exact hneg
        obtain ⟨v,hv⟩ := hmem
        exact Or.inl ⟨outgoingOriginalBoundaryToNativeCap x d n hn v,
          (outgoingActualNative_left_right_iff x d n hn _ _).mpr ⟨v,rfl,hv⟩⟩

/-- An actual overlap always has t<0. In particular no smooth transition to
an old cap half-space chart is asked for at the new point t=0. -/
theorem actualGG40SignedTailPosting_overlap_negative
    (q : SignedTail) (a : nativeAuxCapInterior x d n)
    (h : leftInclusion (outgoingActualNativeOverlap x d n hn) a =
      actualGG40SignedTailPosting x d n hn S anchor B q) :
    q.2.val < 0 := by
  obtain ⟨v,_,hv⟩ := (outgoingActualNative_left_right_iff x d n hn a
    (signedTailIntoOld x d n hn S anchor B q)).mp h
  have ht := congrArg (fun z : OriginalOutgoingNativeTail x d n => z.2.val) hv
  change -v.2.val = q.2.val at ht
  rw [← ht]
  exact neg_lt_zero.mpr v.2.property.1

/-- The overlap relation reads the literal signed diffeomorphism above, not
merely a point of equal physical projection. -/
theorem actualGG40SignedTailPosting_overlap_exact
    (q : SignedTail) (a : nativeAuxCapInterior x d n)
    (h : leftInclusion (outgoingActualNativeOverlap x d n hn) a =
      actualGG40SignedTailPosting x d n hn S anchor B q) :
    let hneg := actualGG40SignedTailPosting_overlap_negative x d n hn S anchor B q a h
    actualGG40SignedNegativeCap x d n hn S anchor B
      (q.1,⟨q.2.val,q.2.property,hneg⟩) = a.val := by
  dsimp only
  let hneg := actualGG40SignedTailPosting_overlap_negative x d n hn S anchor B q a h
  let p : NegPatch := (q.1,⟨q.2.val,q.2.property,hneg⟩)
  have hp := actualGG40SignedNegativeCap_eq_gluedPoint x d n hn S anchor B p
  apply (actualOutgoingNativeClosedCoreMap_isClosedEmbedding x d n hn).injective
  apply hp.trans
  classical
  have ha : actualOutgoingNativeClosedCoreMap x d n hn a.val =
      leftInclusion (outgoingActualNativeOverlap x d n hn) a := by
    unfold actualOutgoingNativeClosedCoreMap
    rw [dif_pos a.property] <;> rfl
  exact h.symm.trans ha.symm

private theorem signedTail_nonempty : Nonempty SignedTail := by
  obtain ⟨p⟩ := actualOriginalBoundaryCylinder_nonempty x d n
  exact ⟨(p.1,⟨0,neg_lt_zero.mpr B.gamma_pos⟩)⟩

private def signedTailPostedHomeomorph : OpenPartialHomeomorph SignedTail N := by
  letI := signedTail_nonempty x d n hn S anchor B
  exact (actualGG40SignedTailPosting_isOpenEmbedding x d n hn S anchor B).toOpenPartialHomeomorph
    (actualGG40SignedTailPosting x d n hn S anchor B)

private def signedTailRealHomeomorph : OpenPartialHomeomorph SignedTail (Y × ℝ) := by
  letI := signedTail_nonempty x d n hn S anchor B
  exact (signedTailToReal_isOpenEmbedding x d n hn S anchor B).toOpenPartialHomeomorph
    (signedTailToReal x d n hn S anchor B)

/-- The old right posting followed by one literal finite original boundary
chart and its signed time, with no translation (therefore zero is literal). -/
def actualGG40NativeSeamChart (i : OutgoingChartIndex x d n hn) :
    OpenPartialHomeomorph N GG41Product.Model :=
  (signedTailPostedHomeomorph x d n hn S anchor B).symm.trans
    ((signedTailRealHomeomorph x d n hn S anchor B).trans (B.outgoing.tail i 0 (-B.gamma)))

theorem actualGG40NativeSeamChart_on_posting
    (i : OutgoingChartIndex x d n hn) (q : SignedTail)
    (hy : q.1 ∈ (B.outgoing.boundaryChart i).source) :
    actualGG40SignedTailPosting x d n hn S anchor B q ∈
        (actualGG40NativeSeamChart x d n hn S anchor B i).source ∧
      actualGG40NativeSeamChart x d n hn S anchor B i
        (actualGG40SignedTailPosting x d n hn S anchor B q) =
        (B.outgoing.boundaryChart i q.1,q.2.val) := by
  letI := signedTail_nonempty x d n hn S anchor B
  let e := signedTailPostedHomeomorph x d n hn S anchor B
  let j := signedTailRealHomeomorph x d n hn S anchor B
  let c := B.outgoing.tail i 0 (-B.gamma)
  have hinv : e.symm (actualGG40SignedTailPosting x d n hn S anchor B q) = q :=
    e.left_inv (by change q ∈ (univ : Set SignedTail); trivial)
  constructor
  · change actualGG40SignedTailPosting x d n hn S anchor B q ∈ (e.symm.trans (j.trans c)).source
    rw [OpenPartialHomeomorph.trans_source]
    constructor
    · change actualGG40SignedTailPosting x d n hn S anchor B q ∈ e.symm.source
      rw [OpenPartialHomeomorph.symm_source]
      exact e.map_source (by change q ∈ (univ : Set SignedTail); trivial)
    · change e.symm (actualGG40SignedTailPosting x d n hn S anchor B q) ∈ (j.trans c).source
      rw [hinv,OpenPartialHomeomorph.trans_source]
      constructor
      · change q ∈ (univ : Set SignedTail)
        exact mem_univ q
      · change (q.1,q.2.val) ∈ c.source
        exact ⟨hy,q.2.property⟩
  · change c (j (e.symm (actualGG40SignedTailPosting x d n hn S anchor B q))) = _
    rw [hinv]
    change (B.outgoing.boundaryChart i q.1,q.2.val+0) = _
    rw [add_zero]

private theorem actualGG40NativeSeamChart_target_le (i : OutgoingChartIndex x d n hn) :
    (actualGG40NativeSeamChart x d n hn S anchor B i).target ⊆
      (B.outgoing.tail i 0 (-B.gamma)).target := by
  let e := signedTailPostedHomeomorph x d n hn S anchor B
  let j := signedTailRealHomeomorph x d n hn S anchor B
  let c := B.outgoing.tail i 0 (-B.gamma)
  let f := e.symm.trans (j.trans c)
  intro p hp
  have hp' : p ∈ f.target := hp
  have hs := f.map_target hp'
  change f.symm p ∈ (e.symm.trans (j.trans c)).source at hs
  rw [OpenPartialHomeomorph.trans_source] at hs
  have h' : e.symm (f.symm p) ∈ (j.trans c).source := hs.2
  rw [OpenPartialHomeomorph.trans_source] at h'
  have ht : j (e.symm (f.symm p)) ∈ c.source := h'.2
  have hF : f (f.symm p) ∈ c.target := c.map_source ht
  exact f.right_inv hp' ▸ hF

theorem actualGG40NativeSeamChart_metric_smooth (i : OutgoingChartIndex x d n hn) :
    ContDiffOn ℝ ∞ (B.outgoing.metric i) (actualGG40NativeSeamChart x d n hn S anchor B i).target :=
  (B.outgoing.metric_smooth_in_tail i 0 (-B.gamma)).mono
    (actualGG40NativeSeamChart_target_le x d n hn S anchor B i)

/-- Every actual zero seam point has an OPEN two-sided product metric chart.
Its local coefficient laws are from the very same B, including both slots. -/
theorem actualGG40EveryNativeZero_has_smooth_product_chart (y : Y) :
    ∃ i : OutgoingChartIndex x d n hn,
      actualOutgoingNativeBoundaryZero x d n hn y ∈
        (actualGG40NativeSeamChart x d n hn S anchor B i).source ∧
      actualGG40NativeSeamChart x d n hn S anchor B i
        (actualOutgoingNativeBoundaryZero x d n hn y) = (B.outgoing.boundaryChart i y,0) ∧
      ContDiffOn ℝ ∞ (B.outgoing.metric i) (actualGG40NativeSeamChart x d n hn S anchor B i).target := by
  obtain ⟨i,hi⟩ := B.outgoing.cover y
  let q : SignedTail := (y,⟨0,neg_lt_zero.mpr B.gamma_pos⟩)
  have hz : actualGG40SignedTailPosting x d n hn S anchor B q =
      actualOutgoingNativeBoundaryZero x d n hn y := rfl
  obtain ⟨hs,he⟩ := actualGG40NativeSeamChart_on_posting x d n hn S anchor B i q hi
  rw [hz] at hs he
  exact ⟨i,hs,he,actualGG40NativeSeamChart_metric_smooth x d n hn S anchor B i⟩

#print axioms actualGG40SignedNegativeCapDiffeomorph
#print axioms actualGG40SignedNegativeCap_eq_gluedPoint
#print axioms actualGG40SignedNegativeCap_metric
#print axioms actualGG40SignedTailPosting_cover
#print axioms actualGG40SignedTailPosting_overlap_exact
#print axioms actualGG40EveryNativeZero_has_smooth_product_chart
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG40OutgoingAuxiliary
