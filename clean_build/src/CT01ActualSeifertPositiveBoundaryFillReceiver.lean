import CT01OriginalSeifertTrimPush
import CT01OriginalSeifertIntegralBoundarySaturation
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
open Set CategoryTheory Manifold
open scoped unitInterval ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualSeifertPositiveBoundaryFillReceiver
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open KnotHolonomy.ContractRevision20261026.NativeActualSourceAnnulusPrism
open SourceEndpointContracts SourceActualCapAttachment SourceActualSeifertCap
open SourceActualCapIntrinsicCollar SourceActualCapBoundaryParameter SourceActualCapBoundaryTube
open GP031045V2 GP031047 GP031048 GP031049 GP031050 GP031053 GP031055 GP031058
open CT01OutgoingSameSeamSupportedChain CT01OriginalRetainedSignedSuppliers CT01OriginalClockPrismLocalization
open CT01OriginalSeifertTrimPush CT01OriginalSeifertIntegralBoundarySaturation
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "F" => (sourceCapSurface x).core.carrier
local notation "O" => outgoingParameterOpen x d
local notation "T" => capAttachmentTimeOpen x d
local notation "B" => unitInterval × Circle

def actualFullSeifertBoundary : C(Circle,F) := by
  let k : C(Circle,CapCollarSource x d) :=
    ⟨fun θ => (θ,⟨0,le_rfl,(capCollarWidth_pos x d).le⟩),continuous_id.prodMk continuous_const⟩
  exact ⟨fun θ => sourceCapBoundaryMap x d θ,by
    have h : (fun θ => sourceCapBoundaryMap x d θ) = (fun θ => capCollarParameter x d (k θ)) := by
      funext θ
      exact (capCollarParameter_zero x d θ).symm
    rw [h]
    exact (capCollarParameter_smooth x d).continuous.comp k.continuous⟩

private theorem seamAtClock (t : T) (ht : t.val < capCollarWidth x d) (θ : Circle) :
    (outgoingSeam x d G t θ).val =
      capCollarParameter x d (θ,⟨t.val,t.property.1.le,ht.le⟩) := by
  apply (sourceCap x d).map.isEmbedding.injective
  have h := capCollarParameter_value x d (θ,⟨t.val,t.property.1.le,ht.le⟩)
  change _ = (capBoundaryTube x d) ((θ,0),t.val) at h
  rw [h,capBoundaryTube_axis_value]
  exact congrArg Subtype.val (GP031058.physicalOutgoingOverlapParam_point x d G (θ,t))

private def nativeBoundaryToSmallSeam (t : T) (ht : t.val < capCollarWidth x d) : C(B,F) := by
  let v : unitInterval → CapCollarTime x d := fun u =>
    ⟨u.val*t.val,mul_nonneg u.property.1 t.property.1.le,
      (mul_le_of_le_one_left t.property.1.le u.property.2).trans ht.le⟩
  have cv : Continuous v := (continuous_subtype_val.mul continuous_const).subtype_mk _
  exact ⟨fun p => capCollarParameter x d (p.2,v p.1),
    (capCollarParameter_smooth x d).continuous.comp (continuous_snd.prodMk (cv.comp continuous_fst))⟩

private theorem boundary_zero (t : T) (ht : t.val < capCollarWidth x d) :
    (nativeBoundaryToSmallSeam x d t ht).comp (prismEnd 0) = actualFullSeifertBoundary x d := by
  apply ContinuousMap.ext
  intro θ
  change capCollarParameter x d (θ,⟨0*t.val,mul_nonneg (show (0:ℝ) ≤ 0 from le_rfl) t.property.1.le,
      (mul_le_of_le_one_left t.property.1.le (show (0:ℝ) ≤ 1 by norm_num)).trans ht.le⟩) =
    sourceCapBoundaryMap x d θ
  have h : (⟨0*t.val,mul_nonneg (show (0:ℝ) ≤ 0 from le_rfl) t.property.1.le,
      (mul_le_of_le_one_left t.property.1.le (show (0:ℝ) ≤ 1 by norm_num)).trans ht.le⟩ : CapCollarTime x d) =
      ⟨0,le_rfl,(capCollarWidth_pos x d).le⟩ := Subtype.ext (zero_mul _)
  rw [h,capCollarParameter_zero]

private theorem boundary_one (t : T) (ht : t.val < capCollarWidth x d) :
    (nativeBoundaryToSmallSeam x d t ht).comp (prismEnd 1) =
      (subtypeInclusion (O : Set F)).comp (outgoingSeam x d G t) := by
  apply ContinuousMap.ext
  intro θ
  change capCollarParameter x d (θ,⟨1*t.val,mul_nonneg (show (0:ℝ) ≤ 1 by norm_num) t.property.1.le,
      (mul_le_of_le_one_left t.property.1.le (show (1:ℝ) ≤ 1 by norm_num)).trans ht.le⟩) =
    (outgoingSeam x d G t θ).val
  rw [seamAtClock x d G t ht]
  congr 1
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    exact one_mul _

private theorem push_comp {U V W : Type} [TopologicalSpace U] [TopologicalSpace V] [TopologicalSpace W]
    (f : C(U,V)) (g : C(V,W)) (n : ℕ) (z : (chains U).X n) :
    (push (g.comp f)).f n z = (push g).f n ((push f).f n z) :=
  ConcreteCategory.congr_hom
    (congrArg (fun k => k.f n) (integralFunctor.map_comp (TopCat.ofHom f) (TopCat.ofHom g))) z

private theorem bd_push {U V : Type} [TopologicalSpace U] [TopologicalSpace V]
    (f : C(U,V)) (z : (chains U).X 2) :
    (chains V).d 2 1 ((push f).f 2 z) = (push f).f 1 ((chains U).d 2 1 z) :=
  ConcreteCategory.congr_hom ((push f).comm 2 1) z

/-- Reduces exact outgoing trim filling to a single finite calculation in
the same compact Seifert surface: a nonzero multiple of its native
boundary loop must bound there. The coefficient, collar, and trim
transitions are all integral and don't use completed Σ positivity. -/
theorem actual_positive_outgoing_trim_fill_of_full_boundary_multiple
    (t : T) (ht : t.val < capCollarWidth x d)
    (m : ℕ) (hm : 0 < m) (U : (chains F).X 2)
    (hU : (chains F).d 2 1 U =
      m • (push (actualFullSeifertBoundary x d)).f 1 originalPositiveCircleChain) :
    ∃ O1 : (chains O).X 2,
      (chains O).d 2 1 O1 = (push (outgoingSeam x d G t)).f 1 originalPositiveCircleChain := by
  let b := originalPositiveCircleChain
  let j := actualFullSeifertBoundary x d
  let k := subtypeInclusion (O : Set F)
  let e := outgoingSeam x d G t
  let H := nativeBoundaryToSmallSeam x d t ht
  have hb := originalPositiveCircleChain_cycle
  have cycle : (chains F).d 1 0 ((push j).f 1 b) = 0 := by
    have h := ConcreteCategory.congr_hom ((push j).comm 1 0) b
    change (chains F).d 1 0 ((push j).f 1 b) = ((push j).f 0).hom ((chains Circle).d 1 0 originalPositiveCircleChain) at h
    rw [hb,map_zero] at h
    exact h
  obtain ⟨S,hS⟩ := actualSeifertIntegralBoundarySaturated x ((push j).f 1 b) cycle m hm U hU
  obtain ⟨P,hP⟩ := original_product_integral_prism_exists b hb
  let W := (push H).f 2 P
  have hW : (chains F).d 2 1 W = (push (k.comp e)).f 1 b - (push j).f 1 b := by
    change (chains F).d 2 1 ((push H).f 2 P) = _
    rw [bd_push,hP]
    change ((push H).f 1).hom _ = _
    rw [map_sub]
    change (push H).f 1 ((push (prismEnd 1)).f 1 b) -
      (push H).f 1 ((push (prismEnd 0)).f 1 b) = _
    rw [←push_comp,←push_comp,boundary_one,boundary_zero]
  let c := t.val/2
  have hc0 : 0 < c := div_pos t.property.1 (by norm_num)
  have hc : c < capCollarWidth x d := by dsimp [c]; linarith [t.property.1]
  let r := actualSeifertFullToTrim x d c hc hc0
  have hfix : r.comp (k.comp e) = e := by
    apply ContinuousMap.ext
    intro θ
    apply Subtype.ext
    change (r (e θ).val).val = (e θ).val
    change (r (outgoingSeam x d G t θ).val).val = (outgoingSeam x d G t θ).val
    rw [seamAtClock x d G t ht]
    apply actualSeifertFullToTrim_fixes_clock x d c hc hc0
    · dsimp [c]
      linarith [t.property.1]
    · exact ht
  refine ⟨(push r).f 2 (S+W),?_⟩
  rw [bd_push]
  have hSW : (chains F).d 2 1 (S+W) = (push (k.comp e)).f 1 b := by
    change ((chains F).d 2 1).hom (S+W) = _
    rw [map_add]
    change (chains F).d 2 1 S + (chains F).d 2 1 W = _
    rw [hS,hW]
    abel
  rw [hSW,←push_comp,hfix]

#print axioms actual_positive_outgoing_trim_fill_of_full_boundary_multiple
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualSeifertPositiveBoundaryFillReceiver
