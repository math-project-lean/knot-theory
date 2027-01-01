import P037IncomingNativeCapArrow
import P026GG28CapAssociatedFibre
import Mathlib.Topology.OpenPartialHomeomorph.IsImage

/-! The genuine original incoming finite-deck arrow on its full ball. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 160000
set_option maxRecDepth 8192
open Set Function Filter Topology
open scoped Topology ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingDeckArrow
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.ContractRevision20261110 SourceActualIncomingUnknotCollar001
open KnotHolonomy.ContractRevision20261110.SourceActualIncomingBallNative001 (incomingNativeBallMap)
open Geometry.GG02 Geometry.GG02.Incoming809 Geometry.GG02.NormalizedFamily809
open _root_.KnotHolonomy.ContractRevision20261117.SourceForward0306.Incoming809
open P026GG28IncomingDeck P026GG28CapAssociated
universe u
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ)
  (S : ASDSetup.Raw.{u} d.disk n x.omega) (hn : 0<n)
local instance : TopologicalSpace
    (SourceActualTwoCapGluing001.ActualTwoCapAttachment x d S.completion) :=
  Geometry.GG02.originalNativeFilledAttachmentTopology x d S.completion
variable (a : incomingCapBall) (k : ZMod n)
local notation "C" => incoming949Chart x d n S hn a
local notation "L" => actual958AmbientCLE n k

theorem maps_domain (z : E4) (hz : z∈(C).domain) : (L) z∈(C).domain := by
  change z∈(incoming863InverseChart a).source at hz
  change actual958Ambient n k z∈(incoming863InverseChart a).source
  rw [(incoming949_chart_exact a).1] at hz ⊢
  exact actual958_preserves_ball n k (⟨z,hz⟩ : incomingCapBall)

theorem domain_iff (z : E4) : (L) z∈(C).domain ↔ z∈(C).domain := by
  constructor
  · intro hz
    have h := maps_domain x d n S hn a (-k) ((L) z) hz
    have he : actual958AmbientCLE n (-k) ((L) z)=z := by
      change actual958Ambient n (-k) (actual958Ambient n k z)=z
      rw [←actual958_add_apply n hn (-k) k z,neg_add_cancel,actual958_zero_apply]
    exact he ▸ h
  · exact maps_domain x d n S hn a k z

def base : OpenPartialHomeomorph E4 E4 :=
  (L).toHomeomorph.toOpenPartialHomeomorph.restrOpen (C).domain (C).domain_open

theorem base_source : (base x d n S hn a k).source=(C).domain := by
  change univ∩(C).domain=(C).domain
  exact univ_inter _

theorem base_target : (base x d n S hn a k).target⊆(C).domain := by
  intro z hz
  have hs := (base x d n S hn a k).map_target hz
  rw [base_source] at hs
  have hp : (L).symm z∈(incomingCapBall : Set E4) := by
    rw [←(incoming949_chart_exact a).1]
    exact hs
  have hball := actual958_preserves_ball n k (⟨(L).symm z,hp⟩ : incomingCapBall)
  change z∈(incoming863InverseChart a).source
  rw [(incoming949_chart_exact a).1]
  change (L) ((L).symm z)∈(incomingCapBall : Set E4) at hball
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using hball

def arrow (β : ℝ) : P026FullBundle.Arrow x d n S hn β
    (Sum.inr (Sum.inl a)) (Sum.inr (Sum.inl a)) where
  base := base x d n S hn a k
  smooth := (L).contDiff.contDiffOn
  smooth_inverse := (L).symm.contDiff.contDiffOn
  source := (base_source x d n S hn a k) ▸ Subset.rfl
  target := base_target x d n S hn a k
  projection := by
    intro z hz
    have hs : z∈(C).domain := (base_source x d n S hn a k) ▸ hz
    have ht : (L) z∈(C).domain :=
      base_target x d n S hn a k ((base x d n S hn a k).map_source hz)
    have he : incoming863InverseChart a ((L) z)=
        (incomingAction n hn).act k (incoming863InverseChart a z) := by
      apply Subtype.ext
      change (incoming863InverseChart a ((L) z)).val=
        (L) (incoming863InverseChart a z).val
      rw [(incoming949_chart_exact a).2.2 _ ht,(incoming949_chart_exact a).2.2 _ hs]
    change Geometry.GP942.Rescue809.incomingInclusion x d S.completion
      (incomingNativeBallMap n (incoming863InverseChart a ((L) z)))=
      Geometry.GP942.Rescue809.incomingInclusion x d S.completion
        (incomingNativeBallMap n (incoming863InverseChart a z))
    rw [he,incomingAction_projection n hn]

theorem arrow_value (β : ℝ) (z : E4) :
    (arrow x d n S hn a k β).base z=(L) z := rfl

theorem arrow_derivative (β : ℝ) (z : E4) :
    fderiv ℝ (arrow x d n S hn a k β).base z=(L).toContinuousLinearMap :=
  (L).hasFDerivAt.fderiv

theorem projection_read (z : E4) (hz : z∈(C).domain) :
    (C).projection ((L) z)=(C).projection z :=
  (arrow x d n S hn a k 0).projection z ((base_source x d n S hn a k).symm ▸ hz)

theorem arrow_index (β : ℝ) (z : E4) (hz : z∈(C).domain) :
    (arrow x d n S hn a k β).incoming.index z=k := by
  apply (arrow x d n S hn a k β).incoming.index_unique z
    ((base_source x d n S hn a k).symm ▸ hz) k
  exact Filter.Eventually.of_forall (fun _=>rfl)

#print axioms arrow
#print axioms arrow_index
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P043RotationIncomingDeckArrow
