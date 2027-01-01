import P053N12RawTargetOriginalNativeHodgeLaws

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 250000
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators Matrix
namespace KnotHolonomy.P036OriginalNativeHodgeLaws
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.P002I02
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.P036OriginalNativePhysicalCore
open KnotHolonomy.P036OriginalNativeHodgeOperator
open KnotHolonomy.P036OriginalNativeHodgeInvolution
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)
variable (R : NativeAlternatingTensorData (originalNativeAtlas S) (OriginalNativeColour S)
  (originalNativeAdjoint S) 2)

theorem deck_eq_on_domain (i : OriginalNativeChart S)
    (g : ZMod (originalNativeOrder S i)) (x y : Model 4)
    (hx : x ∈ (originalNativeAtlas S).domain i)
    (hy : y ∈ (originalNativeAtlas S).domain i) :
    R.deck i g x = R.deck i g y := by
  apply ContinuousLinearMap.ext
  intro T
  apply ContinuousAlternatingMap.ext
  intro v
  have hx' := R.deck_apply i g x hx T v
  have hy' := R.deck_apply i g y hy T v
  exact hx'.trans hy'.symm

theorem star_deck_full (hS : S.GeometryConditions)
    (i : OriginalNativeChart S) (g : ZMod (originalNativeOrder S i))
    (x : Model 4) (hx : x ∈ (originalNativeAtlas S).domain i)
    (T : NativeAlternating 4 2 ASDAdjoint.AdjointModel) :
    star S i (originalNativeDeck S i g x) (R.deck i g x T) =
      R.deck i g x (star S i x T) := by
  have hs := (star_smooth S hS i).continuousOn
  have hd : ContinuousOn (originalNativeDeck S i g) ((originalNativeAtlas S).domain i) :=
    (originalNativeDeck S i g).continuous.continuousOn
  have hm : MapsTo (originalNativeDeck S i g) ((originalNativeAtlas S).domain i)
      ((originalNativeAtlas S).domain i) := by
    intro y hy
    exact (originalNativeAtlas S).deck_mem i g y hy
  have hf := (hs.comp hd hm).clm_apply
    (continuousOn_const (s := (originalNativeAtlas S).domain i) (c := R.deck i g x T))
  have hg := (R.deck i g x).continuous.comp_continuousOn
    (hs.clm_apply (continuousOn_const (c := T)))
  apply eqOn_of_nativeOffAxis S i
    (fun y => star S i (originalNativeDeck S i g y) (R.deck i g x T))
    (fun y => R.deck i g x (star S i y T)) hf hg _ hx
  intro z
  rw [deck_eq_on_domain S R i g x z.val hx z.property.1]
  exact star_deck_offAxis S R hS i g z T


#print axioms star_deck_full
end KnotHolonomy.P036OriginalNativeHodgeLaws
