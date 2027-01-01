import P053N12RawTargetOriginalNativeDeckLaw
import P053N12RawTargetOriginalNativeTransportContinuity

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

theorem star_arrow_full (hS : S.GeometryConditions)
    (a : OriginalNativeArrow S) (x : Model 4) (hx : x ∈ a.change.source)
    (T : NativeAlternating 4 2 ASDAdjoint.AdjointModel) :
    star S a.targetChart (a.change x) (R.overlap a x T) =
      R.overlap a x (star S a.sourceChart x T) := by
  have hm : MapsTo a.change a.change.source ((originalNativeAtlas S).domain a.targetChart) :=
    fun _ hy => a.target_subset (a.change.map_source hy)
  have htarget := (star_smooth S hS a.targetChart).continuousOn.comp
    a.smooth.continuousOn hm
  have hf := htarget.clm_apply
    (overlap_action_continuous S R a (fun _ => T) continuousOn_const)
  have hsource := ((star_smooth S hS a.sourceChart).continuousOn.mono a.source_subset).clm_apply
    (continuousOn_const (c := T))
  have hg := overlap_action_continuous S R a (fun y => star S a.sourceChart y T) hsource
  have he : Set.EqOn
      (fun y => star S a.targetChart (a.change y) (R.overlap a y T))
      (fun y => R.overlap a y (star S a.sourceChart y T))
      (a.change.source ∩ originalNativeOffAxisSet S a.sourceChart) := by
    intro y hy
    exact star_arrow_offAxis S R hS a ⟨y,hy.2⟩ hy.1 T
  exact he.of_subset_closure hf hg Set.inter_subset_left
    (originalNativeOpenSource_subset_closure_offAxis S a.sourceChart
      a.change.open_source a.source_subset) hx

#print axioms star_deck_full
#print axioms star_arrow_full
end KnotHolonomy.P036OriginalNativeHodgeLaws
