import Retained809ProjectorV4
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology
open scoped Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06.Rescue809
open KnotHolonomy.FullContracts20261013 FloerObjects ASDGeometry ASDAdjoint
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts SourceUnknotNormalCoordinates
open KnotHolonomy.ContractRevision20261110 SourceActualCapAttachment SourceActualTwoCapGluing001 SourceActualIncomingAttachment001 SourceActualIncomingUnknotCollar001 SourceOpenCollarGluing
open GG01 GG25Canonical GP01 GG13 GG17 GG13CoverNative

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Completion.Geometry d.disk) (n : ℕ) (hn : 0<n)
open SourceNativeDiskRadial SourceNativeProductAngleCover SourceNativeDiskFibers
include hn in
theorem retained949_normalPower_onto : Surjective (coverMap n) := by
  intro b
  obtain ⟨w,hw⟩ := positiveNativeUniformizing_onto n hn (normalInclusion b)
  have e := congrArg normalProjection hw
  rw [normalProjection_normalUniformizingCoordinates,original_normalProjection_inclusion] at e
  exact ⟨_,e⟩
include hn in
theorem retained949_normalPower_open : IsOpenMap (coverMap n) := by
  intro U hU
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨v,hv,rfl⟩
  by_cases hz : v=0
  · subst v
    have zero : coverMap n 0 = 0 := by simp [coverMap]
    rw [zero]
    obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hv)
    apply Filter.mem_of_superset (Metric.ball_mem_nhds 0 hr)
    intro y hy
    obtain ⟨w,hw⟩ := retained949_normalPower_onto n hn y
    refine ⟨w,hsub ?_,hw⟩
    simpa only [Metric.mem_ball,dist_zero_right,←hw,coverMap_norm] using hy
  · let R := ‖v‖+1
    have hR : ‖v‖ < R := by dsimp [R]; linarith
    let p : puncturedNativeDisk R := ⟨v,hz,hR⟩
    let V := (fun q : puncturedNativeDisk R => q.val) ⁻¹' U
    have hV : IsOpen V := hU.preimage continuous_subtype_val
    have him := (nativeDiskCover_isCoveringMap n hn R).isOpenMap _ hV
    have dom : IsOpen (puncturedNativeDisk R : Set E2) :=
      (isOpen_ne.preimage (f:=id) continuous_id).inter (continuous_norm.isOpen_preimage _ isOpen_Iio)
    have him' := dom.isOpenMap_subtype_val _ him
    apply Filter.mem_of_superset (him'.mem_nhds ?_) ?_
    · exact ⟨_,⟨p,hv,rfl⟩,rfl⟩
    · rintro _ ⟨_,⟨q,hq,rfl⟩,rfl⟩; exact ⟨q.val,hq,rfl⟩
#print axioms retained949_normalPower_open
theorem retained949_uniformizing_open (n:ℕ) (hn:0<n) : IsOpenMap (normalUniformizingCoordinates n) := by
 let e:=originalSplitE4.toHomeomorph
 let f:=Prod.map (id:axisPlane→axisPlane) (coverMap n)
 have H:normalUniformizingCoordinates n=e ∘ f ∘ e.symm:=by
  funext z
  obtain ⟨t,rfl⟩:=e.surjective z
  simp only [Function.comp_apply,e.symm_apply_apply]
  exact join_cov t
 rw [H]
 exact e.isOpenMap.comp (((IsOpenMap.id).prodMap (retained949_normalPower_open n hn)).comp e.symm.isOpenMap)
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG06.Rescue809
