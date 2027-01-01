import KnotHolonomy.ContractRevision20261109.SourceSphereBoundaryUniformTube

/-!
The generated actual full-time sphere ribbon is a genuine partial
diffeomorphism on one common product tube around the original knot. Its
axis is the same normalized cap flow, including negative time, and its
positive half is exactly the old intrinsic surface collar.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Function Manifold Filter Topology
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261109.SourceSphereBoundaryTube
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapIntrinsicCollar
open SourceActualSphereBoundaryExtension SourceSphereBoundaryRibbon
open SourceSphereBoundaryLocalTube SourceSphereBoundaryUniformTube

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem boundaryRibbonTubeDomain_smooth :
    ContMDiffOn SphereBoundaryRibbonModel (𝓡 3) ∞
      (sphereBoundaryRibbon x d) (boundaryRibbonTubeDomain x d) := by
  intro q hq
  obtain ⟨e,he,heq⟩ := boundaryRibbonTubeDomain_local x d q hq
  have hg : sphereBoundaryRibbon x d=ᶠ[𝓝 q] e :=
    Filter.mem_of_superset (e.open_source.mem_nhds he) (fun _ hr=>heq hr)
  exact ((e.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds he)).congr_of_eventuallyEq hg).contMDiffWithinAt

theorem boundaryRibbonTubeDomain_openMap :
    IsOpenMap ((boundaryRibbonTubeDomain x d).domRestrict (sphereBoundaryRibbon x d)) := by
  have hAll : IsLocalDiffeomorphOn SphereBoundaryRibbonModel (𝓡 3) ∞
      (sphereBoundaryRibbon x d) (boundaryRibbonTubeDomain x d) :=
    fun q=>boundaryRibbonTubeDomain_local x d q.val q.property
  apply IsOpenMap.of_nhds_le
  intro p
  have hs := (boundaryRibbonTubeDomain_isOpen x d).isOpenEmbedding_subtypeVal.map_nhds_eq p
  have ht := hAll.isLocalHomeomorphOn.map_nhds_eq p.property
  change 𝓝 (sphereBoundaryRibbon x d p.val)≤
    Filter.map ((sphereBoundaryRibbon x d) ∘ Subtype.val) (𝓝 p)
  rw [←Filter.map_map,hs,ht]

def boundarySphereTubeHomeomorph : OpenPartialHomeomorph SphereBoundaryRibbonSource S3 := by
  letI : Nonempty SphereBoundaryRibbonSource := ⟨((1,0),0)⟩
  exact OpenPartialHomeomorph.ofContinuousOpenRestrict
    ((boundaryRibbonTubeDomain_injective x d).toPartialEquiv
      (sphereBoundaryRibbon x d) (boundaryRibbonTubeDomain x d))
    (boundaryRibbonTubeDomain_smooth x d).continuousOn
    (boundaryRibbonTubeDomain_openMap x d) (boundaryRibbonTubeDomain_isOpen x d)

@[simp] theorem boundarySphereTubeHomeomorph_apply (q : SphereBoundaryRibbonSource) :
    boundarySphereTubeHomeomorph x d q=sphereBoundaryRibbon x d q := rfl

@[simp] theorem boundarySphereTubeHomeomorph_source :
    (boundarySphereTubeHomeomorph x d).source=boundaryRibbonTubeDomain x d := rfl

theorem boundarySphereTubeHomeomorph_inverse_smooth :
    ContMDiffOn (𝓡 3) SphereBoundaryRibbonModel ∞ (boundarySphereTubeHomeomorph x d).symm
      (boundarySphereTubeHomeomorph x d).target := by
  intro y hy
  let H := boundarySphereTubeHomeomorph x d
  have hx : H.symm y∈boundaryRibbonTubeDomain x d := H.map_target hy
  let h := boundaryRibbonTubeDomain_local x d (H.symm y) hx
  have hT : sphereBoundaryRibbon x d (H.symm y)=y := H.right_inv hy
  have hInv : ContMDiffAt (𝓡 3) SphereBoundaryRibbonModel ∞ h.localInverse y :=
    (congrArg (fun p : S3=>ContMDiffAt (𝓡 3) SphereBoundaryRibbonModel ∞ h.localInverse p) hT).mp
      h.contMDiffAt_localInverse
  have hHcont : ContinuousAt H.symm y :=
    H.continuousOn_symm.continuousAt (H.open_target.mem_nhds hy)
  have hNear : ∀ᶠ z in 𝓝 y,H.symm z∈h.localInverse.target :=
    hHcont.preimage_mem_nhds (h.localInverse.open_target.mem_nhds h.localInverse_mem_target)
  have hTarget : ∀ᶠ z in 𝓝 y,z∈H.target := H.open_target.mem_nhds hy
  have heq : H.symm=ᶠ[𝓝 y] h.localInverse := by
    filter_upwards [hNear,hTarget] with z hz ht
    have hzT : sphereBoundaryRibbon x d (H.symm z)=z := H.right_inv ht
    have hl := h.localInverse_left_inv hz
    rw [hzT] at hl
    exact hl.symm
  exact (hInv.congr_of_eventuallyEq heq).contMDiffWithinAt

def boundarySphereTube :
    PartialDiffeomorph SphereBoundaryRibbonModel (𝓡 3) SphereBoundaryRibbonSource S3 ∞ := {
  toPartialEquiv := (boundarySphereTubeHomeomorph x d).toPartialEquiv
  open_source := (boundarySphereTubeHomeomorph x d).open_source
  open_target := (boundarySphereTubeHomeomorph x d).open_target
  contMDiffOn_toFun := boundaryRibbonTubeDomain_smooth x d
  contMDiffOn_invFun := boundarySphereTubeHomeomorph_inverse_smooth x d }

@[simp] theorem boundarySphereTube_apply (q : SphereBoundaryRibbonSource) :
    boundarySphereTube x d q=sphereBoundaryRibbon x d q := rfl

@[simp] theorem boundarySphereTube_source :
    (boundarySphereTube x d).source=boundaryRibbonTubeDomain x d := rfl

theorem boundarySphereTube_axis (k : Circle) (t : ℝ) :
    boundarySphereTube x d ((k,t),0)=sphereBoundaryExtension x d (k,t) :=
  sphereBoundaryRibbon_zero x d (k,t)

theorem boundarySphereTube_zero (k : Circle) :
    boundarySphereTube x d ((k,0),0)=d.representative k := by
  rw [boundarySphereTube_axis,sphereBoundaryExtension_zero]

theorem boundarySphereTube_positive (q : CapCollarSource x d) :
    boundarySphereTube x d ((q.1,q.2.val),0)=
      sourceCapSphereEmbedding x d (capCollarParameter x d q) := by
  rw [boundarySphereTube_axis,sphereBoundaryExtension_positive]

theorem boundarySphereTube_knot_subset_target :
    range d.representative⊆(boundarySphereTube x d).target := by
  rintro y ⟨k,rfl⟩
  rw [←boundarySphereTube_zero x d k]
  exact (boundarySphereTube x d).map_source (boundaryRibbonTubeDomain_zero x d k)

#print axioms boundarySphereTube
#print axioms boundarySphereTube_positive
#print axioms boundarySphereTube_knot_subset_target
end KnotHolonomy.ContractRevision20261109.SourceSphereBoundaryTube
