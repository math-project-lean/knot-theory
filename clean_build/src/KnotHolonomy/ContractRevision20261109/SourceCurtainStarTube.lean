import KnotHolonomy.ContractRevision20261109.SourceCurtainStarRibbonDomain

/-!
The actual original interior ribbon has one genuine open smooth tube whose
source is closed under normal contraction. It contains precisely its proved
source parameters; every original interior zero point is included. A later
actual ambient collar shift can carry this open target over the original
boundary without replacing the original cap or its native smooth atlas.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Function Manifold Filter Topology
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261109.SourceCurtainStarTube
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry
open SurfaceLocalGeometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts SourceActualCapBoundaryParameter
open SourceActualCurtainNormalRibbon SourceCurtainInteriorRibbon SourceCurtainStarRibbonDomain

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem curtainRibbonStarDomain_openMap :
    IsOpenMap ((curtainRibbonStarDomain x d).domRestrict (curtainNormalRibbon x d)) := by
  have hAll : IsLocalDiffeomorphOn CurtainRibbonModel (𝓡 3) ∞
      (curtainNormalRibbon x d) (curtainRibbonStarDomain x d) :=
    fun q=>(curtainRibbonStarDomain_subset x d q.property).1
  apply IsOpenMap.of_nhds_le
  intro p
  have hs := (curtainRibbonStarDomain_isOpen x d).isOpenEmbedding_subtypeVal.map_nhds_eq p
  have ht := hAll.isLocalHomeomorphOn.map_nhds_eq p.property
  change 𝓝 (curtainNormalRibbon x d p.val)≤
    Filter.map ((curtainNormalRibbon x d) ∘ Subtype.val) (𝓝 p)
  rw [←Filter.map_map,hs,ht]

def curtainStarHomeomorph : OpenPartialHomeomorph (CapSurface x × ℝ) S3 := by
  letI : Nonempty (CapSurface x × ℝ) := ⟨(sourceCapBoundaryMap x d 1,0)⟩
  exact OpenPartialHomeomorph.ofContinuousOpenRestrict
    ((curtainRibbonStarDomain_injective x d).toPartialEquiv
      (curtainNormalRibbon x d) (curtainRibbonStarDomain x d))
    (curtainNormalRibbon_smooth x d).continuous.continuousOn
    (curtainRibbonStarDomain_openMap x d) (curtainRibbonStarDomain_isOpen x d)

@[simp] theorem curtainStarHomeomorph_apply (q : CapSurface x × ℝ) :
    curtainStarHomeomorph x d q=curtainNormalRibbon x d q := rfl

@[simp] theorem curtainStarHomeomorph_source :
    (curtainStarHomeomorph x d).source=curtainRibbonStarDomain x d := rfl

@[simp] theorem curtainStarHomeomorph_target :
    (curtainStarHomeomorph x d).target=curtainNormalRibbon x d '' curtainRibbonStarDomain x d := rfl

theorem curtainStarHomeomorph_inverse_smooth :
    ContMDiffOn (𝓡 3) CurtainRibbonModel ∞ (curtainStarHomeomorph x d).symm
      (curtainStarHomeomorph x d).target := by
  intro y hy
  let H := curtainStarHomeomorph x d
  have hx : H.symm y∈curtainRibbonStarDomain x d := H.map_target hy
  let h := (curtainRibbonStarDomain_subset x d hx).1
  have hT : curtainNormalRibbon x d (H.symm y)=y := H.right_inv hy
  have hInv : ContMDiffAt (𝓡 3) CurtainRibbonModel ∞ h.localInverse y :=
    (congrArg (fun p : S3=>ContMDiffAt (𝓡 3) CurtainRibbonModel ∞ h.localInverse p) hT).mp
      h.contMDiffAt_localInverse
  have hHcont : ContinuousAt H.symm y :=
    H.continuousOn_symm.continuousAt (H.open_target.mem_nhds hy)
  have hNear : ∀ᶠ z in 𝓝 y,H.symm z∈h.localInverse.target :=
    hHcont.preimage_mem_nhds (h.localInverse.open_target.mem_nhds h.localInverse_mem_target)
  have hTarget : ∀ᶠ z in 𝓝 y,z∈H.target := H.open_target.mem_nhds hy
  have heq : H.symm=ᶠ[𝓝 y] h.localInverse := by
    filter_upwards [hNear,hTarget] with z hz ht
    have hzT : curtainNormalRibbon x d (H.symm z)=z := H.right_inv ht
    have hl := h.localInverse_left_inv hz
    rw [hzT] at hl
    exact hl.symm
  exact (hInv.congr_of_eventuallyEq heq).contMDiffWithinAt

def curtainStarTube : PartialDiffeomorph CurtainRibbonModel (𝓡 3) (CapSurface x × ℝ) S3 ∞ := {
  toPartialEquiv := (curtainStarHomeomorph x d).toPartialEquiv
  open_source := (curtainStarHomeomorph x d).open_source
  open_target := (curtainStarHomeomorph x d).open_target
  contMDiffOn_toFun := (curtainNormalRibbon_smooth x d).contMDiffOn
  contMDiffOn_invFun := curtainStarHomeomorph_inverse_smooth x d }

@[simp] theorem curtainStarTube_apply (q : CapSurface x × ℝ) :
    curtainStarTube x d q=curtainNormalRibbon x d q := rfl

@[simp] theorem curtainStarTube_source :
    (curtainStarTube x d).source=curtainRibbonStarDomain x d := rfl

theorem curtainStarTube_zero_value (p : CapSurface x) :
    curtainStarTube x d (p,0)=sourceCapSphereEmbedding x d p :=
  curtainNormalRibbon_zero x d p

theorem curtainStarTube_interior_surface_target (p : CapSurface x)
    (hp : boundaryModel.IsInteriorPoint p) :
    sourceCapSphereEmbedding x d p∈(curtainStarTube x d).target := by
  rw [←curtainStarTube_zero_value x d p]
  exact (curtainStarTube x d).map_source (curtainRibbonStarDomain_zero x d p hp)

theorem curtainStarTube_inverse_zero (p : CapSurface x) (hp : boundaryModel.IsInteriorPoint p) :
    (curtainStarTube x d).symm (sourceCapSphereEmbedding x d p)=(p,0) := by
  rw [←curtainStarTube_zero_value x d p]
  exact (curtainStarTube x d).left_inv (curtainRibbonStarDomain_zero x d p hp)

theorem curtainStarTube_source_contract (q : CapSurface x × ℝ)
    (hq : q∈(curtainStarTube x d).source) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
    (q.1,(1-s)*q.2)∈(curtainStarTube x d).source :=
  curtainRibbonStarDomain_contraction x d q hq s hs

#print axioms curtainStarTube
#print axioms curtainStarTube_interior_surface_target
#print axioms curtainStarTube_source_contract
end KnotHolonomy.ContractRevision20261109.SourceCurtainStarTube
