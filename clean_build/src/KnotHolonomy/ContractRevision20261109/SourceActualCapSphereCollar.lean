import KnotHolonomy.ContractRevision20261109.SourceActualCapSphereRegularity

/-!
The actual smooth ambient collar of the entire unit sphere, generated from
the same cap-tangent field.  The in-ball half is exactly nonnegative time.
Preservation and straightening of the cap divisor is a further obligation.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Function Manifold Filter Topology Metric
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapSphereCollar
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry
open SeifertRadialPushIn (ballDefiner)
open SourceEndpointContracts SourceActualCapSphereCoordinates SourceActualCapSphereRegularity

local instance : Fact (Module.finrank ℝ E4 = 3+1) := ⟨by
  simp [E4,KnotHolonomy.Unknotting.SphereChart.E4]⟩

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem capSphereTimeMap_isLocalDiffeomorphOn :
    IsLocalDiffeomorphOn SphereTimeModel 𝓘(ℝ,E4) ∞
      (capSphereTimeMap x d) (capSphereTimeDomain x d) :=
  fun p => capSphereTimeMap_isLocalDiffeomorphAt x d p.val p.property

theorem capSphereTimeMap_isOpenMap_restrict :
    IsOpenMap ((capSphereTimeDomain x d).domRestrict (capSphereTimeMap x d)) := by
  apply IsOpenMap.of_nhds_le
  intro p
  have hs := (capSphereTimeDomain_isOpen x d).isOpenEmbedding_subtypeVal.map_nhds_eq p
  have ht := (capSphereTimeMap_isLocalDiffeomorphOn x d).isLocalHomeomorphOn.map_nhds_eq p.property
  change 𝓝 (capSphereTimeMap x d p.val) ≤
    Filter.map ((capSphereTimeMap x d) ∘ Subtype.val) (𝓝 p)
  rw [←Filter.map_map,hs,ht]

def capSphereCollarHomeomorph : OpenPartialHomeomorph (S3 × ℝ) E4 := by
  letI : Nonempty (S3 × ℝ) := ⟨(d.representative 1,0)⟩
  exact OpenPartialHomeomorph.ofContinuousOpenRestrict
    ((capSphereTimeMap_injOn x d).toPartialEquiv (capSphereTimeMap x d) (capSphereTimeDomain x d))
    (capSphereTimeMap_contMDiff x d).continuous.continuousOn
    (capSphereTimeMap_isOpenMap_restrict x d) (capSphereTimeDomain_isOpen x d)

@[simp] theorem capSphereCollarHomeomorph_apply (p : S3 × ℝ) :
    capSphereCollarHomeomorph x d p=capSphereTimeMap x d p := rfl
@[simp] theorem capSphereCollarHomeomorph_source :
    (capSphereCollarHomeomorph x d).source=capSphereTimeDomain x d := rfl
@[simp] theorem capSphereCollarHomeomorph_target :
    (capSphereCollarHomeomorph x d).target=
      capSphereTimeMap x d '' capSphereTimeDomain x d := rfl

theorem capSphereCollarHomeomorph_inverse_smooth :
    ContMDiffOn 𝓘(ℝ,E4) SphereTimeModel ∞ (capSphereCollarHomeomorph x d).symm
      (capSphereCollarHomeomorph x d).target := by
  intro y hy
  let H := capSphereCollarHomeomorph x d
  have hx : H.symm y∈capSphereTimeDomain x d := H.map_target hy
  let h := capSphereTimeMap_isLocalDiffeomorphAt x d (H.symm y) hx
  have hT : capSphereTimeMap x d (H.symm y)=y := H.right_inv hy
  have hInv : ContMDiffAt 𝓘(ℝ,E4) SphereTimeModel ∞ h.localInverse y := by
    exact (congrArg (fun p : E4 => ContMDiffAt 𝓘(ℝ,E4) SphereTimeModel ∞ h.localInverse p) hT).mp
      h.contMDiffAt_localInverse
  have hHcont : ContinuousAt H.symm y :=
    H.continuousOn_symm.continuousAt (H.open_target.mem_nhds hy)
  have hNear : ∀ᶠ z in 𝓝 y, H.symm z∈h.localInverse.target :=
    hHcont.preimage_mem_nhds (h.localInverse.open_target.mem_nhds h.localInverse_mem_target)
  have hTarget : ∀ᶠ z in 𝓝 y, z∈H.target := H.open_target.mem_nhds hy
  have heq : H.symm=ᶠ[𝓝 y] h.localInverse := by
    filter_upwards [hNear,hTarget] with z hz ht
    have hzT : capSphereTimeMap x d (H.symm z)=z := H.right_inv ht
    have hl := h.localInverse_left_inv hz
    rw [hzT] at hl
    exact hl.symm
  exact (hInv.congr_of_eventuallyEq heq).contMDiffWithinAt

def capSphereCollar : PartialDiffeomorph SphereTimeModel 𝓘(ℝ,E4) (S3 × ℝ) E4 ∞ :=
  { toPartialEquiv := (capSphereCollarHomeomorph x d).toPartialEquiv
    open_source := (capSphereCollarHomeomorph x d).open_source
    open_target := (capSphereCollarHomeomorph x d).open_target
    contMDiffOn_toFun := (capSphereTimeMap_contMDiff x d).contMDiffOn
    contMDiffOn_invFun := capSphereCollarHomeomorph_inverse_smooth x d }

@[simp] theorem capSphereCollar_apply (p : S3 × ℝ) :
    capSphereCollar x d p=capSphereTimeMap x d p := rfl
@[simp] theorem capSphereCollar_source :
    (capSphereCollar x d).source=capSphereTimeDomain x d := rfl
@[simp] theorem capSphereCollar_target :
    (capSphereCollar x d).target=capSphereTimeMap x d '' capSphereTimeDomain x d := rfl

theorem capSphereCollar_sphere_subset_target :
    sphere (0 : E4) 1 ⊆ (capSphereCollar x d).target := by
  intro y hy
  refine ⟨(⟨y,hy⟩,0),?_,?_⟩
  · exact ⟨neg_neg_of_pos (actualCapSphereFlowData x d).width_pos,
      (actualCapSphereFlowData x d).width_pos⟩
  · exact (actualCapSphereFlowData x d).zero y

theorem capSphereCollar_inverse_time (y : E4) (hy : y∈(capSphereCollar x d).target) :
    ((capSphereCollar x d).symm y).2=ballDefiner y := by
  have h := capSphereTimeMap_time x d ((capSphereCollar x d).symm y)
    ((capSphereCollar x d).map_target hy)
  have hi : capSphereTimeMap x d ((capSphereCollar x d).symm y)=y :=
    (capSphereCollar x d).right_inv hy
  rw [hi] at h
  exact h.symm

theorem capSphereCollar_inverse_base (y : E4) (hy : y∈(capSphereCollar x d).target) :
    (((capSphereCollar x d).symm y).1 : E4)=capFlow x d y (-ballDefiner y) := by
  have h := capSphereReturn_after_time x d ((capSphereCollar x d).symm y)
    ((capSphereCollar x d).map_target hy)
  have hi : capSphereTimeMap x d ((capSphereCollar x d).symm y)=y :=
    (capSphereCollar x d).right_inv hy
  rw [hi] at h
  exact (congrArg (fun z : E4 × ℝ => z.1) h).symm

theorem capSphereCollar_ball_readback (p : S3 × ℝ) (hp : p∈(capSphereCollar x d).source) :
    capSphereCollar x d p∈closedBall (0 : E4) 1 ↔ 0≤p.2 :=
  capSphereTimeMap_closedBall_iff x d p hp

theorem capSphereCollar_boundary_readback (p : S3 × ℝ) (hp : p∈(capSphereCollar x d).source) :
    capSphereCollar x d p∈sphere (0 : E4) 1 ↔ p.2=0 :=
  capSphereTimeMap_boundary_iff x d p hp

#print axioms capSphereCollar
#print axioms capSphereCollar_sphere_subset_target
#print axioms capSphereCollar_inverse_time
end KnotHolonomy.ContractRevision20261109.SourceActualCapSphereCollar
