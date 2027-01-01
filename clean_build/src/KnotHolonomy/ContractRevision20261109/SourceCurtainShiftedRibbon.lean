import KnotHolonomy.ContractRevision20261109.SourceCurtainTrimmedBase
import KnotHolonomy.ContractRevision20261109.SourceSphereBoundaryShift

/-!
A genuine open sphere ribbon contains the WHOLE original SOURCE surface.
Its map is the literal original interior ribbon followed by the already
constructed compact-supported sphere homeomorphism. The preimage of every
original surface point lies in the generated trimmed base. This is auxiliary
topology only and does not change the original cap or its native smooth atlas.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Function Manifold Filter Topology
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261109.SourceCurtainShiftedRibbon
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry
open SurfaceLocalGeometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapBoundaryParameter SourceActualCapIntrinsicCollar
open SourceActualCurtainNormalRibbon SourceActualCurtainRibbonInjectivity
open SourceCurtainInteriorRibbon SourceCurtainStarRibbonDomain SourceCurtainStarTube SourceCurtainTrimmedBase
open SourceSphereBoundarySurfacePair SourceActualSphereBoundaryExtension SourceSphereBoundaryShift

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def sphereSurfaceCoordinates : CapSurface x≃ₜrange (sourceCapSphereEmbedding x d) :=
  (sourceCapSphereEmbedding x d).isEmbedding.toHomeomorph

def shiftedOriginalParameter (p : CapSurface x) : CapSurface x :=
  (sphereSurfaceCoordinates x d).symm
    ⟨(sphereBoundaryShift x d).symm (sourceCapSphereEmbedding x d p),
      sphereBoundaryShift_symm_surface x d _ (mem_range_self p)⟩

theorem shiftedOriginalParameter_continuous : Continuous (shiftedOriginalParameter x d) :=
  (sphereSurfaceCoordinates x d).symm.continuous.comp
    (((sphereBoundaryShift x d).symm.continuous.comp
      (sourceCapSphereEmbedding x d).contMDiff.continuous).subtype_mk _)

theorem shiftedOriginalParameter_value (p : CapSurface x) :
    sourceCapSphereEmbedding x d (shiftedOriginalParameter x d p)=
      (sphereBoundaryShift x d).symm (sourceCapSphereEmbedding x d p) :=
  congrArg Subtype.val ((sphereSurfaceCoordinates x d).apply_symm_apply
    ⟨(sphereBoundaryShift x d).symm (sourceCapSphereEmbedding x d p),
      sphereBoundaryShift_symm_surface x d _ (mem_range_self p)⟩)

theorem shiftedOriginalParameter_shift_value (p : CapSurface x) :
    sphereBoundaryShift x d (sourceCapSphereEmbedding x d (shiftedOriginalParameter x d p))=
      sourceCapSphereEmbedding x d p := by
  rw [shiftedOriginalParameter_value,(sphereBoundaryShift x d).apply_symm_apply]

theorem curtainTrimTime_lt_shift_threshold : curtainTrimTime x d<sphereBoundaryShiftRadius x d/4 := by
  unfold curtainTrimTime sphereBoundaryShiftRadius
  linarith [boundarySurfacePairWidth_pos x d]

theorem shiftedOriginalParameter_mem_trim (p : CapSurface x) :
    shiftedOriginalParameter x d p∈CurtainTrimBase x d := by
  rintro ⟨q,hq,he⟩
  change q.2.val≤curtainTrimTime x d at hq
  have hrt := sphereBoundaryShiftRadius_pos x d
  have hth := curtainTrimTime_lt_shift_threshold x d
  have htime : q.2.val∈Icc (-sphereBoundaryShiftRadius x d) (sphereBoundaryShiftRadius x d) := by
    constructor <;> linarith [q.2.property.1]
  have hF : sphereBoundaryShift x d (sphereBoundaryExtension x d (q.1,q.2.val))∈
      range (sourceCapSphereEmbedding x d) := by
    rw [sphereBoundaryExtension_positive,he,shiftedOriginalParameter_shift_value]
    exact mem_range_self p
  have h := (sphereBoundaryShift_axis_surface_iff x d q.1 q.2.val htime).mp hF
  linarith

theorem curtainTrimRibbonDomain_openMap :
    IsOpenMap ((curtainTrimRibbonDomain x d).domRestrict (curtainNormalRibbon x d)) := by
  have hAll : IsLocalDiffeomorphOn CurtainRibbonModel (𝓡 3) ∞
      (curtainNormalRibbon x d) (curtainTrimRibbonDomain x d) :=
    fun q=>(curtainRibbonStarDomain_subset x d
      (curtainTrimRibbonDomain_subset_star x d q.property)).1
  apply IsOpenMap.of_nhds_le
  intro p
  have hs := (curtainTrimRibbonDomain_isOpen x d).isOpenEmbedding_subtypeVal.map_nhds_eq p
  have ht := hAll.isLocalHomeomorphOn.map_nhds_eq p.property
  change 𝓝 (curtainNormalRibbon x d p.val)≤
    Filter.map ((curtainNormalRibbon x d) ∘ Subtype.val) (𝓝 p)
  rw [←Filter.map_map,hs,ht]

def trimmedRibbonHomeomorph : OpenPartialHomeomorph (CapSurface x × ℝ) S3 := by
  letI : Nonempty (CapSurface x × ℝ) := ⟨(sourceCapBoundaryMap x d 1,0)⟩
  exact OpenPartialHomeomorph.ofContinuousOpenRestrict
    (((curtainRibbonStarDomain_injective x d).mono
      (curtainTrimRibbonDomain_subset_star x d)).toPartialEquiv
      (curtainNormalRibbon x d) (curtainTrimRibbonDomain x d))
    (curtainNormalRibbon_smooth x d).continuous.continuousOn
    (curtainTrimRibbonDomain_openMap x d) (curtainTrimRibbonDomain_isOpen x d)

def shiftedRibbonHomeomorph : OpenPartialHomeomorph (CapSurface x × ℝ) S3 :=
  (trimmedRibbonHomeomorph x d).transHomeomorph (sphereBoundaryShift x d)

@[simp] theorem shiftedRibbonHomeomorph_apply (q : CapSurface x × ℝ) :
    shiftedRibbonHomeomorph x d q=sphereBoundaryShift x d (curtainNormalRibbon x d q) := rfl

@[simp] theorem shiftedRibbonHomeomorph_source :
    (shiftedRibbonHomeomorph x d).source=curtainTrimRibbonDomain x d := rfl

theorem shiftedRibbonHomeomorph_zero (p : CapSurface x) :
    shiftedRibbonHomeomorph x d (p,0)=sphereBoundaryShift x d (sourceCapSphereEmbedding x d p) := by
  rw [shiftedRibbonHomeomorph_apply,curtainNormalRibbon_zero]

theorem shiftedRibbonHomeomorph_original_parameter (p : CapSurface x) :
    shiftedRibbonHomeomorph x d (shiftedOriginalParameter x d p,0)=sourceCapSphereEmbedding x d p := by
  rw [shiftedRibbonHomeomorph_zero,shiftedOriginalParameter_shift_value]

theorem shiftedRibbonHomeomorph_contains_original_surface :
    range (sourceCapSphereEmbedding x d)⊆(shiftedRibbonHomeomorph x d).target := by
  rintro _ ⟨p,rfl⟩
  rw [←shiftedRibbonHomeomorph_original_parameter x d p]
  exact (shiftedRibbonHomeomorph x d).map_source
    (curtainTrimRibbonDomain_zero x d _ (shiftedOriginalParameter_mem_trim x d p))

theorem shiftedRibbonHomeomorph_original_inverse (p : CapSurface x) :
    (shiftedRibbonHomeomorph x d).symm (sourceCapSphereEmbedding x d p)=
      (shiftedOriginalParameter x d p,0) := by
  rw [←shiftedRibbonHomeomorph_original_parameter x d p]
  exact (shiftedRibbonHomeomorph x d).left_inv
    (curtainTrimRibbonDomain_zero x d _ (shiftedOriginalParameter_mem_trim x d p))

/-- Membership in the whole original surface forces the literal ribbon normal
coordinate to vanish; no extra local-sheet assumption is used. -/
theorem shiftedRibbonHomeomorph_whole_surface_iff (q : CapSurface x × ℝ)
    (hq : q∈(shiftedRibbonHomeomorph x d).source) :
    shiftedRibbonHomeomorph x d q∈range (sourceCapSphereEmbedding x d) ↔
      q.2=0 ∧ sphereBoundaryShift x d (sourceCapSphereEmbedding x d q.1)∈
        range (sourceCapSphereEmbedding x d) := by
  constructor
  · intro h
    have hraw : curtainNormalRibbon x d q∈range (sourceCapSphereEmbedding x d) := by
      have hh := sphereBoundaryShift_symm_surface x d _ h
      simpa only [shiftedRibbonHomeomorph_apply,(sphereBoundaryShift x d).symm_apply_apply] using hh
    obtain ⟨p,hp⟩ := hraw
    have hbound : ‖q.2‖≤curtainRibbonWidth x d :=
      (curtainRibbonStarDomain_subset x d
        (curtainTrimRibbonDomain_subset_star x d hq)).2.2.le
    have hzero : ‖(0:ℝ)‖≤curtainRibbonWidth x d := by
      simpa only [norm_zero] using (curtainRibbonWidth_pos x d).le
    have he : q=(p,0) := curtainNormalRibbon_injOn_closed x d hbound hzero
      (hp.symm.trans (curtainNormalRibbon_zero x d p).symm)
    rw [he] at h ⊢
    exact ⟨rfl,by simpa only [shiftedRibbonHomeomorph_zero] using h⟩
  · rintro ⟨hb,h⟩
    have he : q=(q.1,0) := Prod.ext rfl hb
    rw [he,shiftedRibbonHomeomorph_zero]
    exact h

#print axioms shiftedOriginalParameter_mem_trim
#print axioms shiftedRibbonHomeomorph_contains_original_surface
#print axioms shiftedRibbonHomeomorph_whole_surface_iff
end KnotHolonomy.ContractRevision20261109.SourceCurtainShiftedRibbon
