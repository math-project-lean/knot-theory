import KnotHolonomy.ContractRevision20261109.SourceIntrinsicCollarClamp

/-!
The actual clamp endpoint set is exactly the original sphere shift's
preimage of the original surface, with the original embedding retained.
This closes the geometric endpoint identification, rather than assuming
that a collar-shaped abstract subset is the required one.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Manifold Filter Topology
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceIntrinsicClampSurfaceReadback
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry
open SurfaceLocalGeometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapBoundaryParameter SourceActualCapBoundaryCoordinates SourceActualCapBallTube
open SourceActualCapIntrinsicCollar SourceActualSphereBoundaryExtension SourceSphereBoundaryRibbon
open SourceSphereBoundaryUniformTube SourceSphereBoundarySurfacePair SourceSphereBoundaryShift
open SourceCurtainTrimmedBase SourceCurtainShiftedRibbon SourceIntrinsicCollarClamp
open SourceIntervalClampHomotopy

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem sphereBoundaryShiftRadius_lt_collar : sphereBoundaryShiftRadius x d<capCollarWidth x d :=
  (sphereBoundaryShiftRadius_lt x d).trans
    ((boundarySurfacePairWidth_lt x d).trans (boundaryRibbonWidth_lt_collar x d))

theorem capClampCore_shift_surface_iff (p : CapSurface x) :
    p∈capClampCore x d ↔ sphereBoundaryShift x d (sourceCapSphereEmbedding x d p)∈
      range (sourceCapSphereEmbedding x d) := by
  constructor
  · intro hp
    by_cases hs : sourceCapSphereEmbedding x d p∈
        sphereBoundaryRibbon x d '' sphereBoundaryShiftSupport x d
    · obtain ⟨q,hq,he⟩ := hs
      have hF : sphereBoundaryRibbon x d q∈range (sourceCapSphereEmbedding x d) :=
        he.symm ▸ mem_range_self p
      have hpair := (boundarySurfacePair_whole_surface_iff x d q
        (sphereBoundaryShiftSupport_pair x d hq)).mp hF
      have htcol : q.1.2≤capCollarWidth x d :=
        hq.1.2.trans (sphereBoundaryShiftRadius_lt_collar x d).le
      let v : CapCollarSource x d := (q.1.1,⟨q.1.2,hpair.2,htcol⟩)
      have hq0 : q=((v.1,v.2.val),0) := Prod.ext rfl hpair.1
      have hev : sourceCapSphereEmbedding x d (capCollarParameter x d v)=
          sourceCapSphereEmbedding x d p := by
        rw [←sphereBoundaryExtension_positive x d v]
        rw [hq0,sphereBoundaryRibbon_zero] at he
        exact he
      have hvp := (sourceCapSphereEmbedding x d).isEmbedding.injective hev
      have hth := (capClampCore_parameter_iff x d v).mp (hvp.symm ▸ hp)
      have htime : v.2.val∈Icc (-sphereBoundaryShiftRadius x d) (sphereBoundaryShiftRadius x d) := hq.1
      have hgood := (sphereBoundaryShift_axis_surface_iff x d v.1 v.2.val htime).mpr hth
      rw [sphereBoundaryExtension_positive,hvp] at hgood
      exact hgood
    · rw [sphereBoundaryShift_fixed x d _ hs]
      exact mem_range_self p
  · intro hgood hp
    have hi : p∈capIntrinsicCollarRegion x d :=
      ⟨hp.1,hp.2.trans (capClampThreshold_lt_collar x d)⟩
    let q := capIntrinsicCollarInverse x d p
    have he : capCollarParameter x d q=p := capIntrinsicCollarInverse_right x d p hi
    have ht : q.2.val<capClampThreshold x d :=
      (capInitialOpenCollar_parameter_iff x d _ q).mp (he.symm ▸ hp)
    have htime : q.2.val∈Icc (-sphereBoundaryShiftRadius x d) (sphereBoundaryShiftRadius x d) := by
      have hr := sphereBoundaryShiftRadius_pos x d
      change q.2.val<sphereBoundaryShiftRadius x d/4 at ht
      constructor <;> linarith [q.2.property.1]
    rw [←he,←sphereBoundaryExtension_positive x d q] at hgood
    have hge := (sphereBoundaryShift_axis_surface_iff x d q.1 q.2.val htime).mp hgood
    exact (not_le_of_gt ht) hge

theorem capClampCore_eq_shiftedOriginalParameter_range :
    capClampCore x d=range (shiftedOriginalParameter x d) := by
  apply Subset.antisymm
  · intro p hp
    obtain ⟨q,hq⟩ := (capClampCore_shift_surface_iff x d p).mp hp
    refine ⟨q,?_⟩
    apply (sourceCapSphereEmbedding x d).isEmbedding.injective
    rw [shiftedOriginalParameter_value,hq,(sphereBoundaryShift x d).symm_apply_apply]
  · rintro p ⟨q,rfl⟩
    apply (capClampCore_shift_surface_iff x d _).mpr
    rw [shiftedOriginalParameter_shift_value]
    exact mem_range_self q

/-- Exact endpoint image in the original cap parameter space. -/
theorem capClamp_endpoint_shifted_range :
    range (capClamp x d ⟨1,by norm_num⟩)=range (shiftedOriginalParameter x d) := by
  rw [capClamp_endpoint_range,capClampCore_eq_shiftedOriginalParameter_range]

theorem capClamp_fixed_shifted (s : ClampTime) (p : CapSurface x) :
    capClamp x d s (shiftedOriginalParameter x d p)=shiftedOriginalParameter x d p := by
  apply capClamp_fixed_core x d s
  rw [capClampCore_eq_shiftedOriginalParameter_range]
  exact mem_range_self p

theorem capClamp_endpoint_shift_surface (p : CapSurface x) :
    sphereBoundaryShift x d
      (sourceCapSphereEmbedding x d (capClamp x d ⟨1,by norm_num⟩ p))∈
      range (sourceCapSphereEmbedding x d) :=
  (capClampCore_shift_surface_iff x d _).mp (capClamp_endpoint_core x d p)

#print axioms capClampCore_shift_surface_iff
#print axioms capClamp_endpoint_shifted_range
end KnotHolonomy.ContractRevision20261109.SourceIntrinsicClampSurfaceReadback
