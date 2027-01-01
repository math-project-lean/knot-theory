import KnotHolonomy.ContractRevision20261109.SourceSphereBoundarySurfacePair
import KnotHolonomy.ContractRevision20261109.SourceCompactCollarShift
import KnotHolonomy.ContractRevision20261109.SourceCompactShiftThreshold
import KnotHolonomy.ContractRevision20261109.SourceCompactChartConjugation

/-!
An actual global homeomorphism of the original sphere moves the original
boundary knot into the negative-time collar and enlarges the intrinsic
interior of the SAME surface to contain the whole original surface.
This is auxiliary topology; the prescribed knot tube, filled smooth atlas,
original geometry and original reference operator are not replaced.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set Function Manifold Filter Topology
open scoped Topology Manifold ContDiff
namespace KnotHolonomy.ContractRevision20261109.SourceSphereBoundaryShift
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry
open SurfaceLocalGeometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapBoundaryParameter SourceActualCapIntrinsicCollar
open SourceActualSphereBoundaryExtension SourceSphereBoundaryRibbon
open SourceSphereBoundaryUniformTube SourceSphereBoundaryTube SourceSphereBoundarySurfacePair
open SourceCompactMobiusTime SourceCompactCollarShift SourceCompactChartConjugation
open SourceCompactShiftThreshold

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def sphereBoundaryShiftRadius : ℝ := boundarySurfacePairWidth x d/4

theorem sphereBoundaryShiftRadius_pos : 0<sphereBoundaryShiftRadius x d :=
  div_pos (boundarySurfacePairWidth_pos x d) (by norm_num)

theorem sphereBoundaryShiftRadius_lt : sphereBoundaryShiftRadius x d<boundarySurfacePairWidth x d := by
  unfold sphereBoundaryShiftRadius
  linarith [boundarySurfacePairWidth_pos x d]

def sphereBoundaryCoordinateShift : SphereBoundaryRibbonSource≃ₜSphereBoundaryRibbonSource :=
  compactCollarShift Circle (sphereBoundaryShiftRadius x d) (sphereBoundaryShiftRadius_pos x d)

def sphereBoundaryShiftSupport : Set SphereBoundaryRibbonSource :=
  collarSupport Circle (sphereBoundaryShiftRadius x d)

theorem sphereBoundaryShiftSupport_isCompact : IsCompact (sphereBoundaryShiftSupport x d) :=
  collarSupport_isCompact Circle _

theorem sphereBoundaryShiftSupport_pair :
    sphereBoundaryShiftSupport x d⊆boundarySurfacePairDomain x d := by
  intro q hq
  have ht : ‖q.1.2‖≤sphereBoundaryShiftRadius x d := by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr hq.1
  have hb : ‖q.2‖≤sphereBoundaryShiftRadius x d := by
    rw [Real.norm_eq_abs]
    exact abs_le.mpr hq.2
  change ‖(q.1.2,q.2)‖<boundarySurfacePairWidth x d
  rw [Prod.norm_mk]
  exact lt_of_le_of_lt (max_le ht hb) (sphereBoundaryShiftRadius_lt x d)

theorem sphereBoundaryShiftSupport_source :
    sphereBoundaryShiftSupport x d⊆(boundarySphereTubeHomeomorph x d).source := by
  intro q hq
  exact (boundarySurfacePairDomain_safe x d q (sphereBoundaryShiftSupport_pair x d hq)).1

theorem sphereBoundaryCoordinateShift_fixed (q : SphereBoundaryRibbonSource)
    (hq : q∉sphereBoundaryShiftSupport x d) : sphereBoundaryCoordinateShift x d q=q :=
  compactCollarShift_fixed Circle (sphereBoundaryShiftRadius_pos x d) q hq

def sphereBoundaryShift : S3≃ₜS3 :=
  compactChartConjugation (boundarySphereTubeHomeomorph x d) (sphereBoundaryCoordinateShift x d)
    (sphereBoundaryShiftSupport x d) (sphereBoundaryShiftSupport_isCompact x d)
    (sphereBoundaryShiftSupport_source x d) (sphereBoundaryCoordinateShift_fixed x d)

theorem sphereBoundaryShift_source (q : SphereBoundaryRibbonSource)
    (hq : q∈boundaryRibbonTubeDomain x d) :
    sphereBoundaryShift x d (sphereBoundaryRibbon x d q)=
      sphereBoundaryRibbon x d (sphereBoundaryCoordinateShift x d q) :=
  chartConjugate_source (boundarySphereTubeHomeomorph x d) (sphereBoundaryCoordinateShift x d) hq

theorem sphereBoundaryShift_symm_source (q : SphereBoundaryRibbonSource)
    (hq : q∈boundaryRibbonTubeDomain x d) :
    (sphereBoundaryShift x d).symm (sphereBoundaryRibbon x d q)=
      sphereBoundaryRibbon x d ((sphereBoundaryCoordinateShift x d).symm q) :=
  chartConjugate_source (boundarySphereTubeHomeomorph x d) (sphereBoundaryCoordinateShift x d).symm hq

theorem sphereBoundaryShift_fixed (y : S3)
    (hy : y∉sphereBoundaryRibbon x d '' sphereBoundaryShiftSupport x d) :
    sphereBoundaryShift x d y=y :=
  chartConjugate_fixed (boundarySphereTubeHomeomorph x d) (sphereBoundaryCoordinateShift x d)
    (sphereBoundaryShiftSupport x d) (sphereBoundaryCoordinateShift_fixed x d) y hy

theorem sphereBoundaryShift_symm_fixed (y : S3)
    (hy : y∉sphereBoundaryRibbon x d '' sphereBoundaryShiftSupport x d) :
    (sphereBoundaryShift x d).symm y=y :=
  chartConjugate_fixed (boundarySphereTubeHomeomorph x d) (sphereBoundaryCoordinateShift x d).symm
    (sphereBoundaryShiftSupport x d)
    (supportedHomeomorph_symm_fixed _ _ (sphereBoundaryCoordinateShift_fixed x d)) y hy

theorem sphereBoundaryShift_knot (k : Circle) :
    sphereBoundaryShift x d (d.representative k)=
      sphereBoundaryExtension x d (k,-sphereBoundaryShiftRadius x d/4) := by
  have h := sphereBoundaryShift_source x d ((k,0),0) (boundaryRibbonTubeDomain_zero x d k)
  simpa only [sphereBoundaryCoordinateShift,compactCollarShift_zero,
    sphereBoundaryRibbon_zero,sphereBoundaryExtension_zero] using h

theorem sphereBoundaryShift_knot_not_surface (k : Circle) :
    sphereBoundaryShift x d (d.representative k)∉range (sourceCapSphereEmbedding x d) := by
  rw [sphereBoundaryShift_knot]
  apply sphereBoundaryExtension_negative_not_surface x d
  · rw [Real.norm_eq_abs,abs_of_nonpos (by linarith [sphereBoundaryShiftRadius_pos x d])]
    linarith [sphereBoundaryShiftRadius_pos x d,sphereBoundaryShiftRadius_lt x d]
  · linarith [sphereBoundaryShiftRadius_pos x d]

theorem sphereBoundaryShift_symm_knot (k : Circle) :
    (sphereBoundaryShift x d).symm (d.representative k)=
      sphereBoundaryExtension x d (k,sphereBoundaryShiftRadius x d/4) := by
  have h := sphereBoundaryShift_symm_source x d ((k,0),0) (boundaryRibbonTubeDomain_zero x d k)
  simpa only [sphereBoundaryCoordinateShift,compactCollarShift_symm_zero,
    sphereBoundaryRibbon_zero,sphereBoundaryExtension_zero] using h

theorem sphereBoundaryShift_axis_surface_iff (k : Circle) (t : ℝ)
    (ht : t∈Icc (-sphereBoundaryShiftRadius x d) (sphereBoundaryShiftRadius x d)) :
    sphereBoundaryShift x d (sphereBoundaryExtension x d (k,t))∈
      range (sourceCapSphereEmbedding x d) ↔ sphereBoundaryShiftRadius x d/4≤t := by
  have hq : ((k,t),0)∈sphereBoundaryShiftSupport x d :=
    ⟨ht,by constructor <;> linarith [sphereBoundaryShiftRadius_pos x d]⟩
  have hq' : sphereBoundaryCoordinateShift x d ((k,t),0)∈sphereBoundaryShiftSupport x d :=
    compactCollarShift_mem Circle (sphereBoundaryShiftRadius_pos x d) _ hq
  rw [←sphereBoundaryRibbon_zero x d (k,t),
    sphereBoundaryShift_source x d _ (sphereBoundaryShiftSupport_source x d hq),
    boundarySurfacePair_whole_surface_iff x d _ (sphereBoundaryShiftSupport_pair x d hq')]
  change ((0:ℝ)=0 ∧ 0≤(compactCollarShift Circle _ _ ((k,t),0)).1.2) ↔ _
  rw [and_iff_right rfl,compactCollarShift_axis_nonneg]

theorem sphereBoundaryShift_symm_surface (y : S3)
    (hy : y∈range (sourceCapSphereEmbedding x d)) :
    (sphereBoundaryShift x d).symm y∈range (sourceCapSphereEmbedding x d) := by
  by_cases hs : y∈sphereBoundaryRibbon x d '' sphereBoundaryShiftSupport x d
  · obtain ⟨q,hq,rfl⟩ := hs
    have hpair := sphereBoundaryShiftSupport_pair x d hq
    have hb := (boundarySurfacePair_whole_surface_iff x d q hpair).mp hy
    have hq' : (sphereBoundaryCoordinateShift x d).symm q∈sphereBoundaryShiftSupport x d :=
      compactCollarShift_symm_mem Circle (sphereBoundaryShiftRadius_pos x d) q hq
    rw [sphereBoundaryShift_symm_source x d q (sphereBoundaryShiftSupport_source x d hq)]
    apply (boundarySurfacePair_whole_surface_iff x d _
      (sphereBoundaryShiftSupport_pair x d hq')).mpr
    exact ⟨hb.1,hb.2.trans (compactCollarShift_symm_time_ge Circle
      (sphereBoundaryShiftRadius_pos x d) q)⟩
  · rw [sphereBoundaryShift_symm_fixed x d y hs]
    exact hy

/-- Whole original surface, including its boundary, lies inside the shifted intrinsic interior. -/
theorem original_surface_subset_shifted_interior :
    range (sourceCapSphereEmbedding x d)⊆sphereBoundaryShift x d ''
      (range (sourceCapSphereEmbedding x d) \ range d.representative) := by
  intro y hy
  refine ⟨(sphereBoundaryShift x d).symm y,⟨sphereBoundaryShift_symm_surface x d y hy,?_⟩,
    (sphereBoundaryShift x d).apply_symm_apply y⟩
  rintro ⟨k,hk⟩
  have he : sphereBoundaryShift x d (d.representative k)=y := by
    rw [hk,(sphereBoundaryShift x d).apply_symm_apply]
  exact sphereBoundaryShift_knot_not_surface x d k (he.symm ▸ hy)

def sphereBoundaryTimeDefect (y : S3) : ℝ :=
  chartScalarExtension (boundarySphereTubeHomeomorph x d)
    (collarTimeDefect Circle (sphereBoundaryShiftRadius x d) (sphereBoundaryShiftRadius_pos x d)) y

theorem sphereBoundaryTimeDefect_continuous : Continuous (sphereBoundaryTimeDefect x d) :=
  chartScalarExtension_continuous (boundarySphereTubeHomeomorph x d) _
    (continuous_collarTimeDefect Circle (sphereBoundaryShiftRadius_pos x d))
    (sphereBoundaryShiftSupport x d) (sphereBoundaryShiftSupport_isCompact x d)
    (sphereBoundaryShiftSupport_source x d)
    (collarTimeDefect_outside Circle (sphereBoundaryShiftRadius_pos x d))

theorem sphereBoundaryTimeDefect_nonpos (y : S3) : sphereBoundaryTimeDefect x d y≤0 :=
  chartScalarExtension_nonpos (boundarySphereTubeHomeomorph x d) _
    (collarTimeDefect_nonpos Circle (sphereBoundaryShiftRadius_pos x d)) y

theorem sphereBoundaryTimeDefect_source (q : SphereBoundaryRibbonSource)
    (hq : q∈boundaryRibbonTubeDomain x d) :
    sphereBoundaryTimeDefect x d (sphereBoundaryRibbon x d q)=
      (sphereBoundaryCoordinateShift x d q).1.2-q.1.2 :=
  chartScalarExtension_source (boundarySphereTubeHomeomorph x d) _ hq

theorem sphereBoundaryTimeDefect_outside (y : S3)
    (hy : y∉sphereBoundaryRibbon x d '' sphereBoundaryShiftSupport x d) :
    sphereBoundaryTimeDefect x d y=0 :=
  chartScalarExtension_fixed (boundarySphereTubeHomeomorph x d) _ (sphereBoundaryShiftSupport x d)
    (collarTimeDefect_outside Circle (sphereBoundaryShiftRadius_pos x d)) y hy

#print axioms original_surface_subset_shifted_interior
#print axioms sphereBoundaryTimeDefect_continuous
end KnotHolonomy.ContractRevision20261109.SourceSphereBoundaryShift
