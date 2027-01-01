import KnotHolonomy.ContractRevision20261109.SourceCurtainShiftedRibbon

/-!
The radial graph of the SAME original cap in the actual shifted ribbon.
The global time defect is read in the literal original collar. No radial
rescaling of the native uniformizing map is made.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
open Set Function Manifold Filter Topology
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261109.SourceCurtainShiftedRadius
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry
open SurfaceLocalGeometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapBoundaryCoordinates SourceActualCapIntrinsicCollar SourceActualCapRadialCurtain
open SourceSphereBoundaryRibbon SourceSphereBoundaryUniformTube SourceSphereBoundarySurfacePair
open SourceActualSphereBoundaryExtension SourceSphereBoundaryShift SourceCurtainShiftedRibbon
open SourceCompactCollarShift

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

theorem capRadialScale_sq_collar (q : CapCollarSource x d) :
    (capRadialScale x d (capCollarParameter x d q))^2=1-q.2.val := by
  have ht := capBoundaryCoordinates_time x d (capCollarParameter x d q)
    (capCollarParameter_mem_region x d q)
  rw [capCollarParameter_coordinates] at ht
  rw [SeifertRadialPushIn.ballDefiner,real_inner_self_eq_norm_sq] at ht
  change q.2.val=1-‖(sourceCap x d).map (capCollarParameter x d q)‖^2 at ht
  rw [(sourceCap x d).formula] at ht
  change q.2.val=1-‖capRadialScale x d (capCollarParameter x d q) •
    (sourceCapSphereEmbedding x d (capCollarParameter x d q):E4)‖^2 at ht
  rw [SeifertRadialPushIn.norm_smul_sphere _ (capRadialScale_pos x d _)] at ht
  linarith

theorem capRadialScale_sq_boundaryRibbon (p : CapSurface x) (q : SphereBoundaryRibbonSource)
    (hq : q∈boundarySurfacePairDomain x d)
    (he : sourceCapSphereEmbedding x d p=sphereBoundaryRibbon x d q) :
    (capRadialScale x d p)^2=1-q.1.2 := by
  have hF : sphereBoundaryRibbon x d q∈range (sourceCapSphereEmbedding x d) :=
    ⟨p,he⟩
  have hb := (boundarySurfacePair_whole_surface_iff x d q hq).mp hF
  have hn : ‖q.1.2‖≤‖(q.1.2,q.2)‖ := by rw [Prod.norm_mk];exact le_max_left _ _
  have ht : q.1.2<capCollarWidth x d :=
    lt_trans (lt_of_le_of_lt ((Real.le_norm_self _).trans hn) hq)
      (lt_trans (boundarySurfacePairWidth_lt x d) (boundaryRibbonWidth_lt_collar x d))
  let s : CapCollarSource x d := (q.1.1,⟨q.1.2,hb.2,ht.le⟩)
  have hq0 : q=((s.1,s.2.val),0) := Prod.ext rfl hb.1
  have hp : capCollarParameter x d s=p :=
    (sourceCapSphereEmbedding x d).isEmbedding.injective (by
      rw [←sphereBoundaryExtension_positive]
      exact (sphereBoundaryRibbon_zero x d (s.1,s.2.val)).symm.trans
        ((congrArg (sphereBoundaryRibbon x d) hq0).symm.trans he.symm))
  simpa only [hp] using capRadialScale_sq_collar x d s

def shiftedCapHeight (p : CapSurface x) : ℝ :=
  (capRadialScale x d p)^2-sphereBoundaryTimeDefect x d (sourceCapSphereEmbedding x d p)

theorem shiftedCapHeight_continuous : Continuous (shiftedCapHeight x d) :=
  ((capRadialScale_continuous x d).pow 2).sub
    ((sphereBoundaryTimeDefect_continuous x d).comp (sourceCapSphereEmbedding x d).contMDiff.continuous)

theorem shiftedCapHeight_ge_scale_sq (p : CapSurface x) :
    (capRadialScale x d p)^2≤shiftedCapHeight x d p := by
  unfold shiftedCapHeight
  linarith [sphereBoundaryTimeDefect_nonpos x d (sourceCapSphereEmbedding x d p)]

theorem shiftedCapHeight_pos (p : CapSurface x) : 0<shiftedCapHeight x d p :=
  lt_of_lt_of_le (sq_pos_of_pos (capRadialScale_pos x d p)) (shiftedCapHeight_ge_scale_sq x d p)

theorem shiftedCapHeight_boundaryRibbon (p : CapSurface x) (q : SphereBoundaryRibbonSource)
    (hq : q∈sphereBoundaryShiftSupport x d)
    (he : sourceCapSphereEmbedding x d p=sphereBoundaryRibbon x d q) :
    shiftedCapHeight x d p=1-(sphereBoundaryCoordinateShift x d q).1.2 := by
  have hsq := capRadialScale_sq_boundaryRibbon x d p q (sphereBoundaryShiftSupport_pair x d hq) he
  unfold shiftedCapHeight
  rw [hsq,he,sphereBoundaryTimeDefect_source x d q (sphereBoundaryShiftSupport_source x d hq)]
  ring

theorem shiftedCapHeight_retained_iff (p : CapSurface x) :
    sphereBoundaryShift x d (sourceCapSphereEmbedding x d p)∈range (sourceCapSphereEmbedding x d) ↔
      shiftedCapHeight x d p≤1 := by
  by_cases hs : sourceCapSphereEmbedding x d p∈sphereBoundaryRibbon x d '' sphereBoundaryShiftSupport x d
  · obtain ⟨q,hq,hqp⟩ := hs
    have hb := (boundarySurfacePair_whole_surface_iff x d q
      (sphereBoundaryShiftSupport_pair x d hq)).mp (show sphereBoundaryRibbon x d q∈range
        (sourceCapSphereEmbedding x d) from ⟨p,hqp.symm⟩)
    have hq' : sphereBoundaryCoordinateShift x d q∈sphereBoundaryShiftSupport x d :=
      compactCollarShift_mem Circle (sphereBoundaryShiftRadius_pos x d) q hq
    have hb' : (sphereBoundaryCoordinateShift x d q).2=0 := hb.1
    have hH := shiftedCapHeight_boundaryRibbon x d p q hq hqp.symm
    rw [←hqp,sphereBoundaryShift_source x d q (sphereBoundaryShiftSupport_source x d hq),
      boundarySurfacePair_whole_surface_iff x d _ (sphereBoundaryShiftSupport_pair x d hq')]
    rw [and_iff_right hb',hH]
    constructor <;> intro h <;> linarith
  · rw [sphereBoundaryShift_fixed x d _ hs]
    have hH : shiftedCapHeight x d p≤1 := by
      unfold shiftedCapHeight
      rw [sphereBoundaryTimeDefect_outside x d _ hs,sub_zero]
      have hb := capRadialScale_bounds x d p
      nlinarith
    exact iff_of_true (mem_range_self p) hH

theorem shiftedCapHeight_matches_original (p q : CapSurface x)
    (he : sphereBoundaryShift x d (sourceCapSphereEmbedding x d p)=sourceCapSphereEmbedding x d q) :
    shiftedCapHeight x d p=(capRadialScale x d q)^2 := by
  by_cases hs : sourceCapSphereEmbedding x d p∈sphereBoundaryRibbon x d '' sphereBoundaryShiftSupport x d
  · obtain ⟨a,ha,hap⟩ := hs
    have ha' : sphereBoundaryCoordinateShift x d a∈sphereBoundaryShiftSupport x d :=
      compactCollarShift_mem Circle (sphereBoundaryShiftRadius_pos x d) a ha
    have he' : sourceCapSphereEmbedding x d q=
        sphereBoundaryRibbon x d (sphereBoundaryCoordinateShift x d a) := by
      rw [←he,←hap,sphereBoundaryShift_source x d a (sphereBoundaryShiftSupport_source x d ha)]
    rw [shiftedCapHeight_boundaryRibbon x d p a ha hap.symm,
      capRadialScale_sq_boundaryRibbon x d q _ (sphereBoundaryShiftSupport_pair x d ha') he']
  · have hpq : p=q := (sourceCapSphereEmbedding x d).isEmbedding.injective (by
      rw [sphereBoundaryShift_fixed x d _ hs] at he
      exact he)
    unfold shiftedCapHeight
    rw [sphereBoundaryTimeDefect_outside x d _ hs,sub_zero,hpq]

def shiftedCapRadius (p : CapSurface x) : ℝ := Real.sqrt (shiftedCapHeight x d p)

theorem shiftedCapRadius_continuous : Continuous (shiftedCapRadius x d) :=
  Real.continuous_sqrt.comp (shiftedCapHeight_continuous x d)

theorem shiftedCapRadius_nonneg (p : CapSurface x) : 0≤shiftedCapRadius x d p := Real.sqrt_nonneg _

theorem shiftedCapRadius_sq (p : CapSurface x) : (shiftedCapRadius x d p)^2=shiftedCapHeight x d p :=
  Real.sq_sqrt (shiftedCapHeight_pos x d p).le

theorem shiftedCapRadius_gt_half (p : CapSurface x) : 1/2<shiftedCapRadius x d p := by
  have hr := shiftedCapRadius_nonneg x d p
  have hs := shiftedCapRadius_sq x d p
  have hb := capRadialScale_bounds x d p
  have he := shiftedCapHeight_ge_scale_sq x d p
  nlinarith

theorem shiftedCapRadius_retained_iff (p : CapSurface x) :
    sphereBoundaryShift x d (sourceCapSphereEmbedding x d p)∈range (sourceCapSphereEmbedding x d) ↔
      shiftedCapRadius x d p≤1 := by
  rw [shiftedCapHeight_retained_iff]
  have hr := shiftedCapRadius_nonneg x d p
  have hs := shiftedCapRadius_sq x d p
  constructor <;> intro h <;> nlinarith

theorem shiftedCapRadius_matches_original (p q : CapSurface x)
    (he : sphereBoundaryShift x d (sourceCapSphereEmbedding x d p)=sourceCapSphereEmbedding x d q) :
    shiftedCapRadius x d p=capRadialScale x d q := by
  have hsq := shiftedCapRadius_sq x d p
  rw [shiftedCapHeight_matches_original x d p q he] at hsq
  have hn := shiftedCapRadius_nonneg x d p
  have ho := capRadialScale_pos x d q
  nlinarith

#print axioms shiftedCapHeight_retained_iff
#print axioms shiftedCapRadius_retained_iff
#print axioms shiftedCapRadius_matches_original
end KnotHolonomy.ContractRevision20261109.SourceCurtainShiftedRadius
