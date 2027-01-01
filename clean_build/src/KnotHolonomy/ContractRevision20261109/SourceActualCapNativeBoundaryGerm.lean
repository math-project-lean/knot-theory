import KnotHolonomy.ContractRevision20261109.SourceActualCapBoundaryNormalTrivialization

/-!
One positive collar depth is generated from the actual compact boundary.
On the whole resulting collar, the unchanged relative normal map, expressed
in its proved native boundary normal coordinates, is literally the original
boundary tube. No cyclic root of a real change-of-frame matrix is used.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
open Set Function Manifold Filter Topology
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261109.SourceActualCapNativeBoundaryGerm
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013.FloerObjects KnotHolonomy.Geometry KnotHolonomy.Family
open SurfaceLocalGeometry
open SourceEndpointContracts SourceActualSeifertCap SourceActualCapNormalCharts
open SourceActualCapBoundaryTube SourceActualCapBoundaryCoordinates SourceActualCapBoundaryNormal
open SourceActualCapAlignedBoundaryGerm SourceActualCapBoundaryCutoff SourceActualCapRelativeNormalMap
open SourceActualCapUniformInjectivity SourceActualCapBallTube SourceActualCapIntrinsicCollar
open SourceActualCapBoundaryNormalTrivialization

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x)

def capClampedCollarParameter (q : Circle × ℝ) : CapSurface x :=
  capCollarParameter x d (q.1,Set.projIcc 0 (capCollarWidth x d)
    (capCollarWidth_pos x d).le q.2)

theorem capClampedCollarParameter_continuous : Continuous (capClampedCollarParameter x d) :=
  (capCollarParameter_continuous x d).comp
    (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd))

theorem capClampedCollarParameter_zero (z : Circle) :
    boundaryModel.IsBoundaryPoint (capClampedCollarParameter x d (z,0)) := by
  unfold capClampedCollarParameter
  rw [Set.projIcc_of_mem (capCollarWidth_pos x d).le
    (show (0 : ℝ)∈Icc 0 (capCollarWidth x d) from ⟨le_rfl,(capCollarWidth_pos x d).le⟩)]
  exact (capCollarParameter_boundary_iff x d _).mpr rfl

theorem capCollarParameter_exists_one_width :
    ∃ r : ℝ, 0<r ∧ r<capCollarWidth x d ∧
      ∀ q : CapCollarSource x d, q.2.val≤r →
        capCollarParameter x d q∈capBoundaryOneRegion x d := by
  obtain ⟨r,hr,hsub⟩ := compact_base_uniform_closed_radius
    ((capClampedCollarParameter x d) ⁻¹' capBoundaryOneRegion x d)
    ((capBoundaryOneRegion_isOpen x d).preimage (capClampedCollarParameter_continuous x d))
    (fun z => capBoundaryOneRegion_contains_boundary x d _
      (capClampedCollarParameter_zero x d z))
  have hm : 0<min r (capCollarWidth x d) := lt_min hr (capCollarWidth_pos x d)
  refine ⟨min r (capCollarWidth x d)/2,half_pos hm,
    (half_lt_self hm).trans_le (min_le_right _ _),?_⟩
  intro q hq
  have hqr : q.2.val≤r := hq.trans
    ((half_le_self hm.le).trans (min_le_left _ _))
  have h := hsub q.1 q.2.val (by
    rw [Real.norm_eq_abs,abs_of_nonneg q.2.property.1]
    exact hqr)
  change capClampedCollarParameter x d (q.1,q.2.val)∈capBoundaryOneRegion x d at h
  unfold capClampedCollarParameter at h
  rw [Set.projIcc_of_mem (capCollarWidth_pos x d).le q.2.property] at h
  exact h

def capNativeCollarWidth : ℝ := (capCollarParameter_exists_one_width x d).choose

theorem capNativeCollarWidth_pos : 0<capNativeCollarWidth x d :=
  (capCollarParameter_exists_one_width x d).choose_spec.1

theorem capNativeCollarWidth_lt : capNativeCollarWidth x d<capCollarWidth x d :=
  (capCollarParameter_exists_one_width x d).choose_spec.2.1

theorem capNativeCollarWidth_one (q : CapCollarSource x d)
    (hq : q.2.val≤capNativeCollarWidth x d) :
    capCollarParameter x d q∈capBoundaryOneRegion x d :=
  (capCollarParameter_exists_one_width x d).choose_spec.2.2 q hq

/-- In the actual native normal coordinate v, the full germ is exactly B.
This equality holds for all normal v at this stage; the geometric tube
source imposes its original radius only when B's inverse is invoked. -/
theorem capRelativeNormalMap_nativeBoundary_readback (q : CollarNormalSource x d)
    (hq : q.1.2.val≤capNativeCollarWidth x d) :
    capRelativeNormalMap x d (capBoundaryNormalChartInverse x d q).1
      (capBoundaryNormalChartInverse x d q).2=
      capBoundaryTube x d ((q.1.1,q.2),q.1.2.val) := by
  change capRelativeNormalMap x d (capCollarParameter x d q.1)
    (capBoundaryNormalInverse x d (capCollarParameter x d q.1) q.2)=_
  rw [capRelativeNormalMap_on_boundaryOneRegion x d _
    (capNativeCollarWidth_one x d q.1 hq)]
  rw [capAlignedBoundaryGerm_tube,capCollarParameter_coordinates,
    capBoundaryNormalInverse_right x d _ (capCollarParameter_mem_region x d q.1)]

/-- The same normal-coordinate map at time zero is the literal original
knot tubular map, with its unchanged v coordinate. -/
theorem capRelativeNormalMap_nativeBoundary_zero (k : Circle) (v : NormalE2) :
    capRelativeNormalMap x d
      (capBoundaryNormalChartInverse x d ((k,⟨0,le_rfl,(capCollarWidth_pos x d).le⟩),v)).1
      (capBoundaryNormalChartInverse x d ((k,⟨0,le_rfl,(capCollarWidth_pos x d).le⟩),v)).2=
      (KnotTubeMap.tubeMap d.representative (k,v) : E4) := by
  rw [capRelativeNormalMap_nativeBoundary_readback x d _ (capNativeCollarWidth_pos x d).le,
    capBoundaryTube_time_zero]

#print axioms capCollarParameter_exists_one_width
#print axioms capRelativeNormalMap_nativeBoundary_readback
#print axioms capRelativeNormalMap_nativeBoundary_zero
end KnotHolonomy.ContractRevision20261109.SourceActualCapNativeBoundaryGerm
