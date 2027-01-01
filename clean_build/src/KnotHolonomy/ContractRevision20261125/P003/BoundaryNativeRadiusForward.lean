import KnotHolonomy.ContractRevision20261125.P003.BoundaryNativeNormalSlice
import KnotHolonomy.ContractRevision20261125.P003.BoundaryConeRadialNeighborhood

/-!
The first radius inequality for the literal original native end chart. The
metric premise is exactly the pre-existing ASDGeometry.MetricConditions.
All segment and radius restrictions are local coordinate-domain conditions.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
open Set Function Filter Manifold Bundle
open scoped Topology Manifold ContDiff

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryNativeRadiusForward
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.ReferenceConnection
open BoundaryNativeNormalSlice BoundaryConeRadialSegments BoundaryConeRadialNeighborhood

variable {K : Representative} {d : ImmersedDisk K}

theorem actual_normalSlice_radius_le (G : Completion.Geometry d)
    (D : ASDGeometry.MetricData G) {n : ℕ} (hD : ASDGeometry.MetricConditions G n D)
    (a : Completion.Surface d) (side : Bool) (c : Circle) (t : Completion.PositiveTime)
    (ht : 1 < t.val) (z : E2)
    (hsegment : ∀ r ∈ Icc (0 : ℝ) 1,
      r • z ∈ normalSliceDomain G (D.normalCharts a) side c t)
    (hinner : ‖z‖ ≤ innerRadius (ASDGeometry.endKnot (K := K) side)) :
    ASDGeometry.normalRadius (normalSlice G (D.normalCharts a) side c t z) ≤ ‖z‖ := by
  have hzero : (0 : E2) ∈ normalSliceDomain G (D.normalCharts a) side c t := by
    simpa only [zero_smul] using hsegment 0 ⟨le_rfl,zero_le_one⟩
  have ha := (normalSlice_axis_iff G (D.normalCharts a) side c t hzero).mpr rfl
  have haxis : ASDGeometry.normalRadius (normalSlice G (D.normalCharts a) side c t 0) = 0 := by
    simp [ASDGeometry.normalRadius, ha.1, ha.2]
  by_cases hz : z = 0
  · simpa only [hz, norm_zero, haxis] using (le_rfl : (0 : ℝ) ≤ 0)
  apply normalRadius_map_le_of_radial_energy n (D.surfaceMetrics a) (D.normalConnections a)
    (normalSlice G (D.normalCharts a) side c t)
    (normalSliceDomain G (D.normalCharts a) side c t)
    (normalSliceDomain_isOpen G (D.normalCharts a) side c t)
    (normalSlice_contDiffOn G (D.normalCharts a) side c t) z hsegment haxis
  · intro r hr haxisr
    exact (smul_ne_zero hr.1.ne' hz)
      ((normalSlice_axis_iff G (D.normalCharts a) side c t
        (hsegment r ⟨hr.1.le,hr.2.le⟩)).mp haxisr)
  · intro r hr
    have hri : ‖r • z‖ ≤ innerRadius (ASDGeometry.endKnot (K := K) side) := by
      calc
        ‖r • z‖ = r * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg hr.1.le]
        _ ≤ ‖z‖ := by simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hr.2.le (norm_nonneg z)
        _ ≤ innerRadius (ASDGeometry.endKnot (K := K) side) := hinner
    exact (normalSlice_radial_energy G D hD a side c t ht hr.1 z hz
      (hsegment r ⟨hr.1.le,hr.2.le⟩) hri).le

/-- Domain membership along the whole radial path is now obtained by shrinking,
rather than carried as an additional premise at every nearby point. -/
theorem actual_normalSlice_radius_le_near_axis (G : Completion.Geometry d)
    (D : ASDGeometry.MetricData G) {n : ℕ} (hD : ASDGeometry.MetricConditions G n D)
    (a : Completion.Surface d) (side : Bool) (c : Circle) (t : Completion.PositiveTime)
    (ht : 1 < t.val)
    (hzero : (0 : E2) ∈ normalSliceDomain G (D.normalCharts a) side c t) :
    ∃ epsilon : ℝ, 0 < epsilon ∧ ∀ z : E2, ‖z‖ < epsilon →
      ASDGeometry.normalRadius (normalSlice G (D.normalCharts a) side c t z) ≤ ‖z‖ := by
  let U : Set E2 := normalSliceDomain G (D.normalCharts a) side c t ∩
    {z | ‖z‖ < innerRadius (ASDGeometry.endKnot (K := K) side)}
  have hU : IsOpen U := (normalSliceDomain_isOpen G (D.normalCharts a) side c t).inter
    (isOpen_lt continuous_norm continuous_const)
  have hU0 : (0 : E2) ∈ U := ⟨hzero, by
    change ‖(0 : E2)‖ < _
    simpa only [norm_zero] using innerRadius_pos (ASDGeometry.endKnot (K := K) side)⟩
  obtain ⟨epsilon, hepsilon, hsub⟩ := Metric.mem_nhds_iff.mp
    (eventually_normalSegment_mem hU hU0)
  refine ⟨epsilon,hepsilon,?_⟩
  intro z hz
  have hp : ∀ r ∈ Icc (0 : ℝ) 1, r • z ∈ U :=
    hsub (by simpa only [Metric.mem_ball, dist_zero_right] using hz)
  apply actual_normalSlice_radius_le G D hD a side c t ht z
    (fun r hr => (hp r hr).1)
  have hi : ‖(1 : ℝ) • z‖ < innerRadius (ASDGeometry.endKnot (K := K) side) :=
    (hp 1 ⟨zero_le_one,le_rfl⟩).2
  simpa only [one_smul] using hi.le

end KnotHolonomy.ContractRevision20261125.P003.BoundaryNativeRadiusForward
