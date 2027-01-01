import KnotHolonomy.ContractRevision20261125.P003.BoundaryNativeRadiusForward
import KnotHolonomy.ContractRevision20261125.P003.BoundaryNativeInverseNormal
import KnotHolonomy.ContractRevision20261125.P003.BoundaryConeRadialEnergy

/-!
Radius preservation for the literal original full native end chart. Both
inequalities use the original metric identity. Compactness of the closed
radial parameter interval supplies all local domain restrictions after one
open shrinking, uniformly in longitude, normal coordinates, and end time.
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

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryNativeRadiusPreservation
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.ReferenceConnection
open BoundaryNativeEndChart BoundaryNativeEndFullChart BoundaryNativeEndMetricPullback
open BoundaryNativeNormalSlice BoundaryNativeRadiusForward BoundaryNativeInverseNormal
open BoundaryConeRadiusCalculus BoundaryConeRadialSegments BoundaryConeRadialEnergy
open BoundaryConeRadialNeighborhood

variable {K : Representative} {d : ImmersedDisk K}

def nativeMetricRegion (G : Completion.Geometry d) (C : ASDGeometry.AdaptedNormalChart G)
    (side : Bool) : Set fullEndSource :=
  (fullEndChartDiffeomorph G C side).source ∩
    {p | 1 < p.2.val ∧ ‖p.1.2‖ < innerRadius (ASDGeometry.endKnot (K := K) side)}

def coordinateMetricRegion (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool) : Set (Model 4) :=
  (fullEndChartDiffeomorph G C side).target ∩
    (fullEndChartDiffeomorph G C side).symm ⁻¹' nativeMetricRegion G C side

theorem nativeMetricRegion_isOpen (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool) :
    IsOpen (nativeMetricRegion G C side) := by
  have ht : Continuous (fun p : fullEndSource => p.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hr : Continuous (fun p : fullEndSource => ‖p.1.2‖) :=
    continuous_norm.comp continuous_fst.snd
  exact (fullEndChartDiffeomorph G C side).open_source.inter
    ((isOpen_lt continuous_const ht).inter (isOpen_lt hr continuous_const))

theorem coordinateMetricRegion_isOpen (G : Completion.Geometry d)
    (C : ASDGeometry.AdaptedNormalChart G) (side : Bool) :
    IsOpen (coordinateMetricRegion G C side) :=
  (fullEndChartDiffeomorph G C side).toOpenPartialHomeomorph.isOpen_inter_preimage_symm
    (nativeMetricRegion_isOpen G C side)

/-- Reverse radial inequality along the actual target-cone radial segment. -/
theorem actual_inverseNormal_radius_le (G : Completion.Geometry d)
    (D : ASDGeometry.MetricData G) {n : ℕ} (hD : ASDGeometry.MetricConditions G n D)
    (a : Completion.Surface d) (side : Bool) (z : Model 4)
    (hsegment : ∀ r ∈ Icc (0 : ℝ) 1,
      radialSegment z r ∈ coordinateMetricRegion G (D.normalCharts a) side) :
    ‖inverseNormal G (D.normalCharts a) side z‖ ≤ ASDGeometry.normalRadius z := by
  let C := D.normalCharts a
  have hz : z ∈ (fullEndChartDiffeomorph G C side).target := by
    simpa only [radialSegment_one] using (hsegment 1 ⟨zero_le_one,le_rfl⟩).1
  by_cases haxis : z 2 = 0 ∧ z 3 = 0
  · rw [(inverseNormal_axis_iff G C side hz).2 haxis, norm_zero]
    exact normalRadius_nonneg z
  apply normalNorm_map_le_on_radialSegment
    (inverseNormal G C side) (fullEndChartDiffeomorph G C side).target
    (fullEndChartDiffeomorph G C side).open_target
    (inverseNormal_contDiffOn G C side) z
    (fun r hr => (hsegment r hr).1)
  · have hzero : axisPoint z ∈ (fullEndChartDiffeomorph G C side).target := by
      simpa only [radialSegment_zero] using (hsegment 0 ⟨le_rfl,zero_le_one⟩).1
    apply (inverseNormal_axis_iff G C side hzero).2
    simp [axisPoint]
  · intro r hr hzero
    exact radialSegment_offAxis hr.1.ne' haxis
      ((inverseNormal_axis_iff G C side (hsegment r ⟨hr.1.le,hr.2.le⟩).1).1 hzero)
  · intro r hr
    have hp := hsegment r ⟨hr.1.le,hr.2.le⟩
    have hn : inverseNormal G C side (radialSegment z r) ≠ 0 := by
      intro hzero
      exact radialSegment_offAxis hr.1.ne' haxis
        ((inverseNormal_axis_iff G C side hp.1).1 hzero)
    have hi : ‖inverseNormal G C side (radialSegment z r)‖ ≤
        innerRadius (ASDGeometry.endKnot (K := K) side) := hp.2.2.2.le
    exact (inverseNormal_radial_energy_le G D hD a side hp.1 hp.2.2.1 hi hn
      (normalVector z)).trans_eq
      (coneTensor_radialSegment n (D.surfaceMetrics a) (D.normalConnections a) haxis hr.1)

/-- The original cone radius equals the native normal norm on one open
neighbourhood of every admissible actual end-axis point. No radius identity
or radial-ray preservation is supplied as a premise. -/
theorem actual_radius_eq_near_axis (G : Completion.Geometry d)
    (D : ASDGeometry.MetricData G) {n : ℕ} (hD : ASDGeometry.MetricConditions G n D)
    (a : Completion.Surface d) (side : Bool) (c : Circle) (t : Completion.PositiveTime)
    (ht : 1 < t.val)
    (hsource : ((c,(0 : E2)),t) ∈
      (fullEndChartDiffeomorph G (D.normalCharts a) side).source) :
    ∃ W : Set fullEndSource, IsOpen W ∧ ((c,(0 : E2)),t) ∈ W ∧
      ∀ p ∈ W,
        p ∈ (fullEndChartDiffeomorph G (D.normalCharts a) side).source ∧
        1 < p.2.val ∧
        ‖p.1.2‖ < innerRadius (ASDGeometry.endKnot (K := K) side) ∧
        ASDGeometry.normalRadius (fullEndChartDiffeomorph G (D.normalCharts a) side p) =
          ‖p.1.2‖ := by
  let C := D.normalCharts a
  let F := fullEndChartDiffeomorph G C side
  let U := nativeMetricRegion G C side
  let V := coordinateMetricRegion G C side
  have hU := nativeMetricRegion_isOpen G C side
  have hV := coordinateMetricRegion_isOpen G C side
  have hU0 : ((c,(0 : E2)),t) ∈ U := by
    refine ⟨hsource,ht,?_⟩
    change ‖(0 : E2)‖ < _
    simpa only [norm_zero] using innerRadius_pos (ASDGeometry.endKnot (K := K) side)
  have hV0 : F ((c,(0 : E2)),t) ∈ V := by
    refine ⟨F.toOpenPartialHomeomorph.map_source hsource,?_⟩
    change F.symm (F ((c,(0 : E2)),t)) ∈ U
    have he : F.symm (F ((c,(0 : E2)),t)) = ((c,0),t) :=
      F.toOpenPartialHomeomorph.left_inv hsource
    rw [he]
    exact hU0
  have hf : ContinuousAt (fun p => F p) ((c,(0 : E2)),t) :=
    F.toOpenPartialHomeomorph.continuousOn.continuousAt (F.open_source.mem_nhds hsource)
  have haxis : F ((c,(0 : E2)),t) 2 = 0 ∧ F ((c,(0 : E2)),t) 3 = 0 :=
    (endChartCoordinates_axis_iff G C side t
      ((fullEndChart_source_iff G C side ((c,0),t)).1 hsource)).2 rfl
  obtain ⟨W,hW,hW0,hpaths⟩ := exists_open_two_sided_native_segments
    (fun p => F p) c t hf U hU hU0 V hV hV0 haxis
  refine ⟨W,hW,hW0,?_⟩
  intro p hp
  have hpseg := (hpaths p hp).1
  have hqseg := (hpaths p hp).2
  have hpU : p ∈ U := by
    simpa only [nativeRadialSegment, one_smul] using hpseg 1 ⟨zero_le_one,le_rfl⟩
  refine ⟨hpU.1,hpU.2.1,hpU.2.2,?_⟩
  apply le_antisymm
  · change ASDGeometry.normalRadius (normalSlice G C side p.1.1 p.2 p.1.2) ≤ _
    apply actual_normalSlice_radius_le G D hD a side p.1.1 p.2 hpU.2.1 p.1.2
      (hinner := hpU.2.2.le)
    intro r hr
    change (p.1.1,r • p.1.2) ∈ endChartDomain G C side p.2
    exact (fullEndChart_source_iff G C side (nativeRadialSegment p r)).1 (hpseg r hr).1
  · have hrev := actual_inverseNormal_radius_le G D hD a side (F p) hqseg
    have hinv : inverseNormal G C side (F p) = p.1.2 := by
      change (F.symm (F p)).1.2 = p.1.2
      have he : F.symm (F p) = p := F.toOpenPartialHomeomorph.left_inv hpU.1
      rw [he]
    change ‖inverseNormal G C side (F p)‖ ≤ ASDGeometry.normalRadius (F p) at hrev
    rw [hinv] at hrev
    exact hrev

theorem actual_radius_eq_eventually (G : Completion.Geometry d)
    (D : ASDGeometry.MetricData G) {n : ℕ} (hD : ASDGeometry.MetricConditions G n D)
    (a : Completion.Surface d) (side : Bool) (c : Circle) (t : Completion.PositiveTime)
    (ht : 1 < t.val)
    (hsource : ((c,(0 : E2)),t) ∈
      (fullEndChartDiffeomorph G (D.normalCharts a) side).source) :
    (fun p => ASDGeometry.normalRadius
      (fullEndChartDiffeomorph G (D.normalCharts a) side p)) =ᶠ[𝓝 ((c,(0 : E2)),t)]
      (fun p => ‖p.1.2‖) := by
  obtain ⟨W,hW,hW0,h⟩ := actual_radius_eq_near_axis G D hD a side c t ht hsource
  filter_upwards [hW.mem_nhds hW0] with p hp
  exact (h p hp).2.2.2

#print axioms actual_inverseNormal_radius_le
#print axioms actual_radius_eq_near_axis
#print axioms actual_radius_eq_eventually

end KnotHolonomy.ContractRevision20261125.P003.BoundaryNativeRadiusPreservation
