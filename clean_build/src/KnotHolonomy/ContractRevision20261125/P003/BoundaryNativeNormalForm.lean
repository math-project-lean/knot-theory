import KnotHolonomy.ContractRevision20261125.P003.BoundaryConeRadialFlow
import KnotHolonomy.ContractRevision20261125.P003.BoundaryNativeRadiusPreservation
import KnotHolonomy.ContractRevision20261125.P003.BoundaryLocalLinearIsometry

/-!
DERIVED normal form of the actual native-to-completion chart.
The original metric conditions imply the form; no normal-form field or
additional geometric hypothesis is added to the original input contract.
The normal linear map is the actual normal slice derivative at its axis.
-/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold Bundle Topology
open scoped Topology Manifold ContDiff InnerProductSpace

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryNativeNormalForm
open KnotHolonomy.Dots.SharedGeometry (ImmersedDisk)
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.ContractRevision20261020.NativeNormalCoverMetricCoordinates
open BoundaryNativeEndChart BoundaryNativeEndFullChart BoundaryNativeEndMetricPullback
open BoundaryNativeNormalSlice BoundaryNativeRadiusPreservation BoundaryConeRadialFlow
open BoundaryConeRadialNeighborhood BoundaryLocalLinearIsometry

variable {K : Representative} {d : ImmersedDisk K}

def normalLinearMap (G : Completion.Geometry d) (C : ASDGeometry.AdaptedNormalChart G)
    (side : Bool) (c : Circle) (t : Completion.PositiveTime) : E2 →L[ℝ] E2 :=
  ASDGeometry.normalProjection.comp (fderiv ℝ (normalSlice G C side c t) 0)

/-- Analytic segment lemma, later applied to the neighbourhood obtained
from the original metric. Radius preservation here is a proved input to
this intermediate lemma, not an added B01 premise. -/
theorem normal_form_of_radial_segment (G : Completion.Geometry d)
    (D : ASDGeometry.MetricData G) {n : ℕ} (hD : ASDGeometry.MetricConditions G n D)
    (a : Completion.Surface d) (side : Bool) (c : Circle) (t : Completion.PositiveTime)
    (ht : 1 < t.val) (z : E2)
    (hsegment : ∀ r ∈ Icc (0 : ℝ) 1,
      r • z ∈ normalSliceDomain G (D.normalCharts a) side c t)
    (hinner : ‖z‖ ≤ innerRadius (ASDGeometry.endKnot (K := K) side))
    (hradius : ∀ r ∈ Icc (0 : ℝ) 1,
      ASDGeometry.normalRadius (normalSlice G (D.normalCharts a) side c t (r • z)) = ‖r • z‖) :
    ASDGeometry.baseCoordinates (normalSlice G (D.normalCharts a) side c t z) =
      ASDGeometry.baseCoordinates (normalSlice G (D.normalCharts a) side c t 0) ∧
    ASDGeometry.normalProjection (normalSlice G (D.normalCharts a) side c t z) =
      normalLinearMap G (D.normalCharts a) side c t z := by
  by_cases hz : z = 0
  · subst z
    refine ⟨rfl, ?_⟩
    rw [map_zero]
    apply norm_eq_zero.mp
    rw [actualNormalProjection_norm]
    simpa only [smul_zero, norm_zero] using hradius 0 ⟨le_rfl, zero_le_one⟩
  let f := normalSlice G (D.normalCharts a) side c t
  let gamma : ℝ → Model 4 := fun r => f (r • z)
  let velocity : ℝ → Model 4 := fun r => fderiv ℝ f (r • z) z
  have hderiv : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivAt gamma (velocity r) r := by
    intro r hr
    have hf := ((normalSlice_contDiffOn G (D.normalCharts a) side c t).contDiffAt
      ((normalSliceDomain_isOpen G (D.normalCharts a) side c t).mem_nhds
        (hsegment r hr))).differentiableAt (by simp)
    have hline : HasDerivAt (fun s : ℝ => s • z) z r := by
      simpa only [one_smul] using! (hasDerivAt_id r).smul_const z
    exact hf.hasFDerivAt.comp_hasDerivAt r hline
  have hc : ContinuousOn gamma (Icc (0 : ℝ) 1) :=
    fun r hr => (hderiv r hr).continuousAt.continuousWithinAt
  have hrad : ∀ r ∈ Icc (0 : ℝ) 1, ASDGeometry.normalRadius (gamma r) = r * ‖z‖ := by
    intro r hr
    have h := hradius r hr
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1] using h
  have he : ∀ r ∈ Ioo (0 : ℝ) 1,
      ASDGeometry.coneTensor n (D.surfaceMetrics a) (D.normalConnections a)
        (gamma r) (velocity r) (velocity r) ≤ ‖z‖^2 := by
    intro r hr
    have hi : ‖r • z‖ ≤ innerRadius (ASDGeometry.endKnot (K := K) side) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr.1]
      exact (mul_le_of_le_one_left (norm_nonneg z) hr.2.le).trans hinner
    exact (normalSlice_radial_energy G D hD a side c t ht hr.1 z hz
      (hsegment r ⟨hr.1.le, hr.2.le⟩) hi).le
  have h := radial_curve_endpoint_eq_axis_derivative n hD.1.ne'
    (D.surfaceMetrics a) (D.normalConnections a) gamma velocity ‖z‖ (norm_pos_iff.mpr hz)
    hc (fun r hr => hderiv r ⟨hr.1.le, hr.2.le⟩) hrad he
    (fderiv ℝ f 0 z)
    (by simpa only [velocity, zero_smul] using hderiv 0 ⟨le_rfl, zero_le_one⟩)
  simpa only [gamma, one_smul, zero_smul, normalLinearMap,
    ContinuousLinearMap.comp_apply] using h

/-- Points whose entire closed native radial segment stays in U. -/
def radialDomain (U : Set fullEndSource) : Set fullEndSource :=
  {p | ∀ r ∈ Icc (0 : ℝ) 1, nativeRadialSegment p r ∈ U}

theorem radialDomain_isOpen {U : Set fullEndSource} (hU : IsOpen U) :
    IsOpen (radialDomain U) := by
  rw [isOpen_iff_mem_nhds]
  intro p hp
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro r hr
  exact (nativeRadialSegment_joint_continuous.tendsto (p,r)).eventually
    (hU.mem_nhds (hp r hr))

theorem axis_mem_radialDomain {U : Set fullEndSource} (c : Circle)
    (t : Completion.PositiveTime) (h : ((c,(0 : E2)),t) ∈ U) :
    ((c,(0 : E2)),t) ∈ radialDomain U := by
  intro r _
  simpa only [nativeRadialSegment_at_axis] using h

theorem radialDomain_mem {U : Set fullEndSource} {p : fullEndSource}
    (hp : p ∈ radialDomain U) : p ∈ U := by
  simpa only [nativeRadialSegment, one_smul] using hp 1 ⟨zero_le_one, le_rfl⟩

theorem radialDomain_radial {U : Set fullEndSource} {p : fullEndSource}
    (hp : p ∈ radialDomain U) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    nativeRadialSegment p r ∈ radialDomain U := by
  intro s hs
  have hsr : s*r ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hs.1 hr.1, (mul_le_of_le_one_right hs.1 hr.2).trans hs.2⟩
  simpa only [nativeRadialSegment, smul_smul] using hp (s*r) hsr

/-- The full local normal form is DERIVED from the original metric input.
The neighbourhood is open and closed under native radial contraction. -/
theorem actual_normal_form_near_axis (G : Completion.Geometry d)
    (D : ASDGeometry.MetricData G) {n : ℕ} (hD : ASDGeometry.MetricConditions G n D)
    (a : Completion.Surface d) (side : Bool) (c : Circle) (t : Completion.PositiveTime)
    (ht : 1 < t.val)
    (hsource : ((c,(0 : E2)),t) ∈
      (fullEndChartDiffeomorph G (D.normalCharts a) side).source) :
    ∃ W : Set fullEndSource, IsOpen W ∧ ((c,(0 : E2)),t) ∈ W ∧
      (∀ p ∈ W, ∀ r ∈ Icc (0 : ℝ) 1, nativeRadialSegment p r ∈ W) ∧
      ∀ p ∈ W,
        p ∈ (fullEndChartDiffeomorph G (D.normalCharts a) side).source ∧
        1 < p.2.val ∧
        ‖p.1.2‖ < innerRadius (ASDGeometry.endKnot (K := K) side) ∧
        ASDGeometry.baseCoordinates (fullEndChartDiffeomorph G (D.normalCharts a) side p) =
          ASDGeometry.baseCoordinates (fullEndChartDiffeomorph G (D.normalCharts a) side
            ((p.1.1,0),p.2)) ∧
        ASDGeometry.normalProjection (fullEndChartDiffeomorph G (D.normalCharts a) side p) =
          normalLinearMap G (D.normalCharts a) side p.1.1 p.2 p.1.2 ∧
        ‖normalLinearMap G (D.normalCharts a) side p.1.1 p.2 p.1.2‖ = ‖p.1.2‖ := by
  obtain ⟨U,hU,hU0,hprops⟩ := actual_radius_eq_near_axis G D hD a side c t ht hsource
  refine ⟨radialDomain U, radialDomain_isOpen hU, axis_mem_radialDomain c t hU0,
    fun _ hp _ hr => radialDomain_radial hp hr, ?_⟩
  intro p hp
  have hpp := hprops p (radialDomain_mem hp)
  have hseg : ∀ r ∈ Icc (0 : ℝ) 1,
      r • p.1.2 ∈ normalSliceDomain G (D.normalCharts a) side p.1.1 p.2 := by
    intro r hr
    exact (fullEndChart_source_iff G (D.normalCharts a) side (nativeRadialSegment p r)).1
      (hprops _ (hp r hr)).1
  have hrad : ∀ r ∈ Icc (0 : ℝ) 1,
      ASDGeometry.normalRadius (normalSlice G (D.normalCharts a) side p.1.1 p.2 (r • p.1.2)) =
        ‖r • p.1.2‖ := fun r hr => (hprops _ (hp r hr)).2.2.2
  have hform := normal_form_of_radial_segment G D hD a side p.1.1 p.2 hpp.2.1
    p.1.2 hseg hpp.2.2.1.le hrad
  refine ⟨hpp.1, hpp.2.1, hpp.2.2.1, hform.1, hform.2, ?_⟩
  rw [← hform.2, actualNormalProjection_norm]
  exact hpp.2.2.2

#print axioms normal_form_of_radial_segment
#print axioms radialDomain_isOpen
#print axioms actual_normal_form_near_axis

end KnotHolonomy.ContractRevision20261125.P003.BoundaryNativeNormalForm
