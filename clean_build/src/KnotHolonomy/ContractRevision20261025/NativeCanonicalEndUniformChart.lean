import KnotHolonomy.ContractRevision20261025.NativeCanonicalEndUniformTube
import KnotHolonomy.ContractRevision20261025.NativeCanonicalEndChart

/-!
Actual Model4 end charts that retain the full original uniform normal disk.
The entire original end-tube partial diffeomorphism is composed with the same
actual arclength/normal and PositiveTime source chart. Its source is proved to
be exactly the actual two base-coordinate chart targets times the original
open normal disk, not an unspecified inverse-function neighborhood.

Consequently every closed original radius-r normal disk with r strictly below
the original tubeRadius lies in this chart whenever its base coordinates are
in those actual targets. The disk expression is literally the original
axisCoordinates x + r * normalInclusion v used by NormalThomFiberOutput.

No positive orientation, metric, connection, cutoff value, Thom integral or
global normal-chart family is an input or output. The GIVEN completion and
all original source maps are unchanged. All fresh dependencies remain
unqualified, and this source has not been natively executed.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Manifold
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261025.NativeCanonicalEndUniformChart
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry ASDNormalConventions
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotTubularNeighborhood
open KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndTube
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndChart
open KnotHolonomy.ContractRevision20261025.NativeCanonicalEndUniformTube

variable {K : Representative} {d : ImmersedDisk K}

theorem model4EndSourcePartial_source_iff (L : Representative) (c : Circle)
    (t : Completion.PositiveTime) (z : Model 4) :
    z ∈ (model4EndSourcePartial L c t).source ↔
      z 0 ∈ (tubeArclengthChart L c).target ∧ z 1 ∈ (chartAt ℝ t).target := by
  change (z ∈ (Set.univ : Set (Model 4)) ∧
    ((z 0 ∈ (tubeArclengthChart L c).target ∧
      endNormalCoordinates z ∈ (Set.univ : Set (Model 2))) ∧
      z 1 ∈ (chartAt ℝ t).target)) ↔ _
  simp only [mem_univ,true_and,and_true]

/-- The genuine adapted chart formed with the entire original uniform tube. -/
def uniformEndNormalChart (G : Completion.Geometry d) (side : Bool)
    (c : Circle) (t : Completion.PositiveTime) : AdaptedNormalChart G := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let L := endKnot (K := K) side
  let P := model4EndSourcePartial L c t
  let Ψ := P.trans (uniformEndDiffeomorph G side)
  exact
    { chart :=
        { toPartialEquiv := Ψ.toPartialEquiv
          open_source := Ψ.open_source
          open_target := Ψ.open_target
          continuousOn_toFun := Ψ.contMDiffOn_toFun.continuousOn
          continuousOn_invFun := Ψ.contMDiffOn_invFun.continuousOn }
      smooth := Ψ.contMDiffOn_toFun
      smooth_inverse := Ψ.contMDiffOn_invFun
      surface_iff := by
        intro z hz
        have hP : (P z).1 ∈ tubeDomainOpen L := hz.2
        change endTube d side (P z) ∈ range (Completion.surfaceMap d) ↔ _
        rw [endTube_surface_iff G side (P z) hP,
          model4EndSourcePartial_normal,endNormalCoordinates_zero_iff] }

theorem uniformEndNormalChart_apply (G : Completion.Geometry d) (side : Bool)
    (c : Circle) (t : Completion.PositiveTime) (z : Model 4) :
    (uniformEndNormalChart G side c t).chart z =
      endTube d side (model4EndSourcePartial (endKnot (K := K) side) c t z) := rfl

/-- Exact source equality. In particular the full original normal disk is
retained for each base point of the actual arclength/time chart targets. -/
theorem uniformEndNormalChart_source_iff (G : Completion.Geometry d) (side : Bool)
    (c : Circle) (t : Completion.PositiveTime) (z : Model 4) :
    z ∈ (uniformEndNormalChart G side c t).chart.source ↔
      z 0 ∈ (tubeArclengthChart (endKnot (K := K) side) c).target ∧
      z 1 ∈ (chartAt ℝ t).target ∧
      normalRadius z < tubeRadius (endKnot (K := K) side) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  change (z ∈ (model4EndSourcePartial (endKnot (K := K) side) c t).source ∧
    model4EndSourcePartial (endKnot (K := K) side) c t z ∈
      (uniformEndDiffeomorph G side).source) ↔ _
  rw [uniformEndDiffeomorph_source,model4EndSourcePartial_source_iff]
  change ((z 0 ∈ (tubeArclengthChart (endKnot (K := K) side) c).target ∧
    z 1 ∈ (chartAt ℝ t).target) ∧
    ‖(model4EndSourcePartial (endKnot (K := K) side) c t z).1.2‖ <
      tubeRadius (endKnot (K := K) side)) ↔ _
  rw [model4EndSourcePartial_normal,← original_normalRadius_eq_norm]
  simp only [and_assoc]

theorem uniformEndNormalChart_axis_mem (G : Completion.Geometry d) (side : Bool)
    (c : Circle) (t : Completion.PositiveTime) :
    endAxisCoordinate (endKnot (K := K) side) c t ∈
      (uniformEndNormalChart G side c t).chart.source := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  let L := endKnot (K := K) side
  change endAxisCoordinate L c t ∈ (model4EndSourcePartial L c t).source ∧
    model4EndSourcePartial L c t (endAxisCoordinate L c t) ∈
      (uniformEndDiffeomorph G side).source
  refine ⟨endAxisCoordinate_mem L c t,?_⟩
  rw [endAxisCoordinate_apply,uniformEndDiffeomorph_source]
  change ‖(0 : Model 2)‖ < tubeRadius L
  simpa only [norm_zero] using tubeRadius_pos L

/-- The SAME actual completed-surface point lies in the chart target. -/
theorem uniformEndNormalChart_covers (G : Completion.Geometry d) (side : Bool)
    (c : Circle) (t : Completion.PositiveTime) :
    Completion.surfaceMap d (openSurfaceEnd d side (c,t)) ∈
      (uniformEndNormalChart G side c t).chart.target := by
  have he : (uniformEndNormalChart G side c t).chart
      (endAxisCoordinate (endKnot (K := K) side) c t) =
      Completion.surfaceMap d (openSurfaceEnd d side (c,t)) := by
    rw [uniformEndNormalChart_apply,endAxisCoordinate_apply]
    exact endTube_zero side c t
  rw [← he]
  exact (uniformEndNormalChart G side c t).chart.map_source
    (uniformEndNormalChart_axis_mem G side c t)

theorem endCoordinateOrder_symm_apply (q : (ℝ × Model 2) × ℝ) :
    endCoordinateOrder.symm q = WithLp.toLp 2 ![q.1.1,q.2,q.1.2 0,q.1.2 1] := rfl

theorem endNormalCoordinates_endCoordinateOrder_symm (q : (ℝ × Model 2) × ℝ) :
    endNormalCoordinates (endCoordinateOrder.symm q) = q.1.2 := by
  apply PiLp.ext
  intro i
  fin_cases i <;> rfl

/-- The coordinate comparison uses literally the original axis and original
normal inclusion, not a replacement normal disk parameterization. -/
theorem original_normalFiberCoordinates_eq (x v : Model 2) :
    axisCoordinates x + normalInclusion v = endCoordinateOrder.symm ((x 0,v),x 1) := by
  rw [endCoordinateOrder_symm_apply]
  delta axisCoordinates
  apply PiLp.ext
  intro i
  fin_cases i <;> simp [normalInclusion,innerSL_apply_apply,
    EuclideanSpace.basisFun_apply,EuclideanSpace.inner_single_left]

/-- A full original closed normal disk fits whenever its radius is strictly
below the SAME original uniform tubeRadius. This is the literal source-domain
obligation used by NormalThomFiberOutput; no integral value is asserted. -/
theorem uniformEndNormalChart_normalDisk_source (G : Completion.Geometry d) (side : Bool)
    (c : Circle) (t : Completion.PositiveTime) (x : Model 2)
    (h0 : x 0 ∈ (tubeArclengthChart (endKnot (K := K) side) c).target)
    (h1 : x 1 ∈ (chartAt ℝ t).target) (r : ℝ) (hr : 0 < r)
    (hR : r < tubeRadius (endKnot (K := K) side)) :
    ∀ v ∈ Metric.closedBall (0 : Model 2) 1,
      axisCoordinates x + r • normalInclusion v ∈
        (uniformEndNormalChart G side c t).chart.source := by
  intro v hv
  have hvnorm : ‖v‖ ≤ 1 := by
    simpa only [Metric.mem_closedBall,dist_zero_right] using hv
  have he : axisCoordinates x + r • normalInclusion v =
      endCoordinateOrder.symm ((x 0,r • v),x 1) := by
    rw [← map_smul normalInclusion r v]
    exact original_normalFiberCoordinates_eq x (r • v)
  apply (uniformEndNormalChart_source_iff G side c t _).mpr
  rw [he]
  change x 0 ∈ (tubeArclengthChart (endKnot (K := K) side) c).target ∧
    x 1 ∈ (chartAt ℝ t).target ∧
    normalRadius (endCoordinateOrder.symm ((x 0,r • v),x 1)) <
      tubeRadius (endKnot (K := K) side)
  refine ⟨h0,h1,?_⟩
  rw [original_normalRadius_eq_norm,endNormalCoordinates_endCoordinateOrder_symm]
  calc
    ‖r • v‖ = r * ‖v‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    _ ≤ r := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hvnorm hr.le
    _ < tubeRadius (endKnot (K := K) side) := hR

end KnotHolonomy.ContractRevision20261025.NativeCanonicalEndUniformChart
