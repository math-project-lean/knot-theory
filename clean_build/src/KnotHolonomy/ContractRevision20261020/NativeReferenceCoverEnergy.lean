import KnotHolonomy.ContractRevision20261020.NativeReferenceCoverCurvature
import KnotHolonomy.ContractRevision20261020.NativeOriginalConeCoverMetric
import KnotHolonomy.ContractRevision20261020.NativeNormalCoverMetricBounds
import KnotHolonomy.ContractRevision20261020.NativeMetricPullbackEnergyBound
import KnotHolonomy.ContractRevision20261020.NativeAdjointScalarEnergy
import KnotHolonomy.ContractRevision20261020.NativeReferenceCurvatureTensor

/-! The SAME original reference curvature has bounded intrinsic scalar
energy throughout genuine normal neighborhoods. The bound comes from
its actual smooth cover curvature and the actual positive covering
metric, and is independent of any preferred-frame measurability. -/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000

namespace KnotHolonomy.ContractRevision20261020.NativeReferenceCoverEnergy
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint
open NativeReferenceCoverCurvature NativeCoverCoefficientCurvature
open NativeOriginalConeCoverMetric NativeNormalCoverMetric NativeNormalCoverMetricRegularity
open NativeNormalCoverMetricBounds NativeMetricPullbackEnergyBound NativeNormalCoverSections
open NativeAdjointScalarEnergy NativeReferenceCurvatureSmoothness

universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
  (S : ASDSetup.Raw.{u} d nu omega) (hS : S.GeometryConditions)

def actualReferenceScalarEnergy (Fref : ASDClosedGraph.TwoForm S.bundle)
    (q : ASDGeometry.Complement S.completion) : ℝ :=
  ‖ASDDomains.nativeTensorCoefficient S.bundle S.adjoint S.metricData.metric
      (fun p => (Fref p).toContinuousMultilinearMap) q‖ ^ 2

theorem actualReferenceScalarEnergy_nonneg (Fref : ASDClosedGraph.TwoForm S.bundle)
    (q : ASDGeometry.Complement S.completion) : 0 ≤ actualReferenceScalarEnergy S Fref q :=
  sq_nonneg _

theorem actualReferenceScalarEnergy_continuous (Fref : ASDClosedGraph.TwoForm S.bundle)
    (hFref : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val Fref) :
    Continuous (actualReferenceScalarEnergy S Fref) := by
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  exact actualAdjointEnergy_continuous S.bundle S.adjoint S.metricData.metric
    ASDDomains.coefficientBasis _ (originalReferenceCurvature_smoothTensor S.bundle
      S.adjoint S.reference S.nativeAdjoint Fref hFref)

include hS in
/-- The original atlas reduction pins this to the SAME normal chart and
the SAME metric used in the geometric input. -/
theorem actualAtlasCover_metric (s : Completion.Surface d)
    (z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart) (v w : Model 4) :
    S.metricData.metric.tensor (coverPoint nu (S.atlas.charts s).chart z)
      (coverTangent nu (S.atlas.charts s).chart z v)
      (coverTangent nu (S.atlas.charts s).chart z w) =
      actualCoverMetricTensor nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) z.val v w := by
  letI := S.completion.ambientCharts; letI := S.completion.ambientManifold
  have hchart := hS.atlasReduction.1 s
  have hCone : ∀ (y : Model 4) (hy : y ∈ (S.atlas.charts s).chart.chart.source)
      (hn : ¬ (y 2 = 0 ∧ y 3 = 0)) (u₁ u₂ : Model 4),
      S.metricData.metric.tensor
        (ASDGeometry.normalChartPoint S.completion (S.atlas.charts s).chart y hy hn)
        (ASDGeometry.normalChartVector S.completion (S.atlas.charts s).chart y hy hn u₁)
        (ASDGeometry.normalChartVector S.completion (S.atlas.charts s).chart y hy hn u₂) =
      ASDGeometry.coneTensor nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) y u₁ u₂ := by
    rw [hchart]
    exact hS.metric.2.1.2.2 s
  have hz := actualOffAxisCover_normalProjection_ne_zero S.completion nu (S.atlas.charts s).chart z
  calc
    _ = ASDGeometry.coneTensor nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) (ASDGeometry.normalUniformizingCoordinates nu z.val)
        (fderiv ℝ (ASDGeometry.normalUniformizingCoordinates nu) z.val v)
        (fderiv ℝ (ASDGeometry.normalUniformizingCoordinates nu) z.val w) := by
      rw [actualCoverTangent_eq_normalChartVector S.completion nu (S.atlas.charts s).chart z v,
        actualCoverTangent_eq_normalChartVector S.completion nu (S.atlas.charts s).chart z w]
      exact hCone _ z.property.1
        (actualOffAxisCover_image_not_axis S.completion nu (S.atlas.charts s).chart z) _ _
    _ = actualCoverMetricExtension nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) z.val v w :=
      actualConeTensor_cover_pullback nu hS.metric.1 _ _ _ _ _ hz
    _ = _ := (actualCoverMetricTensor_apply _ _ _ _ _ _).symm

include hS in
/-- Compact full cover sets may contain axis points. Every off-axis
physical value of the SAME Fref obeys the resulting common scalar bound. -/
theorem actualReferenceScalarEnergy_cover_compact_bound
    (Fref : ASDClosedGraph.TwoForm S.bundle)
    (hFref : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val Fref)
    (s : Completion.Surface d) (P : Set (Model 4)) (hP : IsCompact P)
    (hPsub : P ⊆ ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart) :
    ∃ B : ℝ, 0 ≤ B ∧
      ∀ z : OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart,
        z.val ∈ P → actualReferenceScalarEnergy S Fref (coverPoint nu (S.atlas.charts s).chart z) ≤ B := by
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  obtain ⟨c,hc,hlower⟩ := actualCoverMetricTensor_compact_lower_bound nu
    (S.metricData.surfaceMetrics s) (S.metricData.normalConnections s)
    (hS.metric.2.1.2.1 s) P hP
  obtain ⟨M,hM⟩ := hP.exists_bound_of_continuousOn
    (f := recoveredCoverTensor (referenceCoverCoefficients S hS s))
    ((referenceCoverTensor_contDiffOn S hS s).continuousOn.mono hPsub)
  refine ⟨16 * (max 0 M * (1+c⁻¹)^2)^2,by positivity,?_⟩
  intro z hz
  have hL (v : Model 4) : c * ‖v‖ ^ 2 ≤
      S.metricData.metric.tensor (coverPoint nu (S.atlas.charts s).chart z)
        (coverTangent nu (S.atlas.charts s).chart z v)
        (coverTangent nu (S.atlas.charts s).chart z v) := by
    rw [actualAtlasCover_metric S hS]
    exact hlower z.val hz v
  exact actualTwoTensor_energy_bound_of_pullback S.metricData.metric
    (coverPoint nu (S.atlas.charts s).chart z) AdjointModel ASDDomains.coefficientBasis
    (fun p => (Fref p).toContinuousMultilinearMap)
    (coverTangent nu (S.atlas.charts s).chart z).toLinearMap
    ((S.atlas.charts s).fiberIsometry z)
    (recoveredCoverTensor (referenceCoverCoefficients S hS s) z.val)
    (fun v => recoveredReferenceCoverTensor_eq S.bundle (S.atlas.charts s) S.adjoint
      S.reference S.nativeAdjoint (referenceCoverCoefficients S hS s)
      (referenceCoverCoefficients_condition S hS s) Fref hFref z v)
    c hc hL (max 0 M) ((hM z.val hz).trans (le_max_right _ _))

include hS in
/-- Bounded scalar energy on an actual ambient neighborhood of every
point in an original normal chart. One compact full cover preimage
controls all normal angles and all sheets together. -/
theorem actualReferenceScalarEnergy_normal_neighborhood_bound
    (Fref : ASDClosedGraph.TwoForm S.bundle)
    (hFref : ASDClosedGraph.CurvatureRepresents S.bundle S.reference.val.val Fref)
    (s : Completion.Surface d) (p : Completion.Ambient d)
    (hp : p ∈ (S.atlas.charts s).chart.chart.target) :
    ∃ (V : Set (Completion.Ambient d)) (B : ℝ), IsOpen V ∧ p ∈ V ∧ 0 ≤ B ∧
      ∀ q : ASDGeometry.Complement S.completion, q.val ∈ V → actualReferenceScalarEnergy S Fref q ≤ B := by
  let C := (S.atlas.charts s).chart
  obtain ⟨Q,hQ,hcenter,hQsource⟩ := exists_compact_subset C.chart.open_source (C.chart.map_target hp)
  let P := ASDGeometry.normalUniformizingCoordinates nu ⁻¹' Q
  have hP : IsCompact P := actualNormalUniformizingCoordinates_preimage_isCompact nu Q hQ
  have hPsource : P ⊆ ASDGeometry.uniformizingSource S.completion nu C := fun _ hz => hQsource hz
  obtain ⟨B,hBn,hbound⟩ := actualReferenceScalarEnergy_cover_compact_bound S hS Fref hFref s P hP hPsource
  let V := C.chart '' interior Q
  have hVo : IsOpen V := C.chart.isOpen_image_of_subset_source isOpen_interior
    (interior_subset.trans hQsource)
  refine ⟨V,B,hVo,⟨C.chart.symm p,hcenter,C.chart.right_inv hp⟩,hBn,?_⟩
  intro q hq
  obtain ⟨y,hyQ,hyq⟩ := hq
  have hy : y ∈ C.chart.source := hQsource (interior_subset hyQ)
  have hn : ¬ (y 2 = 0 ∧ y 3 = 0) := by
    intro hn
    have hsurf := (C.surface_iff y hy).mpr hn
    rw [hyq] at hsurf
    exact q.property hsurf
  obtain ⟨z,hzpoint,_⟩ := actualNormalChartPoint_has_coverPoint S.completion nu hS.metric.1 C y hy hn
  have hzcoord : ASDGeometry.normalUniformizingCoordinates nu z.val = y :=
    C.chart.injOn z.property.1 hy (congrArg Subtype.val hzpoint)
  have hzP : z.val ∈ P := by
    change ASDGeometry.normalUniformizingCoordinates nu z.val ∈ Q
    rw [hzcoord]
    exact interior_subset hyQ
  have hzq : coverPoint nu C z = q := hzpoint.trans (Subtype.ext hyq)
  have h := hbound z hzP
  rw [hzq] at h
  exact h

#print axioms actualAtlasCover_metric
#print axioms actualReferenceScalarEnergy_cover_compact_bound
#print axioms actualReferenceScalarEnergy_normal_neighborhood_bound

end KnotHolonomy.ContractRevision20261020.NativeReferenceCoverEnergy
