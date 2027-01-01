import KnotHolonomy.ContractRevision20261020.NativeNormalCoverMetricRegularity

/-! The original complement metric, the original coverPoint, and the
original coverTangent satisfy the full covering metric identity. The
normal chart is exactly the chart in the original MetricData. -/
noncomputable section
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeOriginalConeCoverMetric
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Dots.Development.SingularAnalysis.NormalCone
open PositiveWeightSupply NativeNormalCoverMetricCoordinates NativeNormalCoverMetric
open NativeNormalCoverMetricRegularity

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)

theorem actualOffAxisCover_normalProjection_ne_zero (nu : ℕ)
    (C : ASDGeometry.AdaptedNormalChart G)
    (z : ASDAdjoint.OffAxisSource (G := G) nu C) :
    ASDGeometry.normalProjection z.val ≠ 0 := by
  intro hz
  have hy : ASDGeometry.normalProjection (ASDGeometry.normalUniformizingCoordinates nu z.val) = 0 := by
    rw [actualNormalProjection_uniformizing, hz]
    simp [coverMap]
  have hy0 := congrArg (fun w : Model 2 => w 0) hy
  have hy1 := congrArg (fun w : Model 2 => w 1) hy
  have hyN : (ASDGeometry.normalUniformizingCoordinates nu z.val) 2 = 0 ∧
      (ASDGeometry.normalUniformizingCoordinates nu z.val) 3 = 0 := by
    constructor
    · simpa only [actualNormalProjection_coordinates, WithLp.ofLp_toLp,
        Matrix.cons_val_zero, PiLp.zero_apply] using hy0
    · simpa [actualNormalProjection_coordinates] using hy1
  exact z.property.2 ((C.surface_iff _ z.property.1).mpr hyN)

theorem actualOffAxisCover_image_not_axis (nu : ℕ)
    (C : ASDGeometry.AdaptedNormalChart G)
    (z : ASDAdjoint.OffAxisSource (G := G) nu C) :
    ¬ ((ASDGeometry.normalUniformizingCoordinates nu z.val) 2 = 0 ∧
      (ASDGeometry.normalUniformizingCoordinates nu z.val) 3 = 0) := by
  intro h
  exact z.property.2 ((C.surface_iff _ z.property.1).mpr h)

/-- Both sides are tangent vectors at the SAME original physical point.
The identity is the chain rule for the actual normal chart and cover. -/
theorem actualCoverTangent_eq_normalChartVector (nu : ℕ)
    (C : ASDGeometry.AdaptedNormalChart G)
    (z : ASDAdjoint.OffAxisSource (G := G) nu C) (u : Model 4) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ASDAdjoint.coverTangent nu C z u =
      ASDGeometry.normalChartVector G C (ASDGeometry.normalUniformizingCoordinates nu z.val)
        z.property.1 (actualOffAxisCover_image_not_axis G nu C z)
        (fderiv ℝ (ASDGeometry.normalUniformizingCoordinates nu) z.val u) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  have hn := actualOffAxisCover_normalProjection_ne_zero G nu C z
  have hC := (C.smooth.contMDiffAt (C.chart.open_source.mem_nhds z.property.1)).mdifferentiableAt
    (by simp)
  have hf := ((ASDGeometry.normalUniformizingCoordinates_contDiffAt nu hn).contMDiffAt).mdifferentiableAt
    (by simp)
  change (ASDGeometry.inclusionDerivativeInverse G (ASDAdjoint.coverPoint nu C z))
      (mfderiv 𝓘(ℝ,Model 4) (𝓡 4)
        (C.chart ∘ ASDGeometry.normalUniformizingCoordinates nu) z.val
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm u)) =
    (ASDGeometry.inclusionDerivativeInverse G (ASDAdjoint.coverPoint nu C z))
      (mfderiv 𝓘(ℝ,Model 4) (𝓡 4) C.chart
        (ASDGeometry.normalUniformizingCoordinates nu z.val)
        ((NormedSpace.fromTangentSpace (𝕜 := ℝ)
          (ASDGeometry.normalUniformizingCoordinates nu z.val)).symm
          (fderiv ℝ (ASDGeometry.normalUniformizingCoordinates nu) z.val u)))
  apply congrArg (ASDGeometry.inclusionDerivativeInverse G (ASDAdjoint.coverPoint nu C z))
  have h := congrArg (fun L => L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm u))
    (mfderiv_comp z.val hC hf)
  rw [mfderiv_eq_fderiv] at h
  change mfderiv 𝓘(ℝ,Model 4) (𝓡 4)
      (C.chart ∘ ASDGeometry.normalUniformizingCoordinates nu) z.val
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm u) =
    mfderiv 𝓘(ℝ,Model 4) (𝓡 4) C.chart
      (ASDGeometry.normalUniformizingCoordinates nu z.val)
      ((NormedSpace.fromTangentSpace (𝕜 := ℝ)
          (ASDGeometry.normalUniformizingCoordinates nu z.val)).symm
        (fderiv ℝ (ASDGeometry.normalUniformizingCoordinates nu) z.val
          ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val)
            ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z.val).symm u)))) at h
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] using h

/-- The actual global metric pulls back to the already proved smooth
positive tensor on the full uniformizing model. -/
theorem originalConeMetric_cover_pullback (nu : ℕ) (hnu : 0 < nu)
    (D : ASDGeometry.MetricData G) (hD : ASDGeometry.ConeNormalForm G nu D)
    (s : Completion.Surface d)
    (z : ASDAdjoint.OffAxisSource (G := G) nu (D.normalCharts s)) (u v : Model 4) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    D.metric.tensor (ASDAdjoint.coverPoint nu (D.normalCharts s) z)
      (ASDAdjoint.coverTangent nu (D.normalCharts s) z u)
      (ASDAdjoint.coverTangent nu (D.normalCharts s) z v) =
      actualCoverMetricTensor nu (D.surfaceMetrics s) (D.normalConnections s) z.val u v := by
  letI := G.ambientCharts; letI := G.ambientManifold
  have hn := actualOffAxisCover_normalProjection_ne_zero G nu (D.normalCharts s) z
  calc
    _ = ASDGeometry.coneTensor nu (D.surfaceMetrics s) (D.normalConnections s)
        (ASDGeometry.normalUniformizingCoordinates nu z.val)
        (fderiv ℝ (ASDGeometry.normalUniformizingCoordinates nu) z.val u)
        (fderiv ℝ (ASDGeometry.normalUniformizingCoordinates nu) z.val v) := by
      rw [actualCoverTangent_eq_normalChartVector G nu (D.normalCharts s) z u,
        actualCoverTangent_eq_normalChartVector G nu (D.normalCharts s) z v]
      exact hD.2.2 s _ z.property.1 (actualOffAxisCover_image_not_axis G nu (D.normalCharts s) z) _ _
    _ = actualCoverMetricExtension nu (D.surfaceMetrics s) (D.normalConnections s) z.val u v :=
      actualConeTensor_cover_pullback nu hnu _ _ _ _ _ hn
    _ = _ := (actualCoverMetricTensor_apply _ _ _ _ _ _).symm

#print axioms actualCoverTangent_eq_normalChartVector
#print axioms originalConeMetric_cover_pullback

end KnotHolonomy.ContractRevision20261020.NativeOriginalConeCoverMetric
