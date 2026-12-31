import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherActualCoverZeroReturn
import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherHodgeLocalFrame
import KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open OriginalASDLinearizationToNativeFredholm OriginalASDDataToCoulombQuotient
open scoped Topology ContDiff Manifold ENNReal BigOperators Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 150000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisMetricRows
universe u v

open private cover_gram_is_metric_gram trace_through_cover axis from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients
open private hodge_in_physical_axes physical_volume_coefficient_in_actual_axes
  native_ambient_inclusion_orientation_ne_zero from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalHodgePreservesItsNativeSmoothTwoForms

/-- The actual cover tangent has exactly the metric matrix of the bundled
full-axis metric used by the original native first-jet formula. No different
existential cover metric is substituted. -/
theorem same_actual_full_axis_cover_metric_is_the_literal_native_metric_gram
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (s : Completion.Surface disk)
      (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart),
      let gc := actualCoverSmoothMetric nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s)
      (fun i j : Fin 4 => S.metricData.metric.tensor
          (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z)
          (ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z (EuclideanSpace.single i 1))
          (ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z (EuclideanSpace.single j 1))) =
        CovariantSobolev.metricGram gc z.val := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro s z gc
  rw [← cover_gram_is_metric_gram]
  funext i j
  rw [original_cover_metric_linear_value]
  exact actual_raw_original_metric_is_same_bundled_cover_pullback S hGeom s z
    (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- The original metric trace of any rank-two tensor has its literal raw
cover row in the same bundled metric, followed by the actual chart fiber
isometry. The statement is pointwise and imposes no frame measurability. -/
theorem same_original_native_trace_has_its_actual_full_axis_matrix_row
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    ∀ (s : Completion.Surface disk)
      (T : ASDAdjoint.CovariantTensor S.bundle 2)
      (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart),
      let C := S.atlas.charts s
      let q := ASDAdjoint.coverPoint nu C.chart z
      let gc := actualCoverSmoothMetric nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s)
      C.fiberIsometry z
        (∑ i : Fin 4, ∑ j : Fin 4,
          (CovariantSobolev.metricGram S.metricData.metric q)⁻¹ i j •
            T q ![CovariantSobolev.tangentFrame q i,CovariantSobolev.tangentFrame q j]) =
        ∑ i : Fin 4, ∑ j : Fin 4,
          (CovariantSobolev.metricGram gc z.val)⁻¹ i j •
            actualOriginalNativeTensorRawCoverRead S.bundle C 2 T z.val
              ![EuclideanSpace.single i 1,EuclideanSpace.single j 1] := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro s T z C q gc
  let e := actualOriginalCoverNativeFrameEquiv S hGeom s z
  have hMetric (a b : Model 4) : originalCoverMetricLinear gc z.val a b =
      S.metricData.metric.tensor q (e a) (e b) := by
    rw [original_cover_metric_linear_value]
    exact (actual_raw_original_metric_is_same_bundled_cover_pullback S hGeom s z a b).symm
  have ht := trace_through_cover S.metricData.metric gc q z.val e hMetric (T q)
  have hc := congrArg (C.fiberIsometry z) ht
  have hRaw (i j : Fin 4) :
      actualOriginalNativeTensorRawCoverRead S.bundle C 2 T z.val
          ![EuclideanSpace.single i 1,EuclideanSpace.single j 1] =
        C.fiberIsometry z (T q ![e (EuclideanSpace.single i 1),e (EuclideanSpace.single j 1)]) := by
    rw [actual_original_native_tensor_raw_cover_read_apply]
    apply congrArg (fun v => C.fiberIsometry z (T q v))
    funext a
    fin_cases a <;> rfl
  simp only [hRaw]
  simpa only [map_sum,map_smul,axis] using hc

/-- The original Hodge star has the literal full-axis metric coefficients
and the actual ambient orientation sign. The sign is retained, rather than
assuming that an arbitrary adapted normal chart is positively oriented. -/
theorem same_original_hodge_has_its_actual_full_axis_metric_and_orientation_row
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (s : Completion.Surface disk)
      (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart),
      let C := S.atlas.charts s
      let q := ASDAdjoint.coverPoint nu C.chart z
      let gc := actualCoverSmoothMetric nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s)
      let dir := fun i : Fin 4 => ASDAdjoint.coverTangent nu C.chart z (EuclideanSpace.single i 1)
      ∀ {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
        (T : TangentSpace (𝓡 4) q [⋀^Fin 2]→L[ℝ] F) (l : Fin 6),
        ASDGeometry.hodgeAt S.completion S.metricData.metric q T
            ![dir (ASDGeometry.pairFirst l),dir (ASDGeometry.pairSecond l)] =
          (if 0 < ASDGeometry.orientationForm S.completion q dir then (1 : ℝ) else -1) •
            ∑ j : Fin 6,
              FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient
                (CovariantSobolev.metricGram gc z.val) l j •
                  T ![dir (ASDGeometry.pairFirst j),dir (ASDGeometry.pairSecond j)] := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro s z C q gc dir F _ _ T l
  let e := actualOriginalCoverNativeFrameEquiv S hGeom s z
  let A : Matrix (Fin 4) (Fin 4) ℝ :=
    fun i j => S.metricData.metric.tensor q (dir i) (dir j)
  have hA : A = CovariantSobolev.metricGram gc z.val :=
    same_actual_full_axis_cover_metric_is_the_literal_native_metric_gram S hGeom s z
  have hPos : A.PosDef := by
    rw [hA]
    exact CFCMetricReadout.metricGram_posDef gc z.val
  have hv := physical_volume_coefficient_in_actual_axes S.completion S.metricData.metric q e hPos
    (native_ambient_inclusion_orientation_ne_zero S.completion q)
  have hh := hodge_in_physical_axes S.completion S.metricData.metric q e T hPos _ hv l
  change ASDGeometry.hodgeAt S.completion S.metricData.metric q T
      ![dir (ASDGeometry.pairFirst l),dir (ASDGeometry.pairSecond l)] =
    (if 0 < ASDGeometry.orientationForm S.completion q dir then (1 : ℝ) else -1) •
      ∑ j : Fin 6, FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient A l j •
        T ![dir (ASDGeometry.pairFirst j),dir (ASDGeometry.pairSecond j)] at hh
  rw [hA] at hh
  exact hh

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisMetricRows
