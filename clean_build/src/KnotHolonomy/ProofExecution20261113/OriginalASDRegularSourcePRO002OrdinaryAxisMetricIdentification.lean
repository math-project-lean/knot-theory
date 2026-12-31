import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002HigherFullAxisMetricRows

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle ContinuousLinearMap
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
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 300000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAxisMetricIdentification
universe u

open private cover_gram_is_metric_gram from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeightedReferenceLaplacianHasItsLiteralFullCoverCoefficients

/-- The parent axis atom's metric extension is uniquely the literal actual
cover metric on the same full uniformizing source. The proof uses its exact
original physical pullback on the dense off-axis locus and continuity. It
also retains equality of the coordinate metric/Gram first derivatives on the
open source; no preferred frame or new measure premise is introduced. -/
theorem same_original_physical_metric_extension_has_the_literal_full_axis_metric_and_first_jets
    {K : Representative} {disk : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk nu omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (s : Completion.Surface disk) (gc : SmoothMetric (Model 4)),
      (∀ (z : ASDAdjoint.OffAxisSource (G := S.completion) nu (S.atlas.charts s).chart)
          (a b : Model 4),
        gc.tensor z.val ((NormedSpace.fromTangentSpace z.val).symm a)
          ((NormedSpace.fromTangentSpace z.val).symm b) =
        S.metricData.metric.tensor (ASDAdjoint.coverPoint nu (S.atlas.charts s).chart z)
          (ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z a)
          (ASDAdjoint.coverTangent nu (S.atlas.charts s).chart z b)) →
      let U := ASDGeometry.uniformizingSource S.completion nu (S.atlas.charts s).chart
      let actual := actualCoverSmoothMetric nu (S.metricData.surfaceMetrics s)
        (S.metricData.normalConnections s) (hGeom.metric.2.1.2.1 s)
      EqOn (originalCoverMetricLinear gc) (originalCoverMetricLinear actual) U ∧
      (∀ x ∈ U, gc.tensor x = actual.tensor x) ∧
      EqOn (CovariantSobolev.metricGram gc) (CovariantSobolev.metricGram actual) U ∧
      EqOn (fderiv ℝ (originalCoverMetricLinear gc))
        (fderiv ℝ (originalCoverMetricLinear actual)) U ∧
      EqOn (fderiv ℝ (CovariantSobolev.metricGram gc))
        (fderiv ℝ (CovariantSobolev.metricGram actual)) U := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro s gc hPhysical U actual
  have hOff : ASDAdjoint.OffAxisSource nu (S.atlas.charts s).chart ⊆
      {x | originalCoverMetricLinear gc x = originalCoverMetricLinear actual x} := by
    intro x hx
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    rw [original_cover_metric_linear_value, original_cover_metric_linear_value]
    exact (hPhysical ⟨x, hx⟩ a b).trans
      (actual_raw_original_metric_is_same_bundled_cover_pullback S hGeom s ⟨x, hx⟩ a b)
  have hClosed : IsClosed
      {x | originalCoverMetricLinear gc x = originalCoverMetricLinear actual x} :=
    isClosed_eq (original_cover_metric_linear_smooth gc).continuous
      (original_cover_metric_linear_smooth actual).continuous
  have hMetric : EqOn (originalCoverMetricLinear gc) (originalCoverMetricLinear actual) U := by
    intro x hx
    exact (closure_minimal hOff hClosed)
      (original_off_axis_cover_dense nu (S.atlas.charts s).chart hx)
  have hTensor (x : Model 4) (hx : x ∈ U) : gc.tensor x = actual.tensor x := by
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    have h := congrArg
      (fun T : Model 4 →L[ℝ] Model 4 →L[ℝ] ℝ =>
        T ((NormedSpace.fromTangentSpace x) a) ((NormedSpace.fromTangentSpace x) b))
      (hMetric hx)
    simpa only [original_cover_metric_linear_value,
      (NormedSpace.fromTangentSpace x).symm_apply_apply] using h
  have hGram : EqOn (CovariantSobolev.metricGram gc) (CovariantSobolev.metricGram actual) U := by
    intro x hx
    rw [← cover_gram_is_metric_gram gc x, ← cover_gram_is_metric_gram actual x, hMetric hx]
  have hOpen : IsOpen U := ASDGeometry.uniformizingSource_isOpen S.completion nu
    (S.atlas.charts s).chart
  refine ⟨hMetric, hTensor, hGram, ?_, ?_⟩
  · intro x hx
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [hOpen.mem_nhds hx] with y hy
    exact hMetric hy
  · intro x hx
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [hOpen.mem_nhds hx] with y hy
    exact hGram hy

-- Exact original definitions needed for the next local Christoffel transport.
-- These are read-only declarations printed from the pinned imported object.
set_option pp.deepTerms true in
#print OriginalASDDataToCoulombQuotient.originalCoverChristoffelLinear
set_option pp.deepTerms true in
#print CovariantSobolev.christoffel
set_option pp.deepTerms true in
#print CovariantSobolev.metricGram
set_option pp.deepTerms true in
#print CovariantSobolev.chartMetric

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryAxisMetricIdentification
