import KnotHolonomy.ProofExecution20261113.OriginalASDCompletionHasItsActualBorelTangentFrames
import KnotHolonomy.ProofExecution20261113.OriginalASDSamePhysicalComplementCarriesItsMetricAndHodge
import KnotHolonomy.ProofExecution20261113.OriginalASDSamePhysicalMetricKeepsItsConeAndEndNormalForms
import KnotHolonomy.ProofExecution20261113.OriginalASDSamePhysicalMetricKeepsItsActualVolume

noncomputable section
open Bundle Manifold MeasureTheory
open scoped Manifold ContDiff
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredCompletionKeepsItsActualPhysicalMetricData
universe u

/-- The selected completion retains the original metric data and the actual
volume measure, together with the transported Hodge operation. -/
theorem the_same_measured_completion_keeps_the_original_metric_volume_and_hodge :
    ∀ (K : Representative) (d : ImmersedDisk K) (ν : ℕ)
      (G : Completion.Geometry d) (M : ASDGeometry.MetricData G)
      (μ : ASDGeometry.VolumeMeasure G),
      ASDGeometry.MetricConditions G ν M →
      ASDGeometry.MetricVolumeCondition G M.metric μ →
      ∃ (G' : Completion.Geometry d) (M' : ASDGeometry.MetricData G'),
        G'.ambientCharts.atlas = G.ambientCharts.atlas ∧
        G'.surfaceCharts = G.surfaceCharts ∧
        HEq G'.surfaceOrientation G.surfaceOrientation ∧
        G'.complementOpen = G.complementOpen ∧
        (∀ s : Completion.Surface d, (M'.normalCharts s).chart = (M.normalCharts s).chart) ∧
        M'.surfaceMetrics = M.surfaceMetrics ∧
        M'.normalConnections = M.normalConnections ∧
        ASDGeometry.MetricConditions G' ν M' ∧
        ASDGeometry.MetricVolumeCondition G' M'.metric μ ∧
        let E := Model 4
        let P := ASDGeometry.Complement G
        let P' := ASDGeometry.Complement G'
        let D := fun q : P' =>
          @mfderiv ℝ _ E _ _ E _ (𝓡 4) P' (ASDGeometry.complementTopology G')
            (ASDGeometry.complementCharts G') E _ _ E _ (𝓡 4) P
            (ASDGeometry.complementTopology G) (ASDGeometry.complementCharts G) (id : P' → P) q
        (∀ (q : P') (v w : E),
          @SmoothMetric.tensor 4 P' _ (ASDGeometry.complementCharts G') M'.metric q v w =
          @SmoothMetric.tensor 4 P _ (ASDGeometry.complementCharts G) M.metric q (D q v) (D q w)) ∧
        (∀ (q : P') (v : Fin 4 → E),
          ASDGeometry.orientationForm G' q v =
            ASDGeometry.orientationForm G q (fun i => D q (v i))) ∧
        (∀ (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F]
          (q : P') (T : ContinuousAlternatingMap ℝ E F (Fin 2)),
          let H : ContinuousAlternatingMap ℝ E F (Fin 2) := ASDGeometry.hodgeAt G M.metric q T
          (ASDGeometry.hodgeAt G' M'.metric q (T.compContinuousLinearMap (D q)) :
            ContinuousAlternatingMap ℝ E F (Fin 2)) = H.compContinuousLinearMap (D q)) ∧
        letI := G'.ambientCharts
        letI := G'.ambientManifold
        let T := TangentSpace (𝓡 4) (M := P')
        let L := E →L[ℝ] E
        ∀ a : P',
          @Measurable P' L (borel P') (borel L)
            (fun q => ((trivializationAt E T q).continuousLinearMapAt ℝ q).comp
              ((trivializationAt E T a).symmL ℝ q)) ∧
          @Measurable P' L (borel P') (borel L)
            (fun q => ((trivializationAt E T a).continuousLinearMapAt ℝ q).comp
              ((trivializationAt E T q).symmL ℝ q)) := by
  intro K d ν G M μ hGeometry hVolume
  obtain ⟨G', hAtlas, hSurface, hSurfaceOrientation, hComplement, hAmbientOrientation, hReads⟩ :=
    OriginalASDCompletionHasItsActualBorelTangentFrames.the_same_actual_completion_has_borel_tangent_frame_reads
      K d G
  obtain ⟨g', hTensor, hOrientation, hHodge⟩ :=
    OriginalASDSamePhysicalComplementCarriesItsMetricAndHodge.the_same_actual_open_complement_keeps_its_physical_metric_and_hodge.{u}
      K d G G' M.metric hAtlas hAmbientOrientation
  obtain ⟨M', hMetric, hNormalCharts, hSurfaceMetrics, hNormalConnections, hGeometry'⟩ :=
    OriginalASDSamePhysicalMetricKeepsItsConeAndEndNormalForms.the_same_physical_metric_keeps_its_actual_cone_and_end_normal_forms
      K d ν G G' M g' hAtlas hTensor hGeometry
  have hVolume' : ASDGeometry.MetricVolumeCondition G' M'.metric μ := by
    rw [hMetric]
    exact OriginalASDSamePhysicalMetricKeepsItsActualVolume.the_same_physical_metric_keeps_its_actual_volume
      K d G G' M.metric g' μ hAtlas hTensor hVolume
  refine ⟨G', M', hAtlas, hSurface, hSurfaceOrientation, hComplement, hNormalCharts,
    hSurfaceMetrics, hNormalConnections, hGeometry', hVolume', ?_⟩
  dsimp only
  rw [hMetric]
  exact ⟨hTensor, hOrientation, hHodge, hReads⟩

#print axioms the_same_measured_completion_keeps_the_original_metric_volume_and_hodge
end KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredCompletionKeepsItsActualPhysicalMetricData
