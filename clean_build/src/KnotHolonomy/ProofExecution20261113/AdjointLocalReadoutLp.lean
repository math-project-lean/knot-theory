import KnotHolonomy.ProofExecution20261113.MetricVolumeChartRestriction
import KnotHolonomy.ProofExecution20261113.AdjointTensorChartReadout
import KnotHolonomy.ProofExecution20261113.AdjointTensorLocalOperator
import KnotHolonomy.ProofExecution20261113.LocalWeightedMatrixIBP
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
open Set Function Bundle Manifold Module MeasureTheory
open scoped BigOperators Topology ContDiff Manifold InnerProductSpace ENNReal
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofExecution20261113
run_cmd do let e ← IO.getStderr; e.putStrLn "B49:BEGIN:NOT_PASS"; e.flush
namespace KnotHolonomy.ProofExecution20261113.AdjointLocalReadoutLp
universe u

private theorem transport (K : Representative) (d : ImmersedDisk K)
    (G : Completion.Geometry d) (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
    ∀ {r s p : ℕ} (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G)
      (μ : ASDGeometry.VolumeMeasure G), ASDGeometry.MetricVolumeCondition G g μ →
      ∀ (f : Model 4 → EuclideanSpace ℝ (TensorHSReadout.Index 4 r p))
        (h : ASDGeometry.Complement G → EuclideanSpace ℝ (TensorHSReadout.Index 4 s p)),
      AEStronglyMeasurable f (LocalWeightedMatrixIBP.localWeightedVolume
        (AdjointTensorChartReadout.chartDomain E J a) (AdjointCoordinateDensity.density G g a)) →
      MemLp h (2 : ℝ≥0∞) μ →
      (∀ q ∈ ((extChartAt (𝓡 4) a).source ∩ (extChartAt (𝓡 4) a) ⁻¹' (AdjointTensorChartReadout.chartDomain E J a)), ‖f ((extChartAt (𝓡 4) a) q)‖ = ‖h q‖) →
      MemLp f (2 : ℝ≥0∞) (LocalWeightedMatrixIBP.localWeightedVolume
        (AdjointTensorChartReadout.chartDomain E J a) (AdjointCoordinateDensity.density G g a)) ∧
      eLpNorm f (2 : ℝ≥0∞) (LocalWeightedMatrixIBP.localWeightedVolume
        (AdjointTensorChartReadout.chartDomain E J a) (AdjointCoordinateDensity.density G g a)) ≤ eLpNorm h (2 : ℝ≥0∞) μ := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro r s p g a μ hμ f h hf hh hn
  classical
  let U := AdjointTensorChartReadout.chartDomain E J a
  let e := extChartAt (𝓡 4) a
  let D := e.source ∩ e ⁻¹' U
  have hU : IsOpen U := AdjointTensorLocalOperator.chartDomain_isOpen E J a
  have hsub : U ⊆ e.target := fun _ hz => hz.1
  have hD : D = e.source ∩ (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).baseSet := by
    ext q
    constructor
    · rintro ⟨hq, hz⟩
      have hb := hz.2
      change e.symm (e q) ∈ (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).baseSet at hb
      exact ⟨hq, by simpa only [e.left_inv hq] using hb⟩
    · rintro ⟨hq, hb⟩
      refine ⟨hq, e.map_source hq, ?_⟩
      change e.symm (e q) ∈ (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).baseSet
      simpa only [e.left_inv hq] using hb
  have hDm : MeasurableSet D := by
    rw [hD]
    exact ((isOpen_extChartAt_source a).inter
      (trivializationAt ASDAdjoint.AdjointModel (ASDAdjoint.Fiber E) a).open_baseSet).measurableSet
  have he : AEMeasurable e (μ.restrict D) :=
    (MetricVolumeChartRestriction.chart_aemeasurable_restrict_source a μ).mono_set inter_subset_left
  have hm : Measure.map e (μ.restrict D) = LocalWeightedMatrixIBP.localWeightedVolume U (AdjointCoordinateDensity.density G g a) := by
    exact MetricVolumeChartRestriction.metricVolume_map_restrict_open g a μ hμ U hU hsub
  have hfm : AEStronglyMeasurable f (Measure.map e (μ.restrict D)) := by rw [hm]; exact hf
  have hcomp := hfm.comp_aemeasurable he
  have hnr : ∀ᵐ q ∂μ.restrict D, ‖f (e q)‖ = ‖h q‖ := by
    filter_upwards [ae_restrict_mem hDm] with q hq
    exact hn q hq
  have hhr := hh.restrict D
  have hfc : MemLp (f ∘ e) (2 : ℝ≥0∞) (μ.restrict D) :=
    hhr.congr_norm hcomp (hnr.mono fun _ hx => hx.symm)
  constructor
  · rw [← hm]
    exact (memLp_map_measure_iff hfm he).2 hfc
  · calc
      eLpNorm f (2 : ℝ≥0∞) (LocalWeightedMatrixIBP.localWeightedVolume U (AdjointCoordinateDensity.density G g a)) =
          eLpNorm (f ∘ e) (2 : ℝ≥0∞) (μ.restrict D) := by rw [← hm]; exact eLpNorm_map_measure hfm he
      _ = eLpNorm h (2 : ℝ≥0∞) (μ.restrict D) := eLpNorm_congr_norm_ae hcomp hhr.aestronglyMeasurable hnr
      _ ≤ eLpNorm h (2 : ℝ≥0∞) μ := eLpNorm_mono_measure h Measure.restrict_le_self

run_cmd do let e ← IO.getStderr; e.putStrLn "B49:localReadout_memLp_of_old:NOT_PASS"; e.flush
theorem localReadout_memLp_of_old :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ {r s p : ℕ} (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G) (μ : ASDGeometry.VolumeMeasure G), ASDGeometry.MetricVolumeCondition G g μ → ∀ (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel) (b : Module.Basis (Fin s) ℝ ASDAdjoint.AdjointModel), ∀ (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p) (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T), MemLp (fun q => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel g q b (T q)) (2 : ℝ≥0∞) μ → MemLp (AdjointTensorChartReadout.localReadout E J g a bF T) (2 : ℝ≥0∞) (LocalWeightedMatrixIBP.localWeightedVolume (AdjointTensorChartReadout.chartDomain E J a) (AdjointCoordinateDensity.density G g a)) := by
  intro K d G E J
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro r s p g a μ hμ bF b T hT hTlp
  classical
  have hU := AdjointTensorLocalOperator.chartDomain_isOpen E J a
  have hf : AEStronglyMeasurable (AdjointTensorChartReadout.localReadout E J g a bF T)
      (LocalWeightedMatrixIBP.localWeightedVolume (AdjointTensorChartReadout.chartDomain E J a)
        (AdjointCoordinateDensity.density G g a)) := AEStronglyMeasurable.mono_ac (MeasureTheory.withDensity_absolutelyContinuous _ _)
    ((AdjointTensorChartReadout.localReadout_smooth E J g a bF T hT).continuousOn.aestronglyMeasurable hU.measurableSet)
  have hn : ∀ q ∈ ((extChartAt (𝓡 4) a).source ∩ (extChartAt (𝓡 4) a) ⁻¹' (AdjointTensorChartReadout.chartDomain E J a)),
      ‖AdjointTensorChartReadout.localReadout E J g a bF T ((extChartAt (𝓡 4) a) q)‖ =
      ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel g q b (T q)‖ := by
    intro q hq
    let H : ASDGeometry.Complement G → ℝ := fun x =>
      ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel g x b (T x)‖
    have hh := AdjointTensorChartReadout.localReadout_norm_oldCFC E J g a bF b T ((extChartAt (𝓡 4) a) q) hq.2
    change ‖AdjointTensorChartReadout.localReadout E J g a bF T ((extChartAt (𝓡 4) a) q)‖ =
      H ((extChartAt (𝓡 4) a).symm ((extChartAt (𝓡 4) a) q)) at hh
    exact hh.trans (congrArg H ((extChartAt (𝓡 4) a).left_inv hq.1))
  exact (transport K d G E J g a μ hμ _ _ hf hTlp hn).1

run_cmd do let e ← IO.getStderr; e.putStrLn "B49:eLpNorm_localReadout_le_old:NOT_PASS"; e.flush
theorem eLpNorm_localReadout_le_old :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ {r s p : ℕ} (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G) (μ : ASDGeometry.VolumeMeasure G), ASDGeometry.MetricVolumeCondition G g μ → ∀ (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel) (b : Module.Basis (Fin s) ℝ ASDAdjoint.AdjointModel), ∀ (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p) (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T), MemLp (fun q => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel g q b (T q)) (2 : ℝ≥0∞) μ → eLpNorm (AdjointTensorChartReadout.localReadout E J g a bF T) (2 : ℝ≥0∞) (LocalWeightedMatrixIBP.localWeightedVolume (AdjointTensorChartReadout.chartDomain E J a) (AdjointCoordinateDensity.density G g a)) ≤ eLpNorm (fun q => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel g q b (T q)) (2 : ℝ≥0∞) μ := by
  intro K d G E J
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro r s p g a μ hμ bF b T hT hTlp
  classical
  have hU := AdjointTensorLocalOperator.chartDomain_isOpen E J a
  have hf : AEStronglyMeasurable (AdjointTensorChartReadout.localReadout E J g a bF T)
      (LocalWeightedMatrixIBP.localWeightedVolume (AdjointTensorChartReadout.chartDomain E J a)
        (AdjointCoordinateDensity.density G g a)) := AEStronglyMeasurable.mono_ac (MeasureTheory.withDensity_absolutelyContinuous _ _)
    ((AdjointTensorChartReadout.localReadout_smooth E J g a bF T hT).continuousOn.aestronglyMeasurable hU.measurableSet)
  have hn : ∀ q ∈ ((extChartAt (𝓡 4) a).source ∩ (extChartAt (𝓡 4) a) ⁻¹' (AdjointTensorChartReadout.chartDomain E J a)),
      ‖AdjointTensorChartReadout.localReadout E J g a bF T ((extChartAt (𝓡 4) a) q)‖ =
      ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel g q b (T q)‖ := by
    intro q hq
    let H : ASDGeometry.Complement G → ℝ := fun x =>
      ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel g x b (T x)‖
    have hh := AdjointTensorChartReadout.localReadout_norm_oldCFC E J g a bF b T ((extChartAt (𝓡 4) a) q) hq.2
    change ‖AdjointTensorChartReadout.localReadout E J g a bF T ((extChartAt (𝓡 4) a) q)‖ =
      H ((extChartAt (𝓡 4) a).symm ((extChartAt (𝓡 4) a) q)) at hh
    exact hh.trans (congrArg H ((extChartAt (𝓡 4) a).left_inv hq.1))
  exact (transport K d G E J g a μ hμ _ _ hf hTlp hn).2

run_cmd do let e ← IO.getStderr; e.putStrLn "B49:eLpNorm_sub_localReadout_le_old:NOT_PASS"; e.flush
theorem eLpNorm_sub_localReadout_le_old :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d} (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E), letI := G.ambientCharts; letI := G.ambientManifold; letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ {r s p : ℕ} (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G) (μ : ASDGeometry.VolumeMeasure G), ASDGeometry.MetricVolumeCondition G g μ → ∀ (bF : OrthonormalBasis (Fin r) ℝ ASDAdjoint.AdjointModel) (b : Module.Basis (Fin s) ℝ ASDAdjoint.AdjointModel), ∀ (T : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p) (hT : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel T), MemLp (fun q => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel g q b (T q)) (2 : ℝ≥0∞) μ → ∀ (S : CovariantSobolev.Tensor (n := 4) (V := ASDAdjoint.Fiber E) p) (hS : CovariantSobolev.SmoothTensor ASDAdjoint.AdjointModel S), MemLp (fun q => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel g q b (S q)) (2 : ℝ≥0∞) μ → eLpNorm (fun z => (AdjointTensorChartReadout.localReadout E J g a bF T) z - (AdjointTensorChartReadout.localReadout E J g a bF S) z) (2 : ℝ≥0∞) (LocalWeightedMatrixIBP.localWeightedVolume (AdjointTensorChartReadout.chartDomain E J a) (AdjointCoordinateDensity.density G g a)) ≤ eLpNorm (fun q => (fun q => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel g q b (T q)) q - (fun q => CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel g q b (S q)) q) (2 : ℝ≥0∞) μ := by
  intro K d G E J
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro r s p g a μ hμ bF b T hT hTlp
  classical
  intro S hS hSlp
  have hU := AdjointTensorLocalOperator.chartDomain_isOpen E J a
  have hfT : AEStronglyMeasurable (AdjointTensorChartReadout.localReadout E J g a bF T)
      (LocalWeightedMatrixIBP.localWeightedVolume (AdjointTensorChartReadout.chartDomain E J a)
        (AdjointCoordinateDensity.density G g a)) := AEStronglyMeasurable.mono_ac (MeasureTheory.withDensity_absolutelyContinuous _ _)
    ((AdjointTensorChartReadout.localReadout_smooth E J g a bF T hT).continuousOn.aestronglyMeasurable hU.measurableSet)
  have hfS : AEStronglyMeasurable (AdjointTensorChartReadout.localReadout E J g a bF S)
      (LocalWeightedMatrixIBP.localWeightedVolume (AdjointTensorChartReadout.chartDomain E J a)
        (AdjointCoordinateDensity.density G g a)) := AEStronglyMeasurable.mono_ac (MeasureTheory.withDensity_absolutelyContinuous _ _)
    ((AdjointTensorChartReadout.localReadout_smooth E J g a bF S hS).continuousOn.aestronglyMeasurable hU.measurableSet)
  have hn : ∀ q ∈ ((extChartAt (𝓡 4) a).source ∩ (extChartAt (𝓡 4) a) ⁻¹' (AdjointTensorChartReadout.chartDomain E J a)),
      ‖(AdjointTensorChartReadout.localReadout E J g a bF T - AdjointTensorChartReadout.localReadout E J g a bF S) ((extChartAt (𝓡 4) a) q)‖ =
      ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel g q b (T q) - CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel g q b (S q)‖ := by
    intro q hq
    let H : ASDGeometry.Complement G → ℝ := fun x =>
      ‖CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber E) ASDAdjoint.AdjointModel g x b ((T - S) x)‖
    have hh := AdjointTensorChartReadout.localReadout_norm_oldCFC E J g a bF b (T - S) ((extChartAt (𝓡 4) a) q) hq.2
    change ‖AdjointTensorChartReadout.localReadout E J g a bF (T - S) ((extChartAt (𝓡 4) a) q)‖ =
      H ((extChartAt (𝓡 4) a).symm ((extChartAt (𝓡 4) a) q)) at hh
    have hqnorm := hh.trans (congrArg H ((extChartAt (𝓡 4) a).left_inv hq.1))
    simpa only [H, map_sub, Pi.sub_apply] using hqnorm
  exact (transport K d G E J g a μ hμ _ _ (hfT.sub hfS) (hTlp.sub hSlp) hn).2

run_cmd do let e ← IO.getStderr; e.putStrLn "B49:SOURCE_EOF:NOT_PASS"; e.flush
end KnotHolonomy.ProofExecution20261113.AdjointLocalReadoutLp
