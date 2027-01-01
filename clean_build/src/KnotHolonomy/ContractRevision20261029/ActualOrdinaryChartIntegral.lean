import KnotHolonomy.ContractRevision20261029.ActualNormalChartIntegralTransfer

/-! Exact scalar integral transport through the ORIGINAL ordinary chart.
The same physical metric volume is used. No integrability or measurability
assumption on the scalar is needed: restriction to the actual chart makes
the chart a measurable embedding. The positive Gram density is retained. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff ENNReal

namespace KnotHolonomy.ContractRevision20261029.ActualOrdinaryChartIntegral
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDGeometry
open KnotHolonomy.ContractRevision20261020.NativeMetricVolume
open KnotHolonomy.ContractRevision20261020.NativeRiemannianPartialChartMeasure
open KnotHolonomy.ContractRevision20261029.ActualNormalChartIntegralTransfer

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
local instance : MeasurableSpace (Complement G) := borel (Complement G)
local instance : BorelSpace (Complement G) := ⟨rfl⟩

theorem ordinaryChart_partialMeasure (mu : VolumeMeasure G) (a : Complement G) :
    letI := G.ambientCharts
    actualPartialChartMeasure G mu (chartAt (Model 4) a).symm =
      Measure.map (extChartAt (𝓡 4) a) (mu.restrict (extChartAt (𝓡 4) a).source) := by
  letI := G.ambientCharts
  simp only [actualPartialChartMeasure, OpenPartialHomeomorph.symm_symm,
    OpenPartialHomeomorph.symm_target, extChartAt_source]
  rfl

theorem ordinaryChart_integral_map (mu : VolumeMeasure G) (a : Complement G)
    (f : Model 4 → ℝ) :
    letI := G.ambientCharts
    (∫ z, f z ∂Measure.map (extChartAt (𝓡 4) a)
      (mu.restrict (extChartAt (𝓡 4) a).source)) =
      ∫ q in (extChartAt (𝓡 4) a).source, f (extChartAt (𝓡 4) a q) ∂mu := by
  letI := G.ambientCharts
  rw [← ordinaryChart_partialMeasure G mu a,
    actualPartialChartMeasure_integral G mu (chartAt (Model 4) a).symm f]
  simp only [OpenPartialHomeomorph.symm_symm, OpenPartialHomeomorph.symm_target,
    extChartAt_source]
  rfl

theorem ordinaryChart_integrable_map_iff (mu : VolumeMeasure G) (a : Complement G)
    (f : Model 4 → ℝ) :
    letI := G.ambientCharts
    Integrable f (Measure.map (extChartAt (𝓡 4) a)
      (mu.restrict (extChartAt (𝓡 4) a).source)) ↔
      IntegrableOn (fun q => f (extChartAt (𝓡 4) a q))
        (extChartAt (𝓡 4) a).source mu := by
  letI := G.ambientCharts
  rw [← ordinaryChart_partialMeasure G mu a,
    actualPartialChartMeasure_integrable_iff G mu (chartAt (Model 4) a).symm f]
  simp only [OpenPartialHomeomorph.symm_symm, OpenPartialHomeomorph.symm_target,
    extChartAt_source]
  rfl

variable (g : Metric G) (mu : VolumeMeasure G)
  (hmu : MetricVolumeCondition G g mu) (a : Complement G)
include hmu

theorem actualOrdinaryChart_integral (f : Model 4 → ℝ) :
    letI := G.ambientCharts
    (∫ q in (extChartAt (𝓡 4) a).source, f (extChartAt (𝓡 4) a q) ∂mu) =
      ∫ z in (extChartAt (𝓡 4) a).target,
        Real.sqrt (chartMetricGram G g a z).det * f z := by
  letI := G.ambientCharts
  rw [← ordinaryChart_integral_map G mu a f, hmu a,
    restrict_withDensity (isOpen_extChartAt_target (I := 𝓡 4) a).measurableSet]
  have h := integral_withDensity_eq_integral_toReal_smul₀
    (actualChartDensity_aemeasurable G g a)
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) f
  simpa only [ENNReal.toReal_ofReal (Real.sqrt_nonneg _), smul_eq_mul] using h

theorem actualOrdinaryChart_integrable_iff (f : Model 4 → ℝ) :
    letI := G.ambientCharts
    IntegrableOn (fun q => f (extChartAt (𝓡 4) a q))
        (extChartAt (𝓡 4) a).source mu ↔
      IntegrableOn (fun z => Real.sqrt (chartMetricGram G g a z).det * f z)
        (extChartAt (𝓡 4) a).target := by
  letI := G.ambientCharts
  rw [← ordinaryChart_integrable_map_iff G mu a f, hmu a,
    restrict_withDensity (isOpen_extChartAt_target (I := 𝓡 4) a).measurableSet]
  have h := integrable_withDensity_iff_integrable_smul₀'
    (actualChartDensity_aemeasurable G g a)
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) (g := f)
  simpa only [IntegrableOn, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), smul_eq_mul] using h

theorem actualOrdinaryChart_physical_integral (f : Complement G → ℝ) :
    letI := G.ambientCharts
    (∫ q in (extChartAt (𝓡 4) a).source, f q ∂mu) =
      ∫ z in (extChartAt (𝓡 4) a).target,
        Real.sqrt (chartMetricGram G g a z).det * f ((extChartAt (𝓡 4) a).symm z) := by
  letI := G.ambientCharts
  rw [← actualOrdinaryChart_integral G g mu hmu a]
  apply setIntegral_congr_fun (isOpen_extChartAt_source (I := 𝓡 4) a).measurableSet
  intro q hq
  change f q = f ((extChartAt (𝓡 4) a).symm (extChartAt (𝓡 4) a q))
  rw [(extChartAt (𝓡 4) a).left_inv hq]

#print axioms actualOrdinaryChart_integral
#print axioms actualOrdinaryChart_integrable_iff
#print axioms actualOrdinaryChart_physical_integral
end KnotHolonomy.ContractRevision20261029.ActualOrdinaryChartIntegral
end
