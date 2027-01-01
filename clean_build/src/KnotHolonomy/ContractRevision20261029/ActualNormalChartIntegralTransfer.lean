import KnotHolonomy.ContractRevision20261029.ActualNormalChartSignedThom

/-!
Exact integral and TWO-WAY integrability transfer for the SAME original
normal chart and SAME original physical measure. The inverse chart on its
actual target is a measurable embedding. Consequently these statements
hold for every scalar function, with no assumed measurability/integrability
conclusion. The actual positive surface-metric density is retained.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDGeometry
open KnotHolonomy.ContractRevision20261020.NativeRiemannianPartialChartMeasure
open KnotHolonomy.ContractRevision20261020.NativeNormalComplementChart
open KnotHolonomy.ContractRevision20261020.NativeNormalChartVolume
open KnotHolonomy.ContractRevision20261029.OriginalWeightAxisPhysicalMeasure

namespace KnotHolonomy.ContractRevision20261029.ActualNormalChartIntegralTransfer
variable {K : Representative} {d : ImmersedDisk K} (G : Geometry d)
local instance : MeasurableSpace (Complement G) := borel (Complement G)
local instance : BorelSpace (Complement G) := ⟨rfl⟩

theorem inverseChart_target_measurableEmbedding
    (e : OpenPartialHomeomorph (Model 4) (Complement G)) :
    MeasurableEmbedding (fun q : e.target => e.symm q.val) := by
  exact (MeasurableEmbedding.subtype_coe e.open_source.measurableSet).comp
    e.toHomeomorphSourceTarget.symm.toMeasurableEquiv.measurableEmbedding

theorem actualPartialChartMeasure_eq_target_subtype_map
    (mu : VolumeMeasure G) (e : OpenPartialHomeomorph (Model 4) (Complement G)) :
    actualPartialChartMeasure G mu e =
      Measure.map (fun q : e.target => e.symm q.val) (Measure.comap Subtype.val mu) := by
  have he : AEMeasurable e.symm
      (Measure.map (Subtype.val : e.target → Complement G) (Measure.comap Subtype.val mu)) := by
    rw [map_comap_subtype_coe e.open_target.measurableSet]
    exact e.continuousOn_invFun.aemeasurable e.open_target.measurableSet
  rw [actualPartialChartMeasure, ← map_comap_subtype_coe e.open_target.measurableSet,
    AEMeasurable.map_map_of_aemeasurable he measurable_subtype_coe.aemeasurable]
  rfl

theorem actualPartialChartMeasure_restrict_source
    (mu : VolumeMeasure G) (e : OpenPartialHomeomorph (Model 4) (Complement G)) :
    (actualPartialChartMeasure G mu e).restrict e.source = actualPartialChartMeasure G mu e := by
  apply Measure.restrict_eq_self_of_ae_mem
  rw [actualPartialChartMeasure_eq_target_subtype_map]
  apply (ae_map_iff (inverseChart_target_measurableEmbedding G e).measurable.aemeasurable
    e.open_source.measurableSet).mpr
  exact Eventually.of_forall (fun q => e.map_target q.property)

/-- No measurability hypothesis on f is needed: the actual inverse-chart
map restricted to its genuine target is a measurable embedding. -/
theorem actualPartialChartMeasure_integrable_iff
    (mu : VolumeMeasure G) (e : OpenPartialHomeomorph (Model 4) (Complement G))
    (f : Model 4 → ℝ) :
    Integrable f (actualPartialChartMeasure G mu e) ↔
      IntegrableOn (fun q => f (e.symm q)) e.target mu := by
  rw [actualPartialChartMeasure_eq_target_subtype_map,
    (inverseChart_target_measurableEmbedding G e).integrable_map_iff,
    integrableOn_iff_comap_subtypeVal e.open_target.measurableSet]
  rfl

theorem actualPartialChartMeasure_integral
    (mu : VolumeMeasure G) (e : OpenPartialHomeomorph (Model 4) (Complement G))
    (f : Model 4 → ℝ) :
    (∫ z, f z ∂actualPartialChartMeasure G mu e) = ∫ q in e.target, f (e.symm q) ∂mu := by
  rw [actualPartialChartMeasure_eq_target_subtype_map,
    (inverseChart_target_measurableEmbedding G e).integral_map]
  exact integral_subtype_comap e.open_target.measurableSet (fun q => f (e.symm q))

variable (nu : ℕ) (hnu : 0 < nu) (D : MetricData G) (hD : ConeNormalForm G nu D)
    (mu : VolumeMeasure G) (hmu : MetricVolumeCondition G D.metric mu)
    (q0 : Complement G) (s : Surface d)
include hnu hD hmu

theorem actualNormalChartMeasure_eq_full_density :
    let e := actualNormalComplementChart G (D.normalCharts s) q0
    actualPartialChartMeasure G mu e =
      (volume.withDensity (fun z => ENNReal.ofReal
        (actualNormalSurfaceDensity nu (D.surfaceMetrics s) z))).restrict e.source := by
  dsimp only
  rw [← actualPartialChartMeasure_restrict_source]
  exact actualNormalChartMeasure_eq G nu hnu D hD mu hmu q0 s

/-- Exact original-measure integrability equivalence, in BOTH directions,
for every scalar function. No density factor or axis behavior is dropped. -/
theorem actualNormalChart_integrable_iff (f : Model 4 → ℝ) :
    let e := actualNormalComplementChart G (D.normalCharts s) q0
    IntegrableOn (fun q => f (e.symm q)) e.target mu ↔
      IntegrableOn (fun z => actualNormalSurfaceDensity nu (D.surfaceMetrics s) z * f z)
        e.source := by
  dsimp only
  let e := actualNormalComplementChart G (D.normalCharts s) q0
  rw [← actualPartialChartMeasure_integrable_iff G mu e f,
    actualNormalChartMeasure_eq_full_density G nu hnu D hD mu hmu q0 s,
    restrict_withDensity e.open_source.measurableSet]
  have hRho : Measurable (fun z => ENNReal.ofReal
      (actualNormalSurfaceDensity nu (D.surfaceMetrics s) z)) :=
    (actualNormalSurfaceDensity_continuous nu (D.surfaceMetrics s)).measurable.ennreal_ofReal
  have h := integrable_withDensity_iff_integrable_smul' (E := ℝ) hRho
    (μ := volume.restrict e.source) (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))
    (g := f)
  simpa only [IntegrableOn, ENNReal.toReal_ofReal
    (actualNormalSurfaceDensity_nonneg nu (D.surfaceMetrics s) _), smul_eq_mul] using h

/-- Actual scalar integral transport, with the exact original cone factor
and original metric density. It is valid without an integrability premise. -/
theorem actualNormalChart_integral (f : Model 4 → ℝ) :
    let e := actualNormalComplementChart G (D.normalCharts s) q0
    (∫ q in e.target, f (e.symm q) ∂mu) =
      ∫ z in e.source, actualNormalSurfaceDensity nu (D.surfaceMetrics s) z * f z := by
  dsimp only
  let e := actualNormalComplementChart G (D.normalCharts s) q0
  rw [← actualPartialChartMeasure_integral G mu e f,
    actualNormalChartMeasure_eq_full_density G nu hnu D hD mu hmu q0 s,
    restrict_withDensity e.open_source.measurableSet]
  have hRho : Measurable (fun z => ENNReal.ofReal
      (actualNormalSurfaceDensity nu (D.surfaceMetrics s) z)) :=
    (actualNormalSurfaceDensity_continuous nu (D.surfaceMetrics s)).measurable.ennreal_ofReal
  have h := integral_withDensity_eq_integral_toReal_smul hRho
    (μ := volume.restrict e.source) (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top)) f
  simpa only [ENNReal.toReal_ofReal
    (actualNormalSurfaceDensity_nonneg nu (D.surfaceMetrics s) _), smul_eq_mul] using h

#print axioms inverseChart_target_measurableEmbedding
#print axioms actualPartialChartMeasure_integrable_iff
#print axioms actualPartialChartMeasure_integral
#print axioms actualNormalChart_integrable_iff
#print axioms actualNormalChart_integral
end KnotHolonomy.ContractRevision20261029.ActualNormalChartIntegralTransfer
end
