import KnotHolonomy.ContractRevision20261020.NativeNormalComplementChart
import KnotHolonomy.ContractRevision20261020.NativeRiemannianPartialChartMeasure
import KnotHolonomy.ContractRevision20261020.NativeEuclideanMetricTensor
import KnotHolonomy.ContractRevision20261020.NativeNormalCoverMetricCoordinates
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! The original Riemannian volume in a normal chart has the exact
surface Gram density divided by the original cone integer. That density
extends continuously to the axis. Consequently normal neighborhoods
have finite original volume even though the axis is removed. -/
noncomputable section
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators ENNReal Matrix
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ContractRevision20261020.NativeNormalChartVolume
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 NativeNormalComplementChart
open NativeRiemannianPartialChartMeasure NativeRiemannianParameterGram
open NativeConeVolumeDeterminant NativeEuclideanMetricTensor NativeNormalCoverMetricCoordinates

def actualNormalSurfaceDensity (nu : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (z : Model 4) : ℝ := Real.sqrt (actualSurfaceGram b z).det / (nu : ℝ)

theorem actualSurfaceGram_continuous (b : SmoothMetric (n := 2) (Model 2)) :
    Continuous (actualSurfaceGram b) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have hbase : Continuous (ASDGeometry.baseCoordinates : Model 4 → Model 2) := by
    have he : (ASDGeometry.baseCoordinates : Model 4 → Model 2) = actualBaseProjection :=
      funext (fun z => (actualBaseProjection_apply z).symm)
    rw [he]
    exact actualBaseProjection.continuous
  have h : Continuous (fun z : Model 4 => actualEuclideanMetricTensor b
      (ASDGeometry.baseCoordinates z) (EuclideanSpace.basisFun (Fin 2) ℝ i)
        (EuclideanSpace.basisFun (Fin 2) ℝ j)) :=
    (actualEuclideanMetricTensor_coefficient_contDiff b i j).continuous.comp hbase
  simpa only [actualEuclideanMetricTensor_apply,actualSurfaceGram] using h

theorem actualNormalSurfaceDensity_continuous (nu : ℕ)
    (b : SmoothMetric (n := 2) (Model 2)) : Continuous (actualNormalSurfaceDensity nu b) :=
  (actualSurfaceGram_continuous b).matrix_det.sqrt.div_const (nu : ℝ)

theorem actualNormalSurfaceDensity_nonneg (nu : ℕ)
    (b : SmoothMetric (n := 2) (Model 2)) (z : Model 4) :
    0 ≤ actualNormalSurfaceDensity nu b z := div_nonneg (Real.sqrt_nonneg _) (Nat.cast_nonneg _)

variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
local instance : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
local instance : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

/-- Exact normal-coordinate volume, using the original metric,
measure, adapted chart, and cone integer. -/
theorem actualNormalChart_measure_image (nu : ℕ) (hnu : 0 < nu)
    (D : ASDGeometry.MetricData G) (hD : ASDGeometry.ConeNormalForm G nu D)
    (μ : ASDGeometry.VolumeMeasure G) (hμ : ASDGeometry.MetricVolumeCondition G D.metric μ)
    (q₀ : ASDGeometry.Complement G) (s : Completion.Surface d)
    (S : Set (Model 4)) (hS : MeasurableSet S)
    (hsub : S ⊆ (actualNormalComplementChart G (D.normalCharts s) q₀).source) :
    μ (actualNormalComplementChart G (D.normalCharts s) q₀ '' S) =
      ∫⁻ z in S, ENNReal.ofReal (actualNormalSurfaceDensity nu (D.surfaceMetrics s) z) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  rw [actualPartialChart_measure_image G D.metric μ hμ
    (actualNormalComplementChart G (D.normalCharts s) q₀)
    (actualNormalComplementChart_contMDiffOn G (D.normalCharts s) q₀) S hS hsub]
  apply setLIntegral_congr_fun hS
  intro z hz
  change ENNReal.ofReal (Real.sqrt (actualParameterGram G D.metric
      (actualNormalComplementChart G (D.normalCharts s) q₀) z).det) =
    ENNReal.ofReal (actualNormalSurfaceDensity nu (D.surfaceMetrics s) z)
  rw [actualNormalComplementChart_gram G nu D hD q₀ s z (hsub hz),
    actualConeGram_sqrt_det nu hnu (D.surfaceMetrics s) (D.normalConnections s) z
      ((mem_actualNormalComplementChart_source G (D.normalCharts s) q₀ z).mp (hsub hz)).2]
  rfl

/-- Every measurable portion of a compact normal-coordinate set has
finite original volume, with no positive distance from the axis required. -/
theorem actualNormalChart_compact_volume_bound (nu : ℕ) (hnu : 0 < nu)
    (D : ASDGeometry.MetricData G) (hD : ASDGeometry.ConeNormalForm G nu D)
    (μ : ASDGeometry.VolumeMeasure G) (hμ : ASDGeometry.MetricVolumeCondition G D.metric μ)
    (q₀ : ASDGeometry.Complement G) (s : Completion.Surface d)
    (C S : Set (Model 4)) (hC : IsCompact C) (hS : MeasurableSet S)
    (hSC : S ⊆ C)
    (hsource : S ⊆ (actualNormalComplementChart G (D.normalCharts s) q₀).source) :
    μ (actualNormalComplementChart G (D.normalCharts s) q₀ '' S) < ⊤ := by
  rw [actualNormalChart_measure_image G nu hnu D hD μ hμ q₀ s S hS hsource]
  have hi : IntegrableOn (actualNormalSurfaceDensity nu (D.surfaceMetrics s)) C :=
    (actualNormalSurfaceDensity_continuous nu (D.surfaceMetrics s)).continuousOn.integrableOn_compact hC
  have hf : ∫⁻ z in C, ENNReal.ofReal
      (actualNormalSurfaceDensity nu (D.surfaceMetrics s) z) < ⊤ :=
    (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall
      (actualNormalSurfaceDensity_nonneg nu (D.surfaceMetrics s)))).mp hi.hasFiniteIntegral
  exact (lintegral_mono_set hSC).trans_lt hf

/-- A genuine ambient neighborhood of every point in an original normal
chart has finite volume after removing the actual surface. -/
theorem actualNormalChart_finite_volume_neighborhood (nu : ℕ) (hnu : 0 < nu)
    (D : ASDGeometry.MetricData G) (hD : ASDGeometry.ConeNormalForm G nu D)
    (μ : ASDGeometry.VolumeMeasure G) (hμ : ASDGeometry.MetricVolumeCondition G D.metric μ)
    (q₀ : ASDGeometry.Complement G) (s : Completion.Surface d)
    (p : Completion.Ambient d) (hp : p ∈ (D.normalCharts s).chart.target) :
    ∃ V : Set (Completion.Ambient d), IsOpen V ∧ p ∈ V ∧
      μ ((Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) ⁻¹' V) < ⊤ := by
  let C := D.normalCharts s
  have hz : C.chart.symm p ∈ C.chart.source := C.chart.map_target hp
  obtain ⟨Q,hQ,hcenter,hQsource⟩ := exists_compact_subset C.chart.open_source hz
  let V : Set (Completion.Ambient d) := C.chart '' interior Q
  have hVo : IsOpen V := C.chart.isOpen_image_of_subset_source isOpen_interior
    (interior_subset.trans hQsource)
  have hpV : p ∈ V := ⟨C.chart.symm p,hcenter,C.chart.right_inv hp⟩
  let e := actualNormalComplementChart G C q₀
  have hsub : (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) ⁻¹' V ⊆
      e '' (Q ∩ e.source) := by
    intro q hq
    obtain ⟨z,hzQ,hzq⟩ := hq
    have hzsource : z ∈ C.chart.source := hQsource (interior_subset hzQ)
    have hzoff : C.chart z ∉ range (Completion.surfaceMap d) := by
      rw [hzq]
      exact q.property
    have hze : z ∈ e.source := by
      rw [actualNormalComplementChart_source]
      exact ⟨hzsource,hzoff⟩
    refine ⟨z,⟨interior_subset hzQ,hze⟩,?_⟩
    exact Subtype.ext ((actualNormalComplementChart_val G C q₀ z hze).trans hzq)
  refine ⟨V,hVo,hpV,(measure_mono hsub).trans_lt ?_⟩
  exact actualNormalChart_compact_volume_bound G nu hnu D hD μ hμ q₀ s Q
    (Q ∩ e.source) hQ (hQ.measurableSet.inter e.open_source.measurableSet)
    inter_subset_left inter_subset_right

#print axioms actualNormalChart_measure_image
#print axioms actualNormalChart_finite_volume_neighborhood

end KnotHolonomy.ContractRevision20261020.NativeNormalChartVolume
