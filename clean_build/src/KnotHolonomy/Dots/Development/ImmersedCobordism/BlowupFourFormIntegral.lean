import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupFourFormRatio

/-! # Intrinsic integration of actual local four-forms

The ratio is uniquely characterized by the actual covector equality. The
measure has already proved two-chart equality and explicit null omissions.
Coordinate formulas here require genuine integrability of that ratio.
-/
noncomputable section
open Set Function Filter MeasureTheory Manifold
open scoped Topology ENNReal ContDiff Manifold
set_option maxHeartbeats 1200000
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

def localBlowupIntrinsicIntegral (α : LocalBlowupFourForm) : ℝ :=
  ∫ x : LocalBlowup, localBlowupFourFormRatio x (α x) ∂canonicalLocalBlowupMeasure

def localBlowupFourFormChartCoefficient (α : LocalBlowupFourForm)
    (φ : (ℂ × ℂ) → LocalBlowup) (v : ℂ × ℂ) : ℝ :=
  localBlowupFourFormChart α φ v complexPairRealBasis

theorem localBlowupFourFormChartCoefficient_north (α : LocalBlowupFourForm) (v : ℂ × ℂ) :
    localBlowupFourFormChartCoefficient α northBlowupFrom v =
      localBlowupFourFormRatio (northBlowupFrom v) (α (northBlowupFrom v)) * canonicalBlowupDensity v := by
  have h := congrArg (fun A => (A.compContinuousLinearMap (localBlowupChartTangent northBlowupFrom v)) complexPairRealBasis)
    (localBlowupFourFormRatio_smul (northBlowupFrom v) (α (northBlowupFrom v)))
  change localBlowupFourFormChartCoefficient α northBlowupFrom v =
    localBlowupFourFormRatio (northBlowupFrom v) (α (northBlowupFrom v)) *
      localBlowupFourFormChart canonicalLocalBlowupVolume northBlowupFrom v complexPairRealBasis at h
  rw [canonicalLocalBlowupVolume_north_chart, ContinuousAlternatingMap.smul_apply, complexPairVolume_basis] at h
  simpa only [smul_eq_mul, mul_one] using h

theorem localBlowupFourFormChartCoefficient_south (α : LocalBlowupFourForm) (v : ℂ × ℂ) :
    localBlowupFourFormChartCoefficient α southBlowupFrom v =
      localBlowupFourFormRatio (southBlowupFrom v) (α (southBlowupFrom v)) * canonicalBlowupDensity v := by
  have h := congrArg (fun A => (A.compContinuousLinearMap (localBlowupChartTangent southBlowupFrom v)) complexPairRealBasis)
    (localBlowupFourFormRatio_smul (southBlowupFrom v) (α (southBlowupFrom v)))
  change localBlowupFourFormChartCoefficient α southBlowupFrom v =
    localBlowupFourFormRatio (southBlowupFrom v) (α (southBlowupFrom v)) *
      localBlowupFourFormChart canonicalLocalBlowupVolume southBlowupFrom v complexPairRealBasis at h
  rw [canonicalLocalBlowupVolume_south_chart, ContinuousAlternatingMap.smul_apply, complexPairVolume_basis] at h
  simpa only [smul_eq_mul, mul_one] using h

theorem canonicalBlowup_coordinate_integral (g : (ℂ × ℂ) → ℝ) :
    (∫ v, g v ∂canonicalBlowupCoordinateMeasure) = ∫ v : ℂ × ℂ, canonicalBlowupDensity v * g v := by
  rw [canonicalBlowupCoordinateMeasure,
    integral_withDensity_eq_integral_toReal_smul canonicalBlowupDensity_measurable
      (Filter.Eventually.of_forall (fun v => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [] with v
  rw [ENNReal.toReal_ofReal (canonicalBlowupDensity_pos v).le, smul_eq_mul]

theorem canonicalBlowup_coordinate_integrable (g : (ℂ × ℂ) → ℝ)
    (hg : Integrable g canonicalBlowupCoordinateMeasure) :
    Integrable (fun v : ℂ × ℂ => canonicalBlowupDensity v * g v) := by
  have hi := (integrable_withDensity_iff_integrable_smul' canonicalBlowupDensity_measurable
    (Filter.Eventually.of_forall (fun v => ENNReal.ofReal_lt_top))).mp hg
  apply hi.congr
  filter_upwards [] with v
  rw [ENNReal.toReal_ofReal (canonicalBlowupDensity_pos v).le, smul_eq_mul]

theorem localBlowupFourFormChartCoefficient_north_integrable (α : LocalBlowupFourForm)
    (hα : Integrable (fun x : LocalBlowup => localBlowupFourFormRatio x (α x)) canonicalLocalBlowupMeasure) :
    Integrable (localBlowupFourFormChartCoefficient α northBlowupFrom) := by
  have hn := hα.comp_aemeasurable northBlowupFrom_continuous.measurable.aemeasurable
  have hi := canonicalBlowup_coordinate_integrable _ hn
  apply hi.congr
  filter_upwards [] with v
  rw [localBlowupFourFormChartCoefficient_north, mul_comm]
  rfl

theorem localBlowupFourFormChartCoefficient_south_integrable (α : LocalBlowupFourForm)
    (hα : Integrable (fun x : LocalBlowup => localBlowupFourFormRatio x (α x)) canonicalLocalBlowupMeasure) :
    Integrable (localBlowupFourFormChartCoefficient α southBlowupFrom) := by
  rw [canonicalLocalBlowupMeasure_south] at hα
  have hn := hα.comp_aemeasurable southBlowupFrom_continuous.measurable.aemeasurable
  have hi := canonicalBlowup_coordinate_integrable _ hn
  apply hi.congr
  filter_upwards [] with v
  rw [localBlowupFourFormChartCoefficient_south, mul_comm]
  rfl

theorem localBlowupIntrinsicIntegral_north (α : LocalBlowupFourForm)
    (hα : Integrable (fun x : LocalBlowup => localBlowupFourFormRatio x (α x)) canonicalLocalBlowupMeasure) :
    localBlowupIntrinsicIntegral α = ∫ v : ℂ × ℂ, localBlowupFourFormChartCoefficient α northBlowupFrom v := by
  rw [localBlowupIntrinsicIntegral, canonicalLocalBlowupMeasure,
    integral_map northBlowupFrom_continuous.measurable.aemeasurable hα.aestronglyMeasurable,
    canonicalBlowup_coordinate_integral]
  apply integral_congr_ae
  filter_upwards [] with v
  rw [localBlowupFourFormChartCoefficient_north, mul_comm]

theorem localBlowupIntrinsicIntegral_south (α : LocalBlowupFourForm)
    (hα : Integrable (fun x : LocalBlowup => localBlowupFourFormRatio x (α x)) canonicalLocalBlowupMeasure) :
    localBlowupIntrinsicIntegral α = ∫ v : ℂ × ℂ, localBlowupFourFormChartCoefficient α southBlowupFrom v := by
  rw [canonicalLocalBlowupMeasure_south] at hα
  rw [localBlowupIntrinsicIntegral, canonicalLocalBlowupMeasure_south,
    integral_map southBlowupFrom_continuous.measurable.aemeasurable hα.aestronglyMeasurable,
    canonicalBlowup_coordinate_integral]
  apply integral_congr_ae
  filter_upwards [] with v
  rw [localBlowupFourFormChartCoefficient_south, mul_comm]

end KnotHolonomy.Dots.Development.ImmersedCobordism
