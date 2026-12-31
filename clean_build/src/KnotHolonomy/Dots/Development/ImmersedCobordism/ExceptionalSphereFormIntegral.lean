import KnotHolonomy.Dots.Development.ImmersedCobordism.ExceptionalSphereAreaMeasure
import KnotHolonomy.Dots.Development.ImmersedCobordism.ExceptionalSphereFormRatio

/-! # Intrinsic integration of actual top forms on the retained sphere

The scalar is characterized by the actual equality α = scalar • outwardArea.
The measure is proved equal in the two full charts, including their omitted
poles. Both actual form pullback formulas justify the integration convention.
-/
noncomputable section
open Set Function Filter MeasureTheory Manifold
open scoped Topology ENNReal ContDiff Manifold
set_option maxHeartbeats 900000
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

abbrev ExceptionalSphereTwoForm :=
  ∀ s : BlowupSphere, (TangentSpace 𝓘(ℝ, ℂ) s) [⋀^Fin 2]→L[ℝ] ℝ

def exceptionalSphereIntrinsicIntegral (α : ExceptionalSphereTwoForm) : ℝ :=
  ∫ s : BlowupSphere, exceptionalSphereFormRatio s (α s) ∂exceptionalSphereAreaMeasure

def exceptionalSphereFormChartCoefficient (α : ExceptionalSphereTwoForm)
    (φ : ℂ → BlowupSphere) (z : ℂ) : ℝ :=
  ((α (φ z)).compContinuousLinearMap (sphereChartTangent φ z)) ![1,Complex.I]

theorem exceptionalSphereFormChartCoefficient_north (α : ExceptionalSphereTwoForm) (z : ℂ) :
    exceptionalSphereFormChartCoefficient α northSphere z =
      exceptionalSphereFormRatio (northSphere z) (α (northSphere z)) * blowupNormalizedPlanarDensity z := by
  have h := congrArg (fun L => (L.compContinuousLinearMap (sphereChartTangent northSphere z)) ![1,Complex.I])
    (exceptionalSphereFormRatio_smul (northSphere z) (α (northSphere z)))
  change exceptionalSphereFormChartCoefficient α northSphere z =
    exceptionalSphereFormRatio (northSphere z) (α (northSphere z)) *
      exceptionalSphereAreaChart northSphere z ![1,Complex.I] at h
  rw [exceptionalSphereAreaChart_north_apply] at h
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im, one_mul, zero_mul, sub_zero, blowupNormalizedPlanarDensity] using h

theorem exceptionalSphereFormChartCoefficient_south (α : ExceptionalSphereTwoForm) (z : ℂ) :
    exceptionalSphereFormChartCoefficient α southSphere z =
      exceptionalSphereFormRatio (southSphere z) (α (southSphere z)) * blowupNormalizedPlanarDensity z := by
  have h := congrArg (fun L => (L.compContinuousLinearMap (sphereChartTangent southSphere z)) ![1,Complex.I])
    (exceptionalSphereFormRatio_smul (southSphere z) (α (southSphere z)))
  change exceptionalSphereFormChartCoefficient α southSphere z =
    exceptionalSphereFormRatio (southSphere z) (α (southSphere z)) *
      exceptionalSphereAreaChart southSphere z ![1,Complex.I] at h
  rw [exceptionalSphereAreaChart_south_apply] at h
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im, one_mul, zero_mul, sub_zero, blowupNormalizedPlanarDensity] using h

theorem exceptionalSphere_coordinate_integral (g : ℂ → ℝ) :
    (∫ z, g z ∂exceptionalSphereCoordinateMeasure) =
      ∫ z : ℂ, blowupNormalizedPlanarDensity z * g z := by
  rw [exceptionalSphereCoordinateMeasure,
    integral_withDensity_eq_integral_toReal_smul exceptionalSphereAreaDensity_measurable
      (Filter.Eventually.of_forall (fun z => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [] with z
  rw [ENNReal.toReal_ofReal (exceptionalAreaDensity_pos z).le, smul_eq_mul]

/-- All measurable scalar ratios: actual global integral equals actual north-form pullback. -/
theorem exceptionalSphereIntrinsicIntegral_north (α : ExceptionalSphereTwoForm)
    (hα : Measurable (fun s : BlowupSphere => exceptionalSphereFormRatio s (α s))) :
    exceptionalSphereIntrinsicIntegral α = ∫ z : ℂ, exceptionalSphereFormChartCoefficient α northSphere z := by
  rw [exceptionalSphereIntrinsicIntegral, exceptionalSphereAreaMeasure,
    integral_map_of_stronglyMeasurable northSphere_continuous.measurable hα.stronglyMeasurable,
    exceptionalSphere_coordinate_integral]
  apply integral_congr_ae
  filter_upwards [] with z
  rw [exceptionalSphereFormChartCoefficient_north, mul_comm]

/-- The other actual positive chart gives the same intrinsic integral. -/
theorem exceptionalSphereIntrinsicIntegral_south (α : ExceptionalSphereTwoForm)
    (hα : Measurable (fun s : BlowupSphere => exceptionalSphereFormRatio s (α s))) :
    exceptionalSphereIntrinsicIntegral α = ∫ z : ℂ, exceptionalSphereFormChartCoefficient α southSphere z := by
  rw [exceptionalSphereIntrinsicIntegral, exceptionalSphereAreaMeasure_south,
    integral_map_of_stronglyMeasurable southSphere_continuous.measurable hα.stronglyMeasurable,
    exceptionalSphere_coordinate_integral]
  apply integral_congr_ae
  filter_upwards [] with z
  rw [exceptionalSphereFormChartCoefficient_south, mul_comm]

theorem exceptionalSphereAreaMeasure_univ : exceptionalSphereAreaMeasure univ = 1 := by
  rw [exceptionalSphereAreaMeasure, Measure.map_apply northSphere_continuous.measurable MeasurableSet.univ,
    preimage_univ, exceptionalSphereCoordinateMeasure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal blowupNormalizedPlanarDensity_integrable
    (Filter.Eventually.of_forall (fun z => (exceptionalAreaDensity_pos z).le)),
    blowupNormalizedPlanarDensity_integral]
  norm_num

instance exceptionalSphereAreaMeasure_isProbabilityMeasure : IsProbabilityMeasure exceptionalSphereAreaMeasure :=
  ⟨exceptionalSphereAreaMeasure_univ⟩

/-- Normalization of the actual global outward form under its proved intrinsic integral. -/
theorem exceptionalSphereIntrinsicIntegral_area :
    exceptionalSphereIntrinsicIntegral exceptionalSphereAreaForm = 1 := by
  unfold exceptionalSphereIntrinsicIntegral
  simp only [exceptionalSphereFormRatio_area]
  simp

/-- The negative actual form has intrinsic integral -1; no Euler/class identification is used. -/
theorem exceptionalSphereIntrinsicIntegral_neg_area :
    exceptionalSphereIntrinsicIntegral (fun s => (-1 : ℝ) • exceptionalSphereAreaForm s) = -1 := by
  unfold exceptionalSphereIntrinsicIntegral
  simp only [exceptionalSphereFormRatio_smul_area]
  simp

end KnotHolonomy.Dots.Development.ImmersedCobordism
