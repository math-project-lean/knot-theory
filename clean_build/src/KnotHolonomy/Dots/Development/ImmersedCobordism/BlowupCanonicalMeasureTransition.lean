import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupCanonicalMeasure

/-! # Coordinate independence of the actual local blow-up measure

The north and south definitions agree after the actual change of variables and
explicit removal of their null coordinate planes. No scalar integral is relabeled
as a manifold integral without this coverage argument.
-/
noncomputable section
open Set Function Filter MeasureTheory
open scoped ENNReal Topology
set_option maxHeartbeats 900000
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

theorem canonicalBlowupDensity_ennreal_transition (v : ℂ × ℂ) (hv : v ∈ blowupCanonicalOverlap) :
    ENNReal.ofReal |LinearMap.det (fderiv ℝ blowupChartSwitch v).toLinearMap| *
      ENNReal.ofReal (canonicalBlowupDensity (blowupChartSwitch v)) =
        ENNReal.ofReal (canonicalBlowupDensity v) := by
  rw [abs_of_pos (blowupChartSwitch_real_jacobian_pos v hv),
    ← ENNReal.ofReal_mul (blowupChartSwitch_real_jacobian_pos v hv).le]
  congr 1
  rw [mul_comm]
  exact (canonicalBlowupDensity_transition v hv).symm

theorem canonicalBlowup_chart_lintegral_overlap (f : LocalBlowup → ℝ≥0∞) :
    (∫⁻ v in blowupCanonicalOverlap, ENNReal.ofReal (canonicalBlowupDensity v) * f (northBlowupFrom v)) =
      ∫⁻ v in blowupCanonicalOverlap, ENNReal.ofReal (canonicalBlowupDensity v) * f (southBlowupFrom v) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (ℂ × ℂ)) := by
    change Measure.IsAddHaarMeasure ((volume : Measure ℂ).prod (volume : Measure ℂ))
    infer_instance
  have hchange := lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure (ℂ × ℂ))
    blowupCanonicalOverlap_isOpen.measurableSet
    (fun v hv => ((blowupChartSwitch_hasFDerivAt v hv).restrictScalars ℝ).differentiableAt.hasFDerivAt.hasFDerivWithinAt)
    blowupChartSwitch_injOn (fun v => ENNReal.ofReal (canonicalBlowupDensity v) * f (southBlowupFrom v))
  rw [blowupChartSwitch_image_overlap] at hchange
  rw [hchange]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem blowupCanonicalOverlap_isOpen.measurableSet] with v hv
  rw [southBlowupFrom_switch v hv, ← mul_assoc, canonicalBlowupDensity_ennreal_transition v hv]

/-- Both omitted coordinate planes have zero actual Lebesgue measure. -/
theorem canonicalBlowup_chart_lintegral (f : LocalBlowup → ℝ≥0∞) :
    (∫⁻ v : ℂ × ℂ, ENNReal.ofReal (canonicalBlowupDensity v) * f (northBlowupFrom v)) =
      ∫⁻ v : ℂ × ℂ, ENNReal.ofReal (canonicalBlowupDensity v) * f (southBlowupFrom v) := by
  have h := canonicalBlowup_chart_lintegral_overlap f
  rwa [Measure.restrict_eq_self_of_ae_mem blowupCanonicalOverlap_ae] at h

/-- Equality of two actual measures on the unchanged blow-up, proved from genuine chart data. -/
theorem canonicalLocalBlowupMeasure_south :
    canonicalLocalBlowupMeasure = Measure.map southBlowupFrom canonicalBlowupCoordinateMeasure := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [canonicalLocalBlowupMeasure, lintegral_map hf northBlowupFrom_continuous.measurable,
    lintegral_map hf southBlowupFrom_continuous.measurable]
  rw [canonicalBlowupCoordinateMeasure,
    lintegral_withDensity_eq_lintegral_mul volume (g := fun v => f (northBlowupFrom v)) canonicalBlowupDensity_measurable
      (hf.comp northBlowupFrom_continuous.measurable),
    lintegral_withDensity_eq_lintegral_mul volume (g := fun v => f (southBlowupFrom v)) canonicalBlowupDensity_measurable
      (hf.comp southBlowupFrom_continuous.measurable)]
  exact canonicalBlowup_chart_lintegral f

end KnotHolonomy.Dots.Development.ImmersedCobordism
