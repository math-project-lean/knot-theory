import KnotHolonomy.Dots.Development.SphereIntegration.ConeSourceCartesianIntegral

/-! Actual regular product-cover measure on the original circle/normal source, with its exact longitude normalization. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric MeasureTheory
open scoped ENNReal
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap KnotHolonomy.Family.KnotBoundaryTorus KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.ReferenceConnection
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The original angular-circle realization, with the actual E2 normal coordinate unchanged. -/
def tubeHaarCartesianSource (q : TubeAngle × E2) : Source := (AddCircle.homeomorphCircle' q.1, q.2)

theorem tubeHaarCartesianSource_measurable : Measurable tubeHaarCartesianSource :=
  ((AddCircle.homeomorphCircle'.continuous.comp continuous_fst).prodMk continuous_snd).measurable

/-- The genuine regular product-volume longitude density against normalized Haar probability. -/
def regularTubeLongitudeDensity (K : Representative) (s : TubeAngle) : ENNReal :=
  ENNReal.ofReal (2 * Real.pi * tubeLongitudinalSpeed K (AddCircle.homeomorphCircle' s))

theorem regularTubeLongitudeDensity_measurable (K : Representative) : Measurable (regularTubeLongitudeDensity K) :=
  ((((tubeLongitudinalSpeed_continuous K).comp AddCircle.homeomorphCircle'.continuous).const_mul
    (2 * Real.pi)).measurable).ennreal_ofReal

/-- Actual measure on Source: normalized longitude Haar, ordinary E2 ball volume, and true 2pi speed density. -/
def regularTubeSourceMeasure (K : Representative) (R : ℝ) : Measure Source :=
  Measure.map tubeHaarCartesianSource
    (((AddCircle.haarAddCircle : Measure TubeAngle).prod ((volume : Measure E2).restrict (Metric.ball 0 R))).withDensity
      (fun q : TubeAngle × E2 => regularTubeLongitudeDensity K q.1))

/-- Genuine Tonelli formula for the declared regular measure. -/
theorem regularTubeSourceMeasure_lintegral (K : Representative) (R : ℝ)
    (G : Source → ENNReal) (hG : Measurable G) :
    (∫⁻ x, G x ∂regularTubeSourceMeasure K R) =
      ∫⁻ s : TubeAngle, regularTubeLongitudeDensity K s *
        (∫⁻ z in Metric.ball (0 : E2) R, G (AddCircle.homeomorphCircle' s, z)) ∂AddCircle.haarAddCircle := by
  have hw : Measurable (fun q : TubeAngle × E2 => regularTubeLongitudeDensity K q.1) :=
    (regularTubeLongitudeDensity_measurable K).comp measurable_fst
  have hg : Measurable (fun q : TubeAngle × E2 => G (tubeHaarCartesianSource q)) :=
    hG.comp tubeHaarCartesianSource_measurable
  rw [regularTubeSourceMeasure, lintegral_map hG tubeHaarCartesianSource_measurable,
    lintegral_withDensity_eq_lintegral_mul _ hw hg,
    lintegral_prod _ (hw.mul hg).aemeasurable]
  apply lintegral_congr
  intro s
  change (∫⁻ z in Metric.ball (0 : E2) R, regularTubeLongitudeDensity K s * G (AddCircle.homeomorphCircle' s, z)) = _
  exact lintegral_const_mul' (regularTubeLongitudeDensity K s) _ (by exact ENNReal.ofReal_ne_top)

/-- Exactly one 2pi factor remains outside ordinary Cartesian normal-plane volume. -/
theorem regularTubeSourceMeasure_lintegral_speed (K : Representative) (R : ℝ)
    (G : Source → ENNReal) (hG : Measurable G) :
    (∫⁻ x, G x ∂regularTubeSourceMeasure K R) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ s : TubeAngle,
        ENNReal.ofReal (tubeLongitudinalSpeed K (AddCircle.homeomorphCircle' s)) *
          (∫⁻ z in Metric.ball (0 : E2) R, G (AddCircle.homeomorphCircle' s, z)) ∂AddCircle.haarAddCircle := by
  rw [regularTubeSourceMeasure_lintegral K R G hG, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro s
  rw [regularTubeLongitudeDensity, ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * Real.pi)]
  ac_rfl

/-- The true regular product measure is nu times the actual base-cone measure in the inner region. -/
theorem regularTubeSourceMeasure_lintegral_eq_scaled_native (K : Representative) {nu : ℝ} (hnu : 0 < nu)
    {R : ℝ} (hR : R ≤ innerRadius K) (G : Source → ENNReal) (hG : Measurable G) :
    (∫⁻ x, G x ∂regularTubeSourceMeasure K R) = ENNReal.ofReal nu *
      (∫⁻ p in complementTubeBall K R, G (tubeInverse K p) ∂patchedConeMeasure K nu) := by
  rw [regularTubeSourceMeasure_lintegral_speed K R G hG,
    patchedConeMeasure_lintegral_source_haarCartesian K hnu hR G hG]
  have hc (s : TubeAngle) :
      ENNReal.ofReal (tubeLongitudinalSpeed K (AddCircle.homeomorphCircle' s)) =
        ENNReal.ofReal nu * ENNReal.ofReal (tubeLongitudinalSpeed K (AddCircle.homeomorphCircle' s) / nu) := by
    rw [← ENNReal.ofReal_mul hnu.le]
    congr 1
    field_simp [hnu.ne']
  simp_rw [hc]
  rw [show (fun s : TubeAngle => ENNReal.ofReal nu * ENNReal.ofReal
      (tubeLongitudinalSpeed K (AddCircle.homeomorphCircle' s) / nu) *
      (∫⁻ z in Metric.ball (0 : E2) R, G (AddCircle.homeomorphCircle' s, z))) =
    (fun s => ENNReal.ofReal nu * (ENNReal.ofReal
      (tubeLongitudinalSpeed K (AddCircle.homeomorphCircle' s) / nu) *
      (∫⁻ z in Metric.ball (0 : E2) R, G (AddCircle.homeomorphCircle' s, z)))) by funext s; ac_rfl]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  ac_rfl

end KnotHolonomy.Dots.Development.SphereIntegration
