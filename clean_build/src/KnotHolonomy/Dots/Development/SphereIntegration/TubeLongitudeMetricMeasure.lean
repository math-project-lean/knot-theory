import KnotHolonomy.Dots.Development.SphereIntegration.TubeLongitudeHaarChart

/-! The genuine longitudinal metric measure in local arclength coordinates. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Module Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Unknotting.DiagramEquivalence
attribute [local instance] tubeLongitudeBorel tubeLongitudeBorelSpace
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- True speed times actual angular length, on the unchanged Circle. -/
def tubeLongitudeMetricMeasure (K : Representative) : Measure Circle :=
  tubeLongitudeAngularMeasure.withDensity (fun s => ENNReal.ofReal (tubeLongitudinalSpeed K s))

/-- Literal expression against the frozen normalized period2pi Haar probability. -/
theorem tubeLongitudeMetricMeasure_lintegral (K : Representative) (F : Circle → ENNReal) (hF : Measurable F) :
    (∫⁻ s, F s ∂tubeLongitudeMetricMeasure K) =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ a : TubeAngle,
        ENNReal.ofReal (tubeLongitudinalSpeed K (AddCircle.homeomorphCircle' a)) *
          F (AddCircle.homeomorphCircle' a) ∂AddCircle.haarAddCircle := by
  have hw := (tubeLongitudinalSpeed_continuous K).measurable.ennreal_ofReal
  rw [tubeLongitudeMetricMeasure, lintegral_withDensity_eq_lintegral_mul _ hw hF,
    tubeLongitudeAngularMeasure_eq_haar, lintegral_smul_measure, tubeLongitudeHaarMeasure,
    lintegral_map (hw.mul hF) AddCircle.homeomorphCircle'.measurable]
  rfl

/-- The actual metric measure on a genuine longitude arc is ordinary arclength volume under the actual inverse chart. -/
theorem tubeLongitudeMetricMeasure_restrict_arc (K : Representative) (c : Circle) :
    (tubeLongitudeMetricMeasure K).restrict (tubeLongitudeArc c) =
      Measure.map (tubeArclengthChart K c).symm
        ((volume : Measure ℝ).restrict (tubeArclengthChart K c).target) := by
  apply Measure.ext_of_lintegral
  intro F hF
  have hw := (tubeLongitudinalSpeed_continuous K).measurable.ennreal_ofReal
  have hc := (DiagramReparametrization.angularCurve_contMDiff c).continuous.measurable
  have hi := (tubeArclengthChart_symm_contMDiff K c).continuous.measurable
  rw [tubeLongitudeMetricMeasure, restrict_withDensity (tubeLongitudeArc_isOpen c).measurableSet,
    lintegral_withDensity_eq_lintegral_mul _ hw hF, tubeLongitudeAngularMeasure_restrict_arc,
    lintegral_map (hw.mul hF) hc, lintegral_map hF hi]
  exact tubeArclength_lintegral_circle K c F hF

/-- A proved local change of variables, retaining the actual metric measure as the target. -/
theorem tubeArclengthChart_symm_measurePreserving (K : Representative) (c : Circle) :
    MeasurePreserving (tubeArclengthChart K c).symm
      ((volume : Measure ℝ).restrict (tubeArclengthChart K c).target)
      ((tubeLongitudeMetricMeasure K).restrict (tubeLongitudeArc c)) :=
  ⟨(tubeArclengthChart_symm_contMDiff K c).continuous.measurable,
    (tubeLongitudeMetricMeasure_restrict_arc K c).symm⟩

end KnotHolonomy.Dots.Development.SphereIntegration
