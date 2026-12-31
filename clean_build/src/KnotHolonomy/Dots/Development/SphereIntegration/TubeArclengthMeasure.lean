import KnotHolonomy.Dots.Development.SphereIntegration.TubeArclengthChart
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Exact one-dimensional arclength change of variables for the actual positive speed density. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Module Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Unknotting.DiagramEquivalence

/-- Canonical Borel structure, used locally without installing a shared Circle instance. -/
abbrev tubeLongitudeBorel : MeasurableSpace Circle := borel Circle
attribute [local instance] tubeLongitudeBorel

theorem tubeLongitudeBorelSpace : BorelSpace Circle := ⟨rfl⟩
attribute [local instance] tubeLongitudeBorelSpace

/-- The actual speed-weighted real angular measure pushes to ordinary arclength Lebesgue measure. -/
theorem tubeArclength_map_speedMeasure (K : Representative) (c : Circle) (a b : ℝ) :
    Measure.map (tubeArclength K c)
      (((volume : Measure ℝ).restrict (Ioo a b)).withDensity
        (fun t => ENNReal.ofReal (tubeAngularSpeed K c t))) =
      (volume : Measure ℝ).restrict (Ioo (tubeArclength K c a) (tubeArclength K c b)) := by
  apply Measure.ext_of_lintegral
  intro G hG
  have hm := (tubeArclength_contDiff K c).continuous.measurable
  have hw := (tubeAngularSpeed_contDiff K c).continuous.measurable.ennreal_ofReal
  rw [lintegral_map hG hm, lintegral_withDensity_eq_lintegral_mul _ hw (show Measurable (fun t => G (tubeArclength K c t)) from hG.comp hm)]
  have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
    (fun t (_ : t ∈ Ioo a b) => (tubeArclength_hasDerivAt K c t).hasDerivWithinAt)
    (tubeArclength_strictMono K c).injective.injOn G
  rw [tubeArclength_image_Ioo K c] at h
  simp only [abs_of_pos (tubeAngularSpeed_pos K c _)] at h
  exact h.symm

theorem tubeArclength_measurePreserving (K : Representative) (c : Circle) (a b : ℝ) :
    MeasurePreserving (tubeArclength K c)
      (((volume : Measure ℝ).restrict (Ioo a b)).withDensity
        (fun t => ENNReal.ofReal (tubeAngularSpeed K c t)))
      ((volume : Measure ℝ).restrict (Ioo (tubeArclength K c a) (tubeArclength K c b))) :=
  ⟨(tubeArclength_contDiff K c).continuous.measurable, tubeArclength_map_speedMeasure K c a b⟩

/-- Literal angular-cover and actual inverse arclength-cover integrals, with no hidden normalization factor. -/
theorem tubeArclength_lintegral_circle (K : Representative) (c : Circle)
    (F : Circle → ENNReal) (hF : Measurable F) :
    (∫⁻ t in Ioo (-(Real.pi / 2)) (Real.pi / 2), ENNReal.ofReal (tubeAngularSpeed K c t) *
      F (DiagramReparametrization.angularCurve c t)) =
      ∫⁻ r in (tubeArclengthChart K c).target, F ((tubeArclengthChart K c).symm r) := by
  have hm := (tubeArclength_contDiff K c).continuous.measurable
  have hi := (tubeArclengthChart_symm_contMDiff K c).continuous.measurable
  have hw := (tubeAngularSpeed_contDiff K c).continuous.measurable.ennreal_ofReal
  have h := congrArg (fun mu : Measure ℝ => ∫⁻ r, F ((tubeArclengthChart K c).symm r) ∂mu)
    (tubeArclength_map_speedMeasure K c (-(Real.pi / 2)) (Real.pi / 2))
  rw [lintegral_map (show Measurable (fun r => F ((tubeArclengthChart K c).symm r)) from hF.comp hi) hm,
    lintegral_withDensity_eq_lintegral_mul _ hw (show Measurable (fun t => F ((tubeArclengthChart K c).symm (tubeArclength K c t))) from (hF.comp hi).comp hm),
    ← tubeArclengthChart_target K c] at h
  have he (t : ℝ) : (tubeArclengthChart K c).symm (tubeArclength K c t) =
      DiagramReparametrization.angularCurve c t := by
    change DiagramReparametrization.angularCurve c
      ((tubeArclengthHomeomorph K c).symm (tubeArclengthHomeomorph K c t)) = _
    rw [(tubeArclengthHomeomorph K c).symm_apply_apply]
  simpa only [he, Pi.mul_apply] using h

end KnotHolonomy.Dots.Development.SphereIntegration
