import KnotHolonomy.Dots.Development.SphereIntegration.TubeArclengthMeasure
import KnotHolonomy.Dots.Development.SphereIntegration.TubeHaarNormalization
import Mathlib.MeasureTheory.Group.Measure

/-! Literal normalized longitudinal Haar measure and its genuine local angular chart. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Module Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Unknotting.DiagramEquivalence
attribute [local instance] tubeLongitudeBorel tubeLongitudeBorelSpace
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

def tubeLongitudeHaarMeasure : Measure Circle :=
  Measure.map AddCircle.homeomorphCircle' (AddCircle.haarAddCircle : Measure TubeAngle)

def tubeLongitudeAngularMeasure : Measure Circle :=
  Measure.map AddCircle.homeomorphCircle' (volume : Measure TubeAngle)

/-- Exactly one longitudinal factor2pi converts the fixed Haar probability to angular length. -/
theorem tubeLongitudeAngularMeasure_eq_haar :
    tubeLongitudeAngularMeasure = ENNReal.ofReal (2 * Real.pi) • tubeLongitudeHaarMeasure := by
  rw [tubeLongitudeAngularMeasure, tubeAngle_volume_eq_haar, Measure.map_smul _ AddCircle.homeomorphCircle'.measurable.aemeasurable]
  rfl

theorem tubeAngle_homeomorphCircle_add (a b : TubeAngle) :
    AddCircle.homeomorphCircle' (a + b) =
      AddCircle.homeomorphCircle' a * AddCircle.homeomorphCircle' b := Real.Angle.toCircle_add a b

/-- The literal positive angular cover over one fundamental interval gives actual angular length. -/
theorem tubeAngularCurve_measurePreserving (c : Circle) :
    MeasurePreserving (DiagramReparametrization.angularCurve c)
      ((volume : Measure ℝ).restrict (Ioc (-Real.pi) Real.pi)) tubeLongitudeAngularMeasure := by
  let a : TubeAngle := AddCircle.homeomorphCircle'.symm c
  have hh : MeasurePreserving AddCircle.homeomorphCircle' (volume : Measure TubeAngle)
      tubeLongitudeAngularMeasure := ⟨AddCircle.homeomorphCircle'.measurable, rfl⟩
  have ht := hh.comp (measurePreserving_add_left (volume : Measure TubeAngle) a)
  have hm := ht.comp (AddCircle.measurePreserving_mk (2 * Real.pi) (-Real.pi))
  have hi : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [hi] at hm
  convert! hm using 1
  funext t
  change c * Circle.exp t = AddCircle.homeomorphCircle' (a + (t : TubeAngle))
  rw [tubeAngle_homeomorphCircle_add, AddCircle.homeomorphCircle'_apply_mk]
  rw [show AddCircle.homeomorphCircle' a = c from AddCircle.homeomorphCircle'.apply_symm_apply c]

theorem tubeLongitudeArc_preimage_fundamental (c : Circle) :
    DiagramReparametrization.angularCurve c ⁻¹' tubeLongitudeArc c ∩ Ioc (-Real.pi) Real.pi =
      Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  ext t
  constructor
  · rintro ⟨ht, hlo, hhi⟩
    have ha := (tubeLongitudeAngleChart c).map_source ht
    change Complex.arg (↑(c⁻¹ * (c * Circle.exp t)) : ℂ) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) at ha
    rw [inv_mul_cancel_left, Circle.arg_exp hlo hhi] at ha
    exact ha
  · intro ht
    refine ⟨(tubeLongitudeAngleChart c).map_target ht, ?_, ?_⟩
    · linarith [ht.1, Real.pi_pos]
    · linarith [ht.2, Real.pi_pos]

/-- The actual open arc measure is the pushforward of ordinary real angular measure on its true interval. -/
theorem tubeLongitudeAngularMeasure_restrict_arc (c : Circle) :
    tubeLongitudeAngularMeasure.restrict (tubeLongitudeArc c) =
      Measure.map (DiagramReparametrization.angularCurve c)
        ((volume : Measure ℝ).restrict (Ioo (-(Real.pi / 2)) (Real.pi / 2))) := by
  rw [← (tubeAngularCurve_measurePreserving c).map_eq,
    Measure.restrict_map (DiagramReparametrization.angularCurve_contMDiff c).continuous.measurable
      (tubeLongitudeArc_isOpen c).measurableSet,
    Measure.restrict_restrict ((DiagramReparametrization.angularCurve_contMDiff c).continuous.measurable
      (tubeLongitudeArc_isOpen c).measurableSet), tubeLongitudeArc_preimage_fundamental]

end KnotHolonomy.Dots.Development.SphereIntegration
