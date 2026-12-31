import KnotHolonomy.Dots.Development.SphereIntegration.TubeArclengthSpatialChart

/-! Actual integrability and Bochner change of variables in the arclength Spatial chart. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap
attribute [local instance] tubeLongitudeBorel tubeLongitudeBorelSpace
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace

/-- Integrability transports through the genuine local chart under actual a.e. strong measurability. -/
theorem tubeArclengthSpatialChart_integrable_iff {V : Type*} [NormedAddCommGroup V]
    (K : Representative) (c : Circle) (R : ℝ) (f : Source → V)
    (hf : AEStronglyMeasurable f
      ((regularTubeSourceMeasure K R).restrict {x : Source | x.1 ∈ tubeLongitudeArc c})) :
    Integrable (f ∘ (tubeArclengthSpatialChart K c).symm)
      (volume.restrict (tubeArclengthSpatialRegion K c R)) ↔
      Integrable f ((regularTubeSourceMeasure K R).restrict {x : Source | x.1 ∈ tubeLongitudeArc c}) :=
  (tubeArclengthSpatialChart_measurePreserving K c R).integrable_comp hf

/-- The literal Bochner coordinate formula, with genuine target integrability retained as a premise and conclusion. -/
theorem tubeArclengthSpatialChart_integral {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (K : Representative) (c : Circle) (R : ℝ) (f : Source → V)
    (hf : Integrable f
      ((regularTubeSourceMeasure K R).restrict {x : Source | x.1 ∈ tubeLongitudeArc c})) :
    Integrable (f ∘ (tubeArclengthSpatialChart K c).symm)
        (volume.restrict (tubeArclengthSpatialRegion K c R)) ∧
      (∫ v in tubeArclengthSpatialRegion K c R, f ((tubeArclengthSpatialChart K c).symm v)) =
        ∫ x in {x : Source | x.1 ∈ tubeLongitudeArc c}, f x ∂regularTubeSourceMeasure K R := by
  have hm := tubeArclengthSpatialChart_measurePreserving K c R
  refine ⟨hm.integrable_comp_of_integrable hf, ?_⟩
  have ha : AEStronglyMeasurable f
      (Measure.map (tubeArclengthSpatialChart K c).symm
        (volume.restrict (tubeArclengthSpatialRegion K c R))) := by
    rw [hm.map_eq]
    exact hf.aestronglyMeasurable
  have h := integral_map hm.measurable.aemeasurable ha
  rw [hm.map_eq] at h
  exact h.symm

end KnotHolonomy.Dots.Development.SphereIntegration
