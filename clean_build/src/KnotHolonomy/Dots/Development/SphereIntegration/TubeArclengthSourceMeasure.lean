import KnotHolonomy.Dots.Development.SphereIntegration.TubeLongitudeMetricMeasure
import KnotHolonomy.Dots.Development.SphereIntegration.RegularTubeSourceMeasure

/-! Actual regular tube product volume in genuine local arclength coordinates. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Module Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotNormalTwoFrame
open KnotHolonomy.Family.KnotTubeMap
attribute [local instance] tubeLongitudeBorel tubeLongitudeBorelSpace
attribute [local instance] nativeTubeSourceBorel nativeTubeSourceBorelSpace
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The literal inverse arclength chart, with the original normal coordinate unchanged. -/
def tubeArclengthSourceParam (K : Representative) (c : Circle) (q : ℝ × E2) : Source :=
  ((tubeArclengthChart K c).symm q.1, q.2)

theorem tubeArclengthSourceParam_continuous (K : Representative) (c : Circle) :
    Continuous (tubeArclengthSourceParam K c) :=
  ((tubeArclengthChart_symm_contMDiff K c).continuous.comp continuous_fst).prodMk continuous_snd

/-- Tonelli expressed against the true longitudinal metric measure. -/
theorem regularTubeSourceMeasure_lintegral_longitudeMetric (K : Representative) (R : ℝ)
    (G : Source → ENNReal) (hG : Measurable G) :
    (∫⁻ x, G x ∂regularTubeSourceMeasure K R) =
      ∫⁻ s, (∫⁻ z in Metric.ball (0 : E2) R, G (s, z)) ∂tubeLongitudeMetricMeasure K := by
  have hg : @Measurable (Circle × E2) ENNReal
      (@Prod.instMeasurableSpace Circle E2 tubeLongitudeBorel inferInstance) inferInstance G :=
    by
      have hm : (@Prod.instMeasurableSpace Circle E2 tubeLongitudeBorel inferInstance) =
          borel (Circle × E2) := @BorelSpace.measurable_eq (Circle × E2) _
            (@Prod.instMeasurableSpace Circle E2 tubeLongitudeBorel inferInstance) (by infer_instance)
      rw [hm]
      exact hG
  have hF : Measurable (fun s : Circle => ∫⁻ z in Metric.ball (0 : E2) R, G (s, z)) :=
    by
      let : MeasurableSpace (Circle × E2) := @Prod.instMeasurableSpace Circle E2 tubeLongitudeBorel inferInstance
      exact hg.lintegral_prod_right'
  rw [tubeLongitudeMetricMeasure_lintegral K _ hF,
    regularTubeSourceMeasure_lintegral_speed K R G hG]

/-- The actual restricted regular measure is ordinary arclength times ordinary normal-plane volume. -/
theorem tubeArclengthSourceParam_map_volume (K : Representative) (c : Circle) (R : ℝ) :
    Measure.map (tubeArclengthSourceParam K c)
      (((volume : Measure ℝ).restrict (tubeArclengthChart K c).target).prod
        ((volume : Measure E2).restrict (Metric.ball 0 R))) =
      (regularTubeSourceMeasure K R).restrict {x : Source | x.1 ∈ tubeLongitudeArc c} := by
  apply Measure.ext_of_lintegral
  intro G hG
  have hU : MeasurableSet {x : Source | x.1 ∈ tubeLongitudeArc c} :=
    (tubeLongitudeArc_isOpen c).preimage continuous_fst |>.measurableSet
  have hg : @Measurable (Circle × E2) ENNReal
      (@Prod.instMeasurableSpace Circle E2 tubeLongitudeBorel inferInstance) inferInstance G :=
    by
      have hm : (@Prod.instMeasurableSpace Circle E2 tubeLongitudeBorel inferInstance) =
          borel (Circle × E2) := @BorelSpace.measurable_eq (Circle × E2) _
            (@Prod.instMeasurableSpace Circle E2 tubeLongitudeBorel inferInstance) (by infer_instance)
      rw [hm]
      exact hG
  have hF : Measurable (fun s : Circle => ∫⁻ z in Metric.ball (0 : E2) R, G (s, z)) :=
    by
      let : MeasurableSpace (Circle × E2) := @Prod.instMeasurableSpace Circle E2 tubeLongitudeBorel inferInstance
      exact hg.lintegral_prod_right'
  rw [lintegral_map hG (tubeArclengthSourceParam_continuous K c).measurable,
    lintegral_prod _ (show Measurable (fun q : ℝ × E2 => G (tubeArclengthSourceParam K c q)) from
      hG.comp (tubeArclengthSourceParam_continuous K c).measurable).aemeasurable,
    ← lintegral_indicator hU,
    regularTubeSourceMeasure_lintegral_longitudeMetric K R _ (hG.indicator hU)]
  have he (s : Circle) :
      (∫⁻ z in Metric.ball (0 : E2) R,
        ({x : Source | x.1 ∈ tubeLongitudeArc c}.indicator G) (s, z)) =
      (tubeLongitudeArc c).indicator (fun s => ∫⁻ z in Metric.ball (0 : E2) R, G (s, z)) s := by
    by_cases hs : s ∈ tubeLongitudeArc c
    · simp [Set.indicator, hs]
    · simp [Set.indicator, hs]
  simp_rw [he]
  rw [lintegral_indicator (tubeLongitudeArc_isOpen c).measurableSet,
    tubeLongitudeMetricMeasure_restrict_arc,
    lintegral_map hF (tubeArclengthChart_symm_contMDiff K c).continuous.measurable]
  rfl

/-- A literal local product change of variables; there is no remaining Haar or cone-degree factor. -/
theorem tubeArclengthSourceParam_measurePreserving (K : Representative) (c : Circle) (R : ℝ) :
    MeasurePreserving (tubeArclengthSourceParam K c)
      (((volume : Measure ℝ).restrict (tubeArclengthChart K c).target).prod
        ((volume : Measure E2).restrict (Metric.ball 0 R)))
      ((regularTubeSourceMeasure K R).restrict {x : Source | x.1 ∈ tubeLongitudeArc c}) :=
  ⟨(tubeArclengthSourceParam_continuous K c).measurable, tubeArclengthSourceParam_map_volume K c R⟩

end KnotHolonomy.Dots.Development.SphereIntegration
