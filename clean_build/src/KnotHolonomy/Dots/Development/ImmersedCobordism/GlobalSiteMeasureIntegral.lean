import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalSiteMeasureCharts

/-! # Genuine full native integrals and explicit null chart omissions for local corrections -/
noncomputable section
open Set Function Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold ENNReal
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

theorem globalSiteVolumeMeasure_native_lintegral (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (b : Bool) (f : GlobalBlowup d → ℝ≥0∞) :
    (∫⁻ q, f q ∂globalSiteVolumeMeasure d y) =
      ∫⁻ v in (globalCompactFormNativeChart d y b).target,
        ENNReal.ofReal (localBlowupVolumeWeight (globalFormCutoffParameter d y) ((compactFormLocalChart b).symm v) *
          canonicalBlowupDensity v) * f ((globalCompactFormNativeChart d y b).symm v) := by
  rw [globalSiteVolumeMeasure_chart d y b, (globalSiteCoordinateParameter_measurableEmbedding d y b).lintegral_map]
  let g : (ℂ × ℂ) → ℝ≥0∞ := fun v => f ((globalCompactFormNativeChart d y b).symm v)
  have hD : MeasurableSet (globalSiteCoordinateDomain d y b) := by
    rw [globalSiteCoordinateDomain_eq_target]
    exact (globalCompactFormNativeChart d y b).open_target.measurableSet
  have he : (fun v : globalSiteCoordinateDomain d y b => f (globalSiteCoordinateParameter d y b v)) =
      fun v : globalSiteCoordinateDomain d y b => g v.val := by
    funext v
    rw [globalSiteCoordinateParameter_eq_inverse]
  rw [he]
  calc
    _ = ∫⁻ v in globalSiteCoordinateDomain d y b, g v
        ∂canonicalBlowupCoordinateMeasure.withDensity (globalSiteCoordinateWeight d y b) :=
      lintegral_subtype_comap (μ := canonicalBlowupCoordinateMeasure.withDensity (globalSiteCoordinateWeight d y b)) hD g
    _ = ∫⁻ v in globalSiteCoordinateDomain d y b, globalSiteCoordinateWeight d y b v * g v ∂canonicalBlowupCoordinateMeasure :=
      setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable canonicalBlowupCoordinateMeasure
        (globalSiteCoordinateWeight_measurable d y b) g hD
        (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))
    _ = ∫⁻ v in globalSiteCoordinateDomain d y b, ENNReal.ofReal (canonicalBlowupDensity v) *
        (globalSiteCoordinateWeight d y b v * g v) :=
      setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable volume canonicalBlowupDensity_measurable
        (fun v => globalSiteCoordinateWeight d y b v * g v) hD
        (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))
    _ = _ := by
      rw [globalSiteCoordinateDomain_eq_target]
      apply lintegral_congr_ae
      filter_upwards [] with v
      rw [ENNReal.ofReal_mul (localBlowupVolumeWeight_bounds _ _).1]
      change ENNReal.ofReal (canonicalBlowupDensity v) * (globalSiteCoordinateWeight d y b v * g v) =
        (globalSiteCoordinateWeight d y b v * ENNReal.ofReal (canonicalBlowupDensity v)) * g v
      ac_rfl

/-- The other native chart's missing fiber has genuinely zero measure, not assumed coverage. -/
theorem globalSiteVolumeMeasure_native_omission_zero (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :
    globalSiteVolumeMeasure d y (globalCompactFormNativeChart d y b).sourceᶜ = 0 := by
  rw [globalSiteVolumeMeasure_chart d y b, (globalSiteCoordinateParameter_measurableEmbedding d y b).map_apply]
  have he : globalSiteCoordinateParameter d y b ⁻¹' (globalCompactFormNativeChart d y b).sourceᶜ = ∅ := by
    ext v
    change (¬globalSiteCoordinateParameter d y b v ∈ (globalCompactFormNativeChart d y b).source) ↔ False
    rw [globalSiteCoordinateParameter_eq_inverse]
    exact iff_false_intro (not_not.mpr ((globalCompactFormNativeChart d y b).map_target
      ((globalNativeChart_target_iff d y b v.val).mpr v.property)))
  rw [he, measure_empty]

theorem globalSiteVolumeMeasure_native_restrict (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :
    (globalSiteVolumeMeasure d y).restrict (globalCompactFormNativeChart d y b).source = globalSiteVolumeMeasure d y := by
  apply Measure.restrict_eq_self_of_ae_mem
  exact ae_iff.mpr (globalSiteVolumeMeasure_native_omission_zero d y b)

theorem globalSiteVolumeMeasure_other_native_zero (d : ImmersedDisk K) (i j : ActualDoublePoint d) (hij : i ≠ j)
    (b : Bool) : globalSiteVolumeMeasure d j (globalCompactFormNativeChart d i b).source = 0 := by
  apply measure_mono_null _ (globalSiteVolumeMeasure_off_image d j)
  intro q hq hj
  exact Set.disjoint_left.mp (globalLocalSiteImages_disjoint d i j hij)
    (globalCompactFormNativeChart_source_subset d i b hq) hj

end KnotHolonomy.Dots.Development.ImmersedCobordism
