import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalSiteMeasureIntegral

/-! # Actual agreement of the full reference measure with both native volume charts -/
noncomputable section
open Set Function Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold ENNReal
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

theorem globalReferenceMeasure_native_restrict (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :
    (globalReferenceMeasure d).restrict (globalCompactFormNativeChart d y b).source =
      (globalRegularBlowdownMeasure d).restrict (globalCompactFormNativeChart d y b).source + globalSiteVolumeMeasure d y := by
  have hs : ((∑ j : ActualDoublePoint d, globalSiteVolumeMeasure d j)).restrict
      (globalCompactFormNativeChart d y b).source =
      (globalSiteVolumeMeasure d y).restrict (globalCompactFormNativeChart d y b).source := by
    apply Measure.ext
    intro S hS
    rw [Measure.restrict_apply hS, Measure.restrict_apply hS, Measure.finsetSum_apply]
    apply Finset.sum_eq_single y
    · intro j _ hj
      exact measure_mono_null inter_subset_right (globalSiteVolumeMeasure_other_native_zero d y j hj.symm b)
    · simp
  rw [globalReferenceMeasure, Measure.restrict_add, hs, globalSiteVolumeMeasure_native_restrict]

theorem globalReferenceMeasure_native_lintegral (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool)
    (f : GlobalBlowup d → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ q in (globalCompactFormNativeChart d y b).source, f q ∂globalReferenceMeasure d) =
      ∫⁻ v in (globalCompactFormNativeChart d y b).target, ENNReal.ofReal (globalReferenceNativeDensity d y b v) *
        f ((globalCompactFormNativeChart d y b).symm v) := by
  rw [globalReferenceMeasure_native_restrict, lintegral_add_measure,
    globalRegularBlowdownMeasure_native_lintegral, globalSiteVolumeMeasure_native_lintegral d y b f]
  have hφ : AEMeasurable (globalCompactFormNativeChart d y b).symm
      (volume.restrict (globalCompactFormNativeChart d y b).target) :=
    (globalCompactFormNativeChart d y b).continuousOn_symm.aemeasurable
      (globalCompactFormNativeChart d y b).open_target.measurableSet
  have hg : AEMeasurable (fun v => f ((globalCompactFormNativeChart d y b).symm v))
      (volume.restrict (globalCompactFormNativeChart d y b).target) := hf.comp_aemeasurable hφ
  have hβ : Measurable (fun v => ENNReal.ofReal (globalNativeAttachmentJacobian d y b v * Complex.normSq v.2)) :=
    ((globalNativeAttachmentJacobian_smooth d y b).mul (complex_normSq_smooth.comp contDiff_snd)).continuous.measurable.ennreal_ofReal
  have hβf : AEMeasurable (fun v => ENNReal.ofReal (globalNativeAttachmentJacobian d y b v * Complex.normSq v.2) *
      f ((globalCompactFormNativeChart d y b).symm v))
        (volume.restrict (globalCompactFormNativeChart d y b).target) := hβ.aemeasurable.mul hg
  have hsum := lintegral_add_left' hβf (fun v =>
    ENNReal.ofReal (localBlowupVolumeWeight (globalFormCutoffParameter d y) ((compactFormLocalChart b).symm v) *
      canonicalBlowupDensity v) * f ((globalCompactFormNativeChart d y b).symm v))
  apply hsum.symm.trans
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (globalCompactFormNativeChart d y b).open_target.measurableSet] with v hv
  rw [globalReferenceNativeDensity, ENNReal.ofReal_add
    (mul_nonneg (globalNativeAttachmentJacobian_pos d y b v hv).le (Complex.normSq_nonneg _))
    (mul_nonneg (localBlowupVolumeWeight_bounds _ _).1 (canonicalBlowupDensity_pos v).le), add_mul]

/-- The nonnegative density here is exactly the actual globally oriented four-volume coefficient. -/
theorem globalReferenceMeasure_native_volume_lintegral (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool)
    (f : GlobalBlowup d → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ q in (globalCompactFormNativeChart d y b).source, f q ∂globalReferenceMeasure d) =
      ∫⁻ v in (globalCompactFormNativeChart d y b).target,
        ENNReal.ofReal (globalFourFormNativeCoefficient d (globalReferenceFourVolume d)
          (globalCompactFormNativeChart d y b) v) * f ((globalCompactFormNativeChart d y b).symm v) := by
  rw [globalReferenceMeasure_native_lintegral d y b f hf]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (globalCompactFormNativeChart d y b).open_target.measurableSet] with v hv
  rw [globalFourFormNativeCoefficient, globalReferenceFourVolume_native_chart d y b v hv,
    ContinuousAlternatingMap.smul_apply, complexPairVolume_basis, smul_eq_mul, mul_one]

end KnotHolonomy.Dots.Development.ImmersedCobordism
