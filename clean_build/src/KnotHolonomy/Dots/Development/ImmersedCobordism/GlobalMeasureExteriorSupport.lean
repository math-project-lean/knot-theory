import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalReferenceMeasureCharts

/-! # Exact vanishing of compact measure corrections on the unchanged exterior -/
noncomputable section
open Set Function Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold ENNReal
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

theorem globalExteriorInclusion_regular (d : ImmersedDisk K) (q : globalExteriorOpen d) :
    globalExteriorInclusion d q ∈ globalRegularSource d := by
  intro h
  exact globalExterior_ne_center d q ⟨q.val.val,h⟩ rfl

theorem globalLocalVolumeWeight_outside_region (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (x : globalLocalOpen d y) (hx : globalLocalSiteInclusion d y x ∉ globalFormSiteRegion d y) :
    localBlowupVolumeWeight (globalFormCutoffParameter d y) x.val = 0 := by
  have h := globalFormSiteInverse_large_outside_region d y _ (globalLocalSiteInclusion_mem_image d y x) hx
  rw [globalFormSiteInverse_inclusion] at h
  apply localBlowupVolumeWeight_outside _ (globalFormCutoffParameter_pos d y)
  rw [blowupPhysicalRadiusSq_eq]
  unfold globalFormCutoffParameter
  have hr := (globalFormSupportRadius_properties d y).1
  nlinarith

theorem globalSiteVolumeMeasure_outside_region (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    globalSiteVolumeMeasure d y (globalFormSiteRegion d y)ᶜ = 0 := by
  have hS : MeasurableSet (globalLocalSiteInclusion d y ⁻¹' (globalFormSiteRegion d y)ᶜ) :=
    (globalLocalSiteInclusion_isOpenEmbedding d y).continuous.measurable
      (globalFormSiteRegion_isCompact d y).isClosed.measurableSet.compl
  rw [globalSiteVolumeMeasure, (globalLocalSiteInclusion_isOpenEmbedding d y).measurableEmbedding.map_apply,
    withDensity_apply _ hS]
  apply (lintegral_congr_ae ?_).trans (lintegral_zero (μ := (globalLocalVolumeMeasure d y).restrict
    (globalLocalSiteInclusion d y ⁻¹' (globalFormSiteRegion d y)ᶜ)))
  filter_upwards [ae_restrict_mem hS] with x hx
  rw [globalLocalVolumeWeight_outside_region d y x hx, ENNReal.ofReal_zero]

theorem globalSiteVolumeMeasure_exterior_zero (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    globalSiteVolumeMeasure d y (globalExteriorImage d) = 0 := by
  apply measure_mono_null _ (globalSiteVolumeMeasure_outside_region d y)
  intro q hq hreg
  exact Set.disjoint_left.mp (globalFormSiteRegion_disjoint_exterior d y) hreg hq

theorem globalReferenceMeasure_exterior_restrict (d : ImmersedDisk K) :
    (globalReferenceMeasure d).restrict (globalExteriorImage d) =
      (globalRegularBlowdownMeasure d).restrict (globalExteriorImage d) := by
  have hs : ((∑ y : ActualDoublePoint d, globalSiteVolumeMeasure d y)).restrict (globalExteriorImage d) = 0 := by
    apply Measure.restrict_eq_zero.mpr
    rw [Measure.finsetSum_apply]
    exact Finset.sum_eq_zero (fun y _ => globalSiteVolumeMeasure_exterior_zero d y)
  rw [globalReferenceMeasure, Measure.restrict_add, hs, add_zero]

end KnotHolonomy.Dots.Development.ImmersedCobordism
