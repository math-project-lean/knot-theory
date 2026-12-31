import KnotHolonomy.Dots.Development.ImmersedCobordism.MeasureBorelTransport

/-! # Actual north/south transport of each compact local volume measure -/
noncomputable section
open Set Function Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold ENNReal
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

theorem compactFormLocalChart_target_univ (b : Bool) : (compactFormLocalChart b).target = univ := by
  cases b <;> rfl

theorem compactFormLocalChart_inverse_measurableEmbedding (b : Bool) :
    MeasurableEmbedding (compactFormLocalChart b).symm :=
  ((compactFormLocalChart b).symm.isOpenEmbedding (compactFormLocalChart_target_univ b)).measurableEmbedding

theorem canonicalLocalBlowupMeasure_chart (b : Bool) :
    canonicalLocalBlowupMeasure = Measure.map (compactFormLocalChart b).symm canonicalBlowupCoordinateMeasure := by
  cases b
  · rfl
  · exact canonicalLocalBlowupMeasure_south

theorem globalNativeChart_target_iff (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) (v : ℂ × ℂ) :
    v ∈ (globalCompactFormNativeChart d y b).target ↔ (compactFormLocalChart b).symm v ∈ globalLocalOpen d y := by
  constructor
  · intro hv
    have he : ((globalCompactFormRestrictedChart d y b).symm v).val = (compactFormLocalChart b).symm v :=
      OpenPartialHomeomorph.subtypeRestr_symm_apply _ _ hv
    rw [← he]
    exact ((globalCompactFormRestrictedChart d y b).symm v).property
  · intro hv
    have ht : v ∈ (compactFormLocalChart b).target := by rw [compactFormLocalChart_target_univ]; exact mem_univ _
    have hs := (compactFormLocalChart b).map_subtype_source ⟨globalExceptionalLocal d y (northSphere 0)⟩
      (x := (⟨(compactFormLocalChart b).symm v,hv⟩ : globalLocalOpen d y)) ((compactFormLocalChart b).map_target ht)
    rw [(compactFormLocalChart b).right_inv ht] at hs
    exact hs

def globalSiteCoordinateDomain (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) : Set (ℂ × ℂ) :=
  (compactFormLocalChart b).symm ⁻¹' (globalLocalOpen d y)

theorem globalSiteCoordinateDomain_eq_target (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :
    globalSiteCoordinateDomain d y b = (globalCompactFormNativeChart d y b).target := by
  ext v
  exact (globalNativeChart_target_iff d y b v).symm

def globalSiteCoordinateParameter (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :
    globalSiteCoordinateDomain d y b → GlobalBlowup d :=
  globalLocalSiteInclusion d y ∘ measureRestrictedMap (compactFormLocalChart b).symm (globalLocalOpen d y)

theorem globalSiteCoordinateParameter_measurableEmbedding (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :
    MeasurableEmbedding (globalSiteCoordinateParameter d y b) :=
  (globalLocalSiteInclusion_isOpenEmbedding d y).measurableEmbedding.comp
    (measureRestrictedMap_measurableEmbedding _ (compactFormLocalChart_inverse_measurableEmbedding b) _
      (globalLocalOpen d y).isOpen.measurableSet)

theorem globalSiteCoordinateParameter_eq_inverse (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool)
    (v : globalSiteCoordinateDomain d y b) :
    globalSiteCoordinateParameter d y b v = (globalCompactFormNativeChart d y b).symm v.val := by
  have hv : v.val ∈ (globalCompactFormNativeChart d y b).target :=
    (globalNativeChart_target_iff d y b v.val).mpr v.property
  rw [globalCompactFormNativeChart_inverse]
  change globalLocalSiteInclusion d y ⟨(compactFormLocalChart b).symm v.val,v.property⟩ = _
  congr 1
  apply Subtype.ext
  exact (OpenPartialHomeomorph.subtypeRestr_symm_apply _ _ hv).symm

def globalSiteCoordinateWeight (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) (v : ℂ × ℂ) : ℝ≥0∞ :=
  ENNReal.ofReal (localBlowupVolumeWeight (globalFormCutoffParameter d y) ((compactFormLocalChart b).symm v))

theorem globalSiteCoordinateWeight_measurable (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :
    Measurable (globalSiteCoordinateWeight d y b) :=
  (((localBlowupVolumeWeight_smooth _).comp (compactFormLocalChart_inverse_smooth b)).continuous.measurable).ennreal_ofReal

/-- The same actual site measure has either full native-coordinate representation. -/
theorem globalSiteVolumeMeasure_chart (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :
    globalSiteVolumeMeasure d y = Measure.map (globalSiteCoordinateParameter d y b)
      ((canonicalBlowupCoordinateMeasure.withDensity (globalSiteCoordinateWeight d y b)).comap
        (Subtype.val : globalSiteCoordinateDomain d y b → ℂ × ℂ)) := by
  let w : LocalBlowup → ℝ≥0∞ := fun x => ENNReal.ofReal (localBlowupVolumeWeight (globalFormCutoffParameter d y) x)
  have hw : Measurable w := (localBlowupVolumeWeight_smooth _).continuous.measurable.ennreal_ofReal
  have hU : MeasurableSet (globalLocalOpen d y : Set LocalBlowup) := (globalLocalOpen d y).isOpen.measurableSet
  have hφ := compactFormLocalChart_inverse_measurableEmbedding b
  have hs : globalSiteVolumeMeasure d y = Measure.map (globalLocalSiteInclusion d y)
      ((canonicalLocalBlowupMeasure.withDensity w).comap (Subtype.val : globalLocalOpen d y → LocalBlowup)) := by
    have ht : (canonicalLocalBlowupMeasure.withDensity w).comap (Subtype.val : globalLocalOpen d y → LocalBlowup) =
        (globalLocalVolumeMeasure d y).withDensity (fun x => w x.val) :=
      measureSubtype_weighted_comap canonicalLocalBlowupMeasure (globalLocalOpen d y) hU w
    rw [ht]
    rfl
  have hr : (Measure.map (compactFormLocalChart b).symm
      (canonicalBlowupCoordinateMeasure.withDensity (w ∘ (compactFormLocalChart b).symm))).comap
        (Subtype.val : globalLocalOpen d y → LocalBlowup) =
      Measure.map (measureRestrictedMap (compactFormLocalChart b).symm (globalLocalOpen d y))
        ((canonicalBlowupCoordinateMeasure.withDensity (w ∘ (compactFormLocalChart b).symm)).comap
          (Subtype.val : globalSiteCoordinateDomain d y b → ℂ × ℂ)) :=
    measure_comap_map_restrict _ hφ _ _ hU
  rw [hs, canonicalLocalBlowupMeasure_chart b, measureEmbedding_weighted_map _ hφ _ w hw, hr,
    Measure.map_map (globalLocalSiteInclusion_isOpenEmbedding d y).continuous.measurable
      (measureRestrictedMap_measurableEmbedding _ hφ _ hU).measurable]
  rfl

end KnotHolonomy.Dots.Development.ImmersedCobordism
