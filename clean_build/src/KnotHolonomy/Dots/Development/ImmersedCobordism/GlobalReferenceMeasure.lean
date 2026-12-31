import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupPhysicalLebesgue

/-! # The actual measure assembled from the physical regular term and local volume corrections -/
noncomputable section
open Set Function Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold ENNReal
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

def globalLocalVolumeMeasure (d : ImmersedDisk K) (y : ActualDoublePoint d) : Measure (globalLocalOpen d y) :=
  canonicalLocalBlowupMeasure.comap (Subtype.val : globalLocalOpen d y → LocalBlowup)

def globalSiteVolumeMeasure (d : ImmersedDisk K) (y : ActualDoublePoint d) : Measure (GlobalBlowup d) :=
  Measure.map (globalLocalSiteInclusion d y)
    ((globalLocalVolumeMeasure d y).withDensity (fun x =>
      ENNReal.ofReal (localBlowupVolumeWeight (globalFormCutoffParameter d y) x.val)))

/-- A concrete measure. Its agreement with the actual reference four-volume requires the later chart laws. -/
def globalReferenceMeasure (d : ImmersedDisk K) : Measure (GlobalBlowup d) :=
  globalRegularBlowdownMeasure d + ∑ y : ActualDoublePoint d, globalSiteVolumeMeasure d y

theorem globalLocalVolumeMeasure_map (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    Measure.map (Subtype.val : globalLocalOpen d y → LocalBlowup) (globalLocalVolumeMeasure d y) =
      canonicalLocalBlowupMeasure.restrict (globalLocalOpen d y) := by
  have hm : MeasurableEmbedding (Subtype.val : globalLocalOpen d y → LocalBlowup) :=
    MeasurableEmbedding.subtype_coe (globalLocalOpen d y).isOpen.measurableSet
  rw [globalLocalVolumeMeasure, hm.map_comap, Subtype.range_val]

theorem globalSiteVolumeMeasure_off_image (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    globalSiteVolumeMeasure d y (globalLocalSiteImage d y : Set (GlobalBlowup d))ᶜ = 0 := by
  rw [globalSiteVolumeMeasure, (globalLocalSiteInclusion_isOpenEmbedding d y).measurableEmbedding.map_apply]
  have he : globalLocalSiteInclusion d y ⁻¹' (globalLocalSiteImage d y : Set (GlobalBlowup d))ᶜ = ∅ := by
    ext x
    simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false]
    exact not_not.mpr (globalLocalSiteInclusion_mem_image d y x)
  rw [he, measure_empty]

theorem globalLocalSiteInclusion_regular_iff (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (x : globalLocalOpen d y) :
    globalLocalSiteInclusion d y x ∈ globalRegularSource d ↔ realBlowdown x.val ≠ 0 := by
  constructor
  · exact globalLocal_nonexceptional_off_double d ⟨y,x⟩
  · intro hx hn
    let z : ActualDoublePoint d := ⟨globalLocalMap d ⟨y,x⟩,hn⟩
    have hi : y = z := globalLocal_center_index d ⟨y,x⟩ z rfl
    have hc : globalLocalMap d ⟨y,x⟩ = y.val := (congrArg Subtype.val hi).symm
    have hz := globalLocal_at_center d y x hc
    apply hx
    rw [hz]
    change complexFour (0 : ℂ × ℂ) = 0
    exact map_zero complexFour

theorem globalLocalVolumeMeasure_exceptional_zero (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    globalLocalVolumeMeasure d y {x | realBlowdown x.val = 0} = 0 := by
  have hm : MeasurableEmbedding (Subtype.val : globalLocalOpen d y → LocalBlowup) :=
    MeasurableEmbedding.subtype_coe (globalLocalOpen d y).isOpen.measurableSet
  rw [globalLocalVolumeMeasure, hm.comap_apply]
  apply measure_mono_null _ canonicalLocalBlowupMeasure_exceptional_zero
  rintro x ⟨z,hz,rfl⟩
  exact hz

theorem globalSiteVolumeMeasure_exceptional_zero (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    globalSiteVolumeMeasure d y (globalRegularSource d : Set (GlobalBlowup d))ᶜ = 0 := by
  rw [globalSiteVolumeMeasure, (globalLocalSiteInclusion_isOpenEmbedding d y).measurableEmbedding.map_apply]
  have he : globalLocalSiteInclusion d y ⁻¹' (globalRegularSource d : Set (GlobalBlowup d))ᶜ =
      {x : globalLocalOpen d y | realBlowdown x.val = 0} := by
    ext x
    change (¬ globalLocalSiteInclusion d y x ∈ globalRegularSource d) ↔ realBlowdown x.val = 0
    rw [globalLocalSiteInclusion_regular_iff, not_not]
  rw [he]
  exact withDensity_absolutelyContinuous _ _ (globalLocalVolumeMeasure_exceptional_zero d y)

theorem globalReferenceMeasure_exceptional_zero (d : ImmersedDisk K) :
    globalReferenceMeasure d (globalRegularSource d : Set (GlobalBlowup d))ᶜ = 0 := by
  rw [globalReferenceMeasure, Measure.add_apply, globalRegularBlowdownMeasure_exceptional_zero, zero_add]
  rw [Measure.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro y _
  exact globalSiteVolumeMeasure_exceptional_zero d y

end KnotHolonomy.Dots.Development.ImmersedCobordism
