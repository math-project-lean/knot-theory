import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalSquareIntegrability

/-! # Explicit null omitted fibers for the actual full global reference measure -/
noncomputable section
open Set Function Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold ENNReal
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

theorem globalNativeChart_source_iff (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool)
    (q : GlobalBlowup d) (hq : q ∈ globalLocalSiteImage d y) :
    q ∈ (globalCompactFormNativeChart d y b).source ↔
      globalFormSiteInverse d y q ∈ (compactFormLocalChart b).source := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    rw [globalFormSiteInverse_inclusion]
    simpa only [globalCompactFormRestrictedChart, OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using hx
  · intro hq'
    let x : globalLocalOpen d y := ⟨globalFormSiteInverse d y q,globalFormSiteInverse_mem_local d y q hq⟩
    refine ⟨x,?_,globalFormSiteInverse_right_inverse d y q hq⟩
    simpa only [globalCompactFormRestrictedChart, OpenPartialHomeomorph.subtypeRestr_source, mem_preimage] using hq'

theorem globalReferenceMeasure_native_null (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool)
    (S : Set (GlobalBlowup d)) (hS : MeasurableSet S) (hsub : S ⊆ (globalCompactFormNativeChart d y b).source)
    (hzero : (volume : Measure (ℂ × ℂ))
      ((Subtype.val : globalSiteCoordinateDomain d y b → ℂ × ℂ) '' (globalSiteCoordinateParameter d y b ⁻¹' S)) = 0) :
    globalReferenceMeasure d S = 0 := by
  have he : (globalReferenceMeasure d).restrict (globalCompactFormNativeChart d y b).source S = globalReferenceMeasure d S := by
    rw [Measure.restrict_apply hS, inter_eq_left.mpr hsub]
  rw [← he, globalReferenceMeasure_native_map, (globalSiteCoordinateParameter_measurableEmbedding d y b).map_apply]
  have hm : MeasurableEmbedding (Subtype.val : globalSiteCoordinateDomain d y b → ℂ × ℂ) :=
    MeasurableEmbedding.subtype_coe (globalSiteCoordinateDomain_measurable d y b)
  rw [globalNativeReferenceCoordinateMeasure, hm.comap_apply]
  exact withDensity_absolutelyContinuous volume _ hzero

def globalSiteNorthOmission (d : ImmersedDisk K) (y : ActualDoublePoint d) : Set (GlobalBlowup d) :=
  (globalLocalSiteImage d y : Set (GlobalBlowup d)) \ (globalCompactFormNativeChart d y false).source

theorem globalSiteNorthOmission_measurable (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    MeasurableSet (globalSiteNorthOmission d y) :=
  (globalLocalSiteImage d y).isOpen.measurableSet.diff (globalCompactFormNativeChart d y false).open_source.measurableSet

theorem globalSiteNorthOmission_subset_south (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    globalSiteNorthOmission d y ⊆ (globalCompactFormNativeChart d y true).source := by
  intro q hq
  exact (globalCompactFormNativeCharts_cover_image d y q hq.1).resolve_left hq.2

theorem globalSiteNorthOmission_south_preimage (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (v : globalSiteCoordinateDomain d y true)
    (hv : globalSiteCoordinateParameter d y true v ∈ globalSiteNorthOmission d y) : v.val.1 = 0 := by
  have hnot := hv.2
  have hmem := hv.1
  rw [globalNativeChart_source_iff d y false _ hmem] at hnot
  have hi : globalFormSiteInverse d y (globalSiteCoordinateParameter d y true v) = southBlowupFrom v.val :=
    globalFormSiteInverse_inclusion d y (measureRestrictedMap (compactFormLocalChart true).symm (globalLocalOpen d y) v)
  rw [hi] at hnot
  have hh : blowupHeight (southSphere v.val.1) = -1 := by
    change ¬ blowupHeight (southSphere v.val.1) ≠ -1 at hnot
    exact not_not.mp hnot
  exact (southSphere_height_eq_neg_one_iff v.val.1).mp hh

theorem globalSiteNorthOmission_measure_zero (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    globalReferenceMeasure d (globalSiteNorthOmission d y) = 0 := by
  apply globalReferenceMeasure_native_null d y true _ (globalSiteNorthOmission_measurable d y)
    (globalSiteNorthOmission_subset_south d y)
  apply measure_mono_null _ blowupCanonicalOverlap_compl_volume_zero
  rintro v ⟨w,hw,rfl⟩
  change ¬w.val.1 ≠ 0
  exact not_not.mpr (globalSiteNorthOmission_south_preimage d y w hw)

/-- The square vanishes off the north source almost everywhere for a proved geometric reason. -/
theorem globalSiteCompactSquare_north_ae_supported (d : ImmersedDisk K) (y : ActualDoublePoint d) :
    ∀ᵐ q ∂globalReferenceMeasure d, q ∉ (globalCompactFormNativeChart d y false).source →
      globalBlowupFourFormRatio d q (globalSiteCompactSquare d y q) = 0 := by
  have hae : ∀ᵐ q ∂globalReferenceMeasure d, q ∉ globalSiteNorthOmission d y := by
    rw [ae_iff]
    simp only [not_not]
    change globalReferenceMeasure d (globalSiteNorthOmission d y) = 0
    exact globalSiteNorthOmission_measure_zero d y
  filter_upwards [hae] with q hq hn
  have hi : q ∉ globalLocalSiteImage d y := fun hi => hq ⟨hi,hn⟩
  rw [globalSiteCompactSquare_off_image d y q hi, globalBlowupFourFormRatio_zero]

end KnotHolonomy.Dots.Development.ImmersedCobordism
