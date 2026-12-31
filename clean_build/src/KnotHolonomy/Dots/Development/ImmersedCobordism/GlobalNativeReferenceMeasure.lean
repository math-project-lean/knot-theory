import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalExteriorMeasureChart

/-! # Exact native pushforward of the full positive reference measure -/
noncomputable section
open Set Function Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold ENNReal
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

def globalNativeReferenceCoordinateMeasure (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :
    Measure (globalSiteCoordinateDomain d y b) :=
  ((volume : Measure (ℂ × ℂ)).withDensity (fun v => ENNReal.ofReal (globalReferenceNativeDensity d y b v))).comap
    (Subtype.val : globalSiteCoordinateDomain d y b → ℂ × ℂ)

theorem globalReferenceNativeDensity_measurable (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :
    Measurable (fun v => ENNReal.ofReal (globalReferenceNativeDensity d y b v)) :=
  (globalReferenceNativeDensity_smooth d y b).continuous.measurable.ennreal_ofReal

theorem globalSiteCoordinateDomain_measurable (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :
    MeasurableSet (globalSiteCoordinateDomain d y b) := by
  rw [globalSiteCoordinateDomain_eq_target]
  exact (globalCompactFormNativeChart d y b).open_target.measurableSet

theorem globalReferenceMeasure_native_map (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool) :
    (globalReferenceMeasure d).restrict (globalCompactFormNativeChart d y b).source =
      Measure.map (globalSiteCoordinateParameter d y b) (globalNativeReferenceCoordinateMeasure d y b) := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [globalReferenceMeasure_native_lintegral d y b f hf,
    (globalSiteCoordinateParameter_measurableEmbedding d y b).lintegral_map]
  let g : (ℂ × ℂ) → ℝ≥0∞ := fun v => f ((globalCompactFormNativeChart d y b).symm v)
  have he : (fun v : globalSiteCoordinateDomain d y b => f (globalSiteCoordinateParameter d y b v)) =
      fun v : globalSiteCoordinateDomain d y b => g v.val := by
    funext v
    rw [globalSiteCoordinateParameter_eq_inverse]
  rw [he]
  symm
  change (∫⁻ v : globalSiteCoordinateDomain d y b, g v.val ∂
    ((volume.withDensity (fun v => ENNReal.ofReal (globalReferenceNativeDensity d y b v))).comap Subtype.val)) = _
  calc
    _ = ∫⁻ v in globalSiteCoordinateDomain d y b, g v ∂
        volume.withDensity (fun v => ENNReal.ofReal (globalReferenceNativeDensity d y b v)) :=
      lintegral_subtype_comap (μ := volume.withDensity (fun v => ENNReal.ofReal (globalReferenceNativeDensity d y b v)))
        (globalSiteCoordinateDomain_measurable d y b) g
    _ = ∫⁻ v in globalSiteCoordinateDomain d y b, ENNReal.ofReal (globalReferenceNativeDensity d y b v) * g v :=
      setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable volume
        (globalReferenceNativeDensity_measurable d y b) g (globalSiteCoordinateDomain_measurable d y b)
        (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))
    _ = _ := by rw [globalSiteCoordinateDomain_eq_target]

/-- The actual complete chart cover used to identify this measure with the reference four-volume. -/
theorem globalReferenceVolumeCharts_cover (d : ImmersedDisk K) (q : GlobalBlowup d) :
    (∃ a : globalExteriorOpen d, q ∈ (globalExteriorChart d a).source) ∨
      ∃ y : ActualDoublePoint d, ∃ b : Bool, q ∈ (globalCompactFormNativeChart d y b).source := by
  obtain ⟨a,rfl⟩ := globalBlowupQuotient_surjective d q
  cases a with
  | inl a => exact Or.inl ⟨a,globalPieceChart_mem_source d (.inl a)⟩
  | inr a =>
    right
    refine ⟨a.1,?_⟩
    rcases globalCompactFormNativeCharts_cover_image d a.1 (globalLocalSiteInclusion d a.1 a.2)
      (globalLocalSiteInclusion_mem_image d a.1 a.2) with hn | hs
    · exact ⟨false,hn⟩
    · exact ⟨true,hs⟩

end KnotHolonomy.Dots.Development.ImmersedCobordism
