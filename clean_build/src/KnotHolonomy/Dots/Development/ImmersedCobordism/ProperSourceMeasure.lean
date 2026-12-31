import KnotHolonomy.Dots.Development.ImmersedCobordism.ProperSourceAreaRegularity

/-! # The actual ambient area measure on the unchanged compact punctured source -/
noncomputable section
open Set Function Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold ENNReal
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

def properSourceAreaMeasure (d : ImmersedDisk K) : Measure (PuncturedSource d) :=
  (volume : Measure E2).comap (Subtype.val : PuncturedSource d → E2)

theorem properSourceInclusion_measurableEmbedding (d : ImmersedDisk K) :
    MeasurableEmbedding (Subtype.val : PuncturedSource d → E2) :=
  MeasurableEmbedding.subtype_coe (puncturedDomain_isCompact (punctureGeometry d).center (punctureGeometry d).radius).isClosed.measurableSet

theorem properSourceAreaMeasure_map (d : ImmersedDisk K) :
    Measure.map (Subtype.val : PuncturedSource d → E2) (properSourceAreaMeasure d) =
      (volume : Measure E2).restrict (PuncturedSource d) := by
  rw [properSourceAreaMeasure, (properSourceInclusion_measurableEmbedding d).map_comap, Subtype.range_val]

theorem properSourceAreaMeasure_apply (d : ImmersedDisk K) (S : Set (PuncturedSource d)) :
    properSourceAreaMeasure d S = (volume : Measure E2) ((Subtype.val : PuncturedSource d → E2) '' S) :=
  (properSourceInclusion_measurableEmbedding d).comap_apply volume S

theorem properSourceAreaMeasure_finite (d : ImmersedDisk K) : properSourceAreaMeasure d univ < (∞ : ℝ≥0∞) := by
  rw [properSourceAreaMeasure_apply, image_univ, Subtype.range_val]
  exact (puncturedDomain_isCompact (punctureGeometry d).center (punctureGeometry d).radius).measure_lt_top

def properSourceCoordinateDomain (d : ImmersedDisk K) (p : PuncturedSource d) : Set E2 :=
  (extChartAt (𝓡∂ 2) p).target

theorem properSourceCoordinateDomain_measurable (d : ImmersedDisk K) (p : PuncturedSource d) :
    MeasurableSet (properSourceCoordinateDomain d p) := by
  change MeasurableSet ((chartAt (EuclideanHalfSpace 2) p).extend (𝓡∂ 2)).target
  rw [OpenPartialHomeomorph.extend_target]
  exact ((chartAt (EuclideanHalfSpace 2) p).open_target.preimage (𝓡∂ 2).continuous_symm).measurableSet.inter
    (𝓡∂ 2).isClosed_range.measurableSet

def properSourceCoordinateParameter (d : ImmersedDisk K) (p : PuncturedSource d) :
    properSourceCoordinateDomain d p → PuncturedSource d := fun v => (extChartAt (𝓡∂ 2) p).symm v.val

def properSourceCoordinateAmbient (d : ImmersedDisk K) (p : PuncturedSource d) :
    properSourceCoordinateDomain d p → E2 := fun v => (properSourceAmbientChartAt d p).ambient.symm v.val

theorem properSourceCoordinateParameter_measurableEmbedding (d : ImmersedDisk K) (p : PuncturedSource d) :
    MeasurableEmbedding (properSourceCoordinateParameter d p) := by
  change MeasurableEmbedding ((properSourceCoordinateDomain d p).domRestrict (extChartAt (𝓡∂ 2) p).symm)
  exact ContinuousOn.measurableEmbedding (properSourceCoordinateDomain_measurable d p)
    (chartAt (EuclideanHalfSpace 2) p).continuousOn_extend_symm (extChartAt (𝓡∂ 2) p).symm.injOn

theorem properSourceCoordinateAmbient_measurableEmbedding (d : ImmersedDisk K) (p : PuncturedSource d) :
    MeasurableEmbedding (properSourceCoordinateAmbient d p) := by
  change MeasurableEmbedding ((properSourceCoordinateDomain d p).domRestrict (properSourceAmbientChartAt d p).ambient.symm)
  exact ContinuousOn.measurableEmbedding (properSourceCoordinateDomain_measurable d p)
    ((properSourceAmbientChartAt d p).ambient.continuousOn_symm.mono (properSourceExtended_target_ambient d p))
    ((properSourceAmbientChartAt d p).ambient.symm.injOn.mono (properSourceExtended_target_ambient d p))

theorem properSourceCoordinateParameter_ambient (d : ImmersedDisk K) (p : PuncturedSource d)
    (v : properSourceCoordinateDomain d p) :
    (properSourceCoordinateParameter d p v : E2) = properSourceCoordinateAmbient d p v :=
  properSourceInclusion_extended_value d p v.val v.property

theorem properSourceCoordinateParameter_range (d : ImmersedDisk K) (p : PuncturedSource d) :
    range (properSourceCoordinateParameter d p) = (chartAt (EuclideanHalfSpace 2) p).source := by
  ext q
  constructor
  · rintro ⟨v,rfl⟩
    change (extChartAt (𝓡∂ 2) p).symm v.val ∈ (chartAt (EuclideanHalfSpace 2) p).source
    have h := (extChartAt (𝓡∂ 2) p).map_target v.property
    simpa only [extChartAt_source] using h
  · intro hq
    have hq' : q ∈ (extChartAt (𝓡∂ 2) p).source := by
      simpa only [extChartAt_source] using hq
    exact ⟨⟨extChartAt (𝓡∂ 2) p q,(extChartAt (𝓡∂ 2) p).map_source hq'⟩,(extChartAt (𝓡∂ 2) p).left_inv hq'⟩

end KnotHolonomy.Dots.Development.ImmersedCobordism
