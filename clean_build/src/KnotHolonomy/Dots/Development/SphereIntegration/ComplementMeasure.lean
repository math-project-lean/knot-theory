import KnotHolonomy.Dots.Development.SphereIntegration.ComplementChart

/-! The measure on the fixed actual open complement is the comap of the native
unit-sphere measure along its genuine measurable open-subtype inclusion. Its
coordinate pushforward is derived by the proved sphere density and restriction.
No assumption that the knot image is null is used. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Metric
open scoped ENNReal Manifold ContDiff

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement

/-- The actual native positive sphere measure restricted to the open complement. -/
def complementMeasure (K : Representative) : Measure (Complement K) :=
  ((volume : Measure E4).toSphere).comap (fun p : Complement K => (p : S3))

instance complementMeasure_isFinite (K : Representative) : IsFiniteMeasure (complementMeasure K) := by
  unfold complementMeasure
  infer_instance

theorem complementInclusion_measurableEmbedding (K : Representative) :
    MeasurableEmbedding (fun p : Complement K => (p : S3)) :=
  MeasurableEmbedding.subtype_coe (complement_isOpen K).measurableSet

/-- The defining comap really is restriction, by the proved measurable embedding. -/
theorem complementMeasure_map_inclusion (K : Representative) :
    Measure.map (fun p : Complement K => (p : S3)) (complementMeasure K) =
      ((volume : Measure E4).toSphere).restrict (range K)ᶜ := by
  rw [complementMeasure, (complementInclusion_measurableEmbedding K).map_comap]
  congr 1
  ext p
  constructor
  · rintro ⟨q, rfl⟩
    exact q.property
  · intro hp
    exact ⟨⟨p, hp⟩, rfl⟩

theorem rotatedChart_measurableEmbedding (p : S3) : MeasurableEmbedding (rotatedChart p) := by
  apply ((sphereRotation (poleRotation p)).toHomeomorph.isEmbedding.comp
    OrientedSphereChart.chartMap_isEmbedding).measurableEmbedding
  change MeasurableSet (range (rotatedChart p))
  rw [rotatedChart_range]
  exact (measurableSet_singleton _).compl

theorem complementCoordinates_measurableEmbedding (K : Representative) (z₀ : Circle) :
    MeasurableEmbedding (complementCoordinates K z₀) :=
  (MeasurableEmbedding.subtype_coe (complementCoordinateOpen K z₀).isOpen.measurableSet).comp
    (complementCoordinateDiffeomorph K z₀).toHomeomorph.measurableEmbedding

/-- The actual global coordinates push the complement measure to exactly the
proved positive density restricted to their literal open domain. -/
theorem complementMeasure_map_coordinates (K : Representative) (z₀ : Circle) :
    Measure.map (complementCoordinates K z₀) (complementMeasure K) =
      ((volume : Measure R3).withDensity (fun x => ENNReal.ofReal (chartDensity x))).restrict
        (complementCoordinateOpen K z₀) := by
  apply (rotatedChart_measurableEmbedding (K z₀)).map_injective
  rw [Measure.map_map (rotatedChart_measurableEmbedding (K z₀)).measurable
    (complementCoordinates_measurableEmbedding K z₀).measurable]
  have he : rotatedChart (K z₀) ∘ complementCoordinates K z₀ =
      (fun p : Complement K => (p : S3)) := by
    funext p
    exact rotatedChart_right_inv _ _ (complementPoint_ne_pole K z₀ p)
  rw [he, complementMeasure_map_inclusion]
  change ((volume : Measure E4).toSphere).restrict (range K)ᶜ =
    Measure.map (rotatedChart (K z₀))
      (((volume : Measure R3).withDensity (fun x => ENNReal.ofReal (chartDensity x))).restrict
        ((rotatedChart (K z₀)) ⁻¹' (range K)ᶜ))
  rw [← Measure.restrict_map (rotatedChart_measurableEmbedding (K z₀)).measurable
      (complement_isOpen K).measurableSet,
    ← toSphere_eq_map_rotatedChart]

end KnotHolonomy.Dots.Development.SphereIntegration
