import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalExteriorMeasureCoordinates

/-! # Actual exterior reference measure and the boundary-compatible volume formula -/
noncomputable section
open Set Function Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold ENNReal
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry HalfspaceAtlas

theorem globalRegularBlowdownMeasure_exterior_chart (d : ImmersedDisk K) (a : globalExteriorOpen d) :
    (globalRegularBlowdownMeasure d).restrict (globalExteriorChart d a).source =
      Measure.map (globalExteriorCoordinateParameter d a) (globalExteriorJacobianMeasure d a) := by
  apply Measure.ext
  intro S hS
  rw [Measure.restrict_apply hS, globalRegularBlowdownMeasure_apply,
    (globalExteriorCoordinateParameter_measurableEmbedding d a).map_apply,
    globalExteriorJacobianMeasure_comap, (globalExteriorCoordinateAmbient_measurableEmbedding d a).comap_apply]
  congr 1
  ext p
  constructor
  · rintro ⟨q,⟨⟨hS,hsrc⟩,_⟩,rfl⟩
    have hq : q ∈ range (globalExteriorCoordinateParameter d a) := by
      rw [globalExteriorCoordinateParameter_range]
      exact hsrc
    obtain ⟨v,rfl⟩ := hq
    exact ⟨v,hS,(globalExteriorCoordinateParameter_blowdown d a v).symm⟩
  · rintro ⟨v,hS,rfl⟩
    have hv : globalExteriorCoordinateParameter d a v ∈ (globalExteriorChart d a).source := by
      rw [← globalExteriorCoordinateParameter_range d a]
      exact ⟨v,rfl⟩
    exact ⟨globalExteriorCoordinateParameter d a v,
      ⟨⟨hS,hv⟩,globalExteriorChart_source_regular d a hv⟩,globalExteriorCoordinateParameter_blowdown d a v⟩

theorem globalReferenceMeasure_exterior_chart (d : ImmersedDisk K) (a : globalExteriorOpen d) :
    (globalReferenceMeasure d).restrict (globalExteriorChart d a).source =
      Measure.map (globalExteriorCoordinateParameter d a) (globalExteriorJacobianMeasure d a) := by
  rw [← Measure.restrict_restrict_of_subset (globalExteriorChart_source_subset_exterior d a),
    globalReferenceMeasure_exterior_restrict, Measure.restrict_restrict_of_subset
      (globalExteriorChart_source_subset_exterior d a)]
  exact globalRegularBlowdownMeasure_exterior_chart d a

theorem globalExteriorJacobian_aemeasurable (d : ImmersedDisk K) (a : globalExteriorOpen d) :
    AEMeasurable (fun v => ENNReal.ofReal |orientationDensity (oldShellAmbientChartAt d a.val) v|)
      (volume.restrict (globalExteriorCoordinateDomain d a)) := by
  apply aemeasurable_ofReal_abs_det_fderivWithin volume (globalExteriorCoordinateDomain_measurable d a)
  intro v hv
  exact (((oldShellAmbientChartAt d a.val).smooth_symm.contDiffAt
    ((oldShellAmbientChartAt d a.val).ambient.open_target.mem_nhds
      (globalExteriorChart_extended_target_subset d a hv))).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt

/-- Actual boundary targets are used throughout; the coefficient is the absolute value of the old oriented volume coefficient. -/
theorem globalReferenceMeasure_exterior_lintegral (d : ImmersedDisk K) (a : globalExteriorOpen d)
    (f : GlobalBlowup d → ℝ≥0∞) :
    (∫⁻ q in (globalExteriorChart d a).source, f q ∂globalReferenceMeasure d) =
      ∫⁻ v in globalExteriorCoordinateDomain d a,
        ENNReal.ofReal |orientationDensity (oldShellAmbientChartAt d a.val) v| *
          f (((globalExteriorChart d a).extend (𝓡∂ 4)).symm v) := by
  rw [globalReferenceMeasure_exterior_chart, (globalExteriorCoordinateParameter_measurableEmbedding d a).lintegral_map]
  let w : E4 → ℝ≥0∞ := fun v => ENNReal.ofReal |orientationDensity (oldShellAmbientChartAt d a.val) v|
  let g : E4 → ℝ≥0∞ := fun v => f (((globalExteriorChart d a).extend (𝓡∂ 4)).symm v)
  change (∫⁻ v : globalExteriorCoordinateDomain d a, g v.val ∂((volume.withDensity w).comap Subtype.val)) =
    ∫⁻ v in globalExteriorCoordinateDomain d a, w v * g v
  calc
    _ = ∫⁻ v in globalExteriorCoordinateDomain d a, g v ∂volume.withDensity w :=
      lintegral_subtype_comap (μ := volume.withDensity w) (globalExteriorCoordinateDomain_measurable d a) g
    _ = _ := setLIntegral_withDensity_eq_setLIntegral_mul_non_measurable₀ volume
      (globalExteriorJacobian_aemeasurable d a) g (globalExteriorCoordinateDomain_measurable d a)
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))

theorem globalReferenceMeasure_exterior_volume_lintegral (d : ImmersedDisk K) (a : globalExteriorOpen d)
    (f : GlobalBlowup d → ℝ≥0∞) :
    (∫⁻ q in (globalExteriorChart d a).source, f q ∂globalReferenceMeasure d) =
      ∫⁻ v in globalExteriorCoordinateDomain d a,
        ENNReal.ofReal |globalFourFormExtendedCoefficient d (globalReferenceFourVolume d) (.inl a) v| *
          f (((globalExteriorChart d a).extend (𝓡∂ 4)).symm v) := by
  rw [globalReferenceMeasure_exterior_lintegral]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (globalExteriorCoordinateDomain_measurable d a)] with v hv
  rw [globalFourFormExtendedCoefficient, globalReferenceFourVolume_exterior_chart d a v hv,
    ContinuousAlternatingMap.smul_apply, physicalFourVolume_basis, smul_eq_mul, mul_one]

end KnotHolonomy.Dots.Development.ImmersedCobordism
