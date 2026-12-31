import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalNativeIntegration

/-! # Real exterior integration and actual integrability at boundary charts -/
noncomputable section
open Set Function Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold ENNReal
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry HalfspaceAtlas

theorem globalReferenceMeasure_exterior_integrable (d : ImmersedDisk K) (a : globalExteriorOpen d)
    (g : GlobalBlowup d → ℝ)
    (hg : IntegrableOn g (globalExteriorChart d a).source (globalReferenceMeasure d)) :
    IntegrableOn (fun v => |orientationDensity (oldShellAmbientChartAt d a.val) v| *
      g (((globalExteriorChart d a).extend (𝓡∂ 4)).symm v)) (globalExteriorCoordinateDomain d a) volume := by
  have hmap : Integrable g (Measure.map (globalExteriorCoordinateParameter d a) (globalExteriorJacobianMeasure d a)) := by
    rw [← globalReferenceMeasure_exterior_chart]
    exact hg
  have hsub := hmap.comp_aemeasurable (globalExteriorCoordinateParameter_measurableEmbedding d a).measurable.aemeasurable
  have hcoord : IntegrableOn (fun v => g (((globalExteriorChart d a).extend (𝓡∂ 4)).symm v))
      (globalExteriorCoordinateDomain d a)
      (volume.withDensity (fun v => ENNReal.ofReal |orientationDensity (oldShellAmbientChartAt d a.val) v|)) :=
    (integrableOn_iff_comap_subtypeVal (globalExteriorCoordinateDomain_measurable d a)).mpr hsub
  rw [IntegrableOn, restrict_withDensity (globalExteriorCoordinateDomain_measurable d a)] at hcoord
  have hi := (integrable_withDensity_iff_integrable_smul₀' (globalExteriorJacobian_aemeasurable d a)
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).mp hcoord
  apply hi.congr
  filter_upwards [] with v
  rw [ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]

theorem globalReferenceMeasure_exterior_integral (d : ImmersedDisk K) (a : globalExteriorOpen d)
    (g : GlobalBlowup d → ℝ)
    (hg : IntegrableOn g (globalExteriorChart d a).source (globalReferenceMeasure d)) :
    IntegrableOn (fun v => |orientationDensity (oldShellAmbientChartAt d a.val) v| *
      g (((globalExteriorChart d a).extend (𝓡∂ 4)).symm v)) (globalExteriorCoordinateDomain d a) volume ∧
      (∫ q in (globalExteriorChart d a).source, g q ∂globalReferenceMeasure d) =
        ∫ v in globalExteriorCoordinateDomain d a, |orientationDensity (oldShellAmbientChartAt d a.val) v| *
          g (((globalExteriorChart d a).extend (𝓡∂ 4)).symm v) := by
  refine ⟨globalReferenceMeasure_exterior_integrable d a g hg,?_⟩
  rw [globalReferenceMeasure_exterior_chart, (globalExteriorCoordinateParameter_measurableEmbedding d a).integral_map]
  let h : E4 → ℝ := fun v => g (((globalExteriorChart d a).extend (𝓡∂ 4)).symm v)
  change (∫ v : globalExteriorCoordinateDomain d a, h v.val ∂
    ((volume.withDensity (fun v => ENNReal.ofReal |orientationDensity (oldShellAmbientChartAt d a.val) v|)).comap Subtype.val)) = _
  calc
    _ = ∫ v in globalExteriorCoordinateDomain d a, h v ∂
        volume.withDensity (fun v => ENNReal.ofReal |orientationDensity (oldShellAmbientChartAt d a.val) v|) :=
      integral_subtype_comap (globalExteriorCoordinateDomain_measurable d a) h
    _ = _ := by
      rw [restrict_withDensity (globalExteriorCoordinateDomain_measurable d a),
        integral_withDensity_eq_integral_toReal_smul₀ (globalExteriorJacobian_aemeasurable d a)
          (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
      apply integral_congr_ae
      filter_upwards [] with v
      rw [ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]

end KnotHolonomy.Dots.Development.ImmersedCobordism
