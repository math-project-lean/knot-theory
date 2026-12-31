import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalNativeReferenceMeasure

/-! # Genuine integrability and real native coordinate integration on the actual global measure -/
noncomputable section
open Set Function Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold ENNReal
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

theorem globalReferenceMeasure_native_integrable (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool)
    (g : GlobalBlowup d → ℝ)
    (hg : IntegrableOn g (globalCompactFormNativeChart d y b).source (globalReferenceMeasure d)) :
    IntegrableOn (fun v => globalReferenceNativeDensity d y b v * g ((globalCompactFormNativeChart d y b).symm v))
      (globalCompactFormNativeChart d y b).target volume := by
  rw [← globalSiteCoordinateDomain_eq_target d y b]
  have hmap : Integrable g (Measure.map (globalSiteCoordinateParameter d y b) (globalNativeReferenceCoordinateMeasure d y b)) := by
    rw [← globalReferenceMeasure_native_map]
    exact hg
  have hsub := hmap.comp_aemeasurable (globalSiteCoordinateParameter_measurableEmbedding d y b).measurable.aemeasurable
  have hsub' : Integrable (fun v : globalSiteCoordinateDomain d y b => g ((globalCompactFormNativeChart d y b).symm v.val))
      (globalNativeReferenceCoordinateMeasure d y b) := by
    apply hsub.congr
    filter_upwards [] with v
    change g (globalSiteCoordinateParameter d y b v) = _
    rw [globalSiteCoordinateParameter_eq_inverse]
  have hcoord : IntegrableOn (fun v => g ((globalCompactFormNativeChart d y b).symm v))
      (globalSiteCoordinateDomain d y b)
      (volume.withDensity (fun v => ENNReal.ofReal (globalReferenceNativeDensity d y b v))) :=
    (integrableOn_iff_comap_subtypeVal (globalSiteCoordinateDomain_measurable d y b)).mpr hsub'
  rw [IntegrableOn, restrict_withDensity (globalSiteCoordinateDomain_measurable d y b)] at hcoord
  have hi := (integrable_withDensity_iff_integrable_smul' (globalReferenceNativeDensity_measurable d y b)
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).mp hcoord
  apply hi.congr
  filter_upwards [ae_restrict_mem (globalSiteCoordinateDomain_measurable d y b)] with v hv
  have ht : v ∈ (globalCompactFormNativeChart d y b).target := (globalSiteCoordinateDomain_eq_target d y b) ▸ hv
  rw [ENNReal.toReal_ofReal (globalReferenceNativeDensity_pos d y b v ht).le, smul_eq_mul]

theorem globalReferenceMeasure_native_integral (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool)
    (g : GlobalBlowup d → ℝ)
    (hg : IntegrableOn g (globalCompactFormNativeChart d y b).source (globalReferenceMeasure d)) :
    IntegrableOn (fun v => globalReferenceNativeDensity d y b v * g ((globalCompactFormNativeChart d y b).symm v))
      (globalCompactFormNativeChart d y b).target volume ∧
      (∫ q in (globalCompactFormNativeChart d y b).source, g q ∂globalReferenceMeasure d) =
        ∫ v in (globalCompactFormNativeChart d y b).target,
          globalReferenceNativeDensity d y b v * g ((globalCompactFormNativeChart d y b).symm v) := by
  refine ⟨globalReferenceMeasure_native_integrable d y b g hg,?_⟩
  rw [globalReferenceMeasure_native_map, (globalSiteCoordinateParameter_measurableEmbedding d y b).integral_map]
  let h : (ℂ × ℂ) → ℝ := fun v => g ((globalCompactFormNativeChart d y b).symm v)
  have he : (fun v : globalSiteCoordinateDomain d y b => g (globalSiteCoordinateParameter d y b v)) =
      fun v : globalSiteCoordinateDomain d y b => h v.val := by
    funext v
    rw [globalSiteCoordinateParameter_eq_inverse]
  rw [he]
  change (∫ v : globalSiteCoordinateDomain d y b, h v.val ∂
    ((volume.withDensity (fun v => ENNReal.ofReal (globalReferenceNativeDensity d y b v))).comap Subtype.val)) = _
  calc
    _ = ∫ v in globalSiteCoordinateDomain d y b, h v ∂
        volume.withDensity (fun v => ENNReal.ofReal (globalReferenceNativeDensity d y b v)) :=
      integral_subtype_comap (globalSiteCoordinateDomain_measurable d y b) h
    _ = ∫ v in globalSiteCoordinateDomain d y b, globalReferenceNativeDensity d y b v * h v := by
      rw [restrict_withDensity (globalSiteCoordinateDomain_measurable d y b),
        integral_withDensity_eq_integral_toReal_smul (globalReferenceNativeDensity_measurable d y b)
          (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (globalSiteCoordinateDomain_measurable d y b)] with v hv
      have ht : v ∈ (globalCompactFormNativeChart d y b).target := (globalSiteCoordinateDomain_eq_target d y b) ▸ hv
      rw [ENNReal.toReal_ofReal (globalReferenceNativeDensity_pos d y b v ht).le, smul_eq_mul]
    _ = _ := by rw [globalSiteCoordinateDomain_eq_target]

end KnotHolonomy.Dots.Development.ImmersedCobordism
