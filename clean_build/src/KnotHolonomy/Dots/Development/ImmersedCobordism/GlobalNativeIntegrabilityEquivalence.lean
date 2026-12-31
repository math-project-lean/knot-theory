import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalIntrinsicFourIntegral

/-! # Bidirectional genuine native integrability for later numerical four-form calculations -/
noncomputable section
open Set Function Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold ENNReal
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry

theorem globalReferenceMeasure_native_integrable_iff (d : ImmersedDisk K) (y : ActualDoublePoint d) (b : Bool)
    (g : GlobalBlowup d → ℝ) :
    IntegrableOn g (globalCompactFormNativeChart d y b).source (globalReferenceMeasure d) ↔
      IntegrableOn (fun v => globalReferenceNativeDensity d y b v * g ((globalCompactFormNativeChart d y b).symm v))
        (globalCompactFormNativeChart d y b).target volume := by
  constructor
  · exact globalReferenceMeasure_native_integrable d y b g
  · intro hg
    rw [← globalSiteCoordinateDomain_eq_target d y b] at hg
    have htoReal : Integrable (fun v => (ENNReal.ofReal (globalReferenceNativeDensity d y b v)).toReal •
        g ((globalCompactFormNativeChart d y b).symm v)) (volume.restrict (globalSiteCoordinateDomain d y b)) := by
      apply hg.congr
      filter_upwards [ae_restrict_mem (globalSiteCoordinateDomain_measurable d y b)] with v hv
      have ht : v ∈ (globalCompactFormNativeChart d y b).target := (globalSiteCoordinateDomain_eq_target d y b) ▸ hv
      rw [ENNReal.toReal_ofReal (globalReferenceNativeDensity_pos d y b v ht).le, smul_eq_mul]
    have hw := (integrable_withDensity_iff_integrable_smul' (globalReferenceNativeDensity_measurable d y b)
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))).mpr htoReal
    rw [← restrict_withDensity (globalSiteCoordinateDomain_measurable d y b)] at hw
    have hsub : Integrable (fun v : globalSiteCoordinateDomain d y b => g ((globalCompactFormNativeChart d y b).symm v.val))
        (globalNativeReferenceCoordinateMeasure d y b) :=
      (integrableOn_iff_comap_subtypeVal (globalSiteCoordinateDomain_measurable d y b)).mp hw
    have hsub' : Integrable (g ∘ globalSiteCoordinateParameter d y b) (globalNativeReferenceCoordinateMeasure d y b) := by
      apply hsub.congr
      filter_upwards [] with v
      change g ((globalCompactFormNativeChart d y b).symm v.val) = g (globalSiteCoordinateParameter d y b v)
      rw [globalSiteCoordinateParameter_eq_inverse]
    rw [IntegrableOn, globalReferenceMeasure_native_map]
    exact (globalSiteCoordinateParameter_measurableEmbedding d y b).integrable_map_iff.mpr hsub'

theorem globalFourForm_native_integrable_iff (d : ImmersedDisk K) (α : GlobalBlowupFourForm d)
    (y : ActualDoublePoint d) (b : Bool) :
    IntegrableOn (fun q => globalBlowupFourFormRatio d q (α q))
      (globalCompactFormNativeChart d y b).source (globalReferenceMeasure d) ↔
      IntegrableOn (globalFourFormNativeCoefficient d α (globalCompactFormNativeChart d y b))
        (globalCompactFormNativeChart d y b).target volume := by
  rw [globalReferenceMeasure_native_integrable_iff]
  apply integrable_congr
  filter_upwards [ae_restrict_mem (globalCompactFormNativeChart d y b).open_target.measurableSet] with v hv
  rw [globalFourFormNativeCoefficient_ratio d α y b v hv, mul_comm]

end KnotHolonomy.Dots.Development.ImmersedCobordism
