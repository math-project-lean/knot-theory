import KnotHolonomy.P002I02.OriginalNormalChartMetricChange
import KnotHolonomy.P002I02.OriginalNormalChartVolumeTransport

/-! The original physical measure in the original adapted normal coordinates,
and full-axis local finiteness from the original metric and volume conditions. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function MeasureTheory Manifold
open scoped Topology ENNReal Manifold
namespace KnotHolonomy.P002I02
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
universe u
variable {K : Representative} {d : ImmersedDisk K} {nu : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} d nu omega)
attribute [local instance] originalAmbientMeasurableSpace originalAmbientBorelSpace
  originalComplementMeasurableSpace originalComplementBorelSpace

/-- The exact ORIGINAL physical measure, expressed in its ORIGINAL adapted
chart. The density is derived from its original ConeNormalForm; no measure
or analytic certificate is supplied as an additional hypothesis. -/
theorem originalNormalCoordinateMeasure_eq_metricDensity (hS : S.GeometryConditions)
    (s : Completion.Surface d) :
    originalNormalCoordinateMeasure S s =
      (((volume : Measure (Model 4)).withDensity
        (fun z => ENNReal.ofReal
          (originalConeDensityExtension nu (S.metricData.surfaceMetrics s) z))).restrict
            (S.metricData.normalCharts s).chart.source) := by
  let C := (S.metricData.normalCharts s).chart
  let rho := originalConeDensityExtension nu (S.metricData.surfaceMetrics s)
  let eta : Measure (Model 4) := (volume.withDensity (fun z => ENNReal.ofReal (rho z))).restrict C.source
  have hrho : Continuous rho := originalConeDensityExtension_continuous nu _
  have hphysicalAxis : ∀ᵐ z ∂originalNormalCoordinateMeasure S s, ¬ (z 2 = 0 ∧ z 3 = 0) := by
    exact ae_iff.mpr (by simpa only [not_not] using originalNormalCoordinateMeasure_axis_zero S s)
  have hetaAc : eta ≪ volume :=
    Measure.absolutelyContinuous_restrict.trans (withDensity_absolutelyContinuous _ _)
  have hetaAxis : ∀ᵐ z ∂eta, ¬ (z 2 = 0 ∧ z 3 = 0) := by
    exact ae_iff.mpr (by simpa only [not_not] using hetaAc originalCoordinateAxis_volume_zero)
  have hetaSource : ∀ᵐ z ∂eta, z ∈ C.source := ae_restrict_mem C.open_source.measurableSet
  apply coordinateMeasure_eq_of_ae_open_cover (originalNormalCoordinateMeasure S s) eta
    (fun a : ASDGeometry.Complement S.completion => (originalNormalPreferredTransition S s a).source)
    (fun a => (originalNormalPreferredTransition S s a).open_source)
  · filter_upwards [originalNormalCoordinateMeasure_ae_source S s, hphysicalAxis] with z hzS hzA
    exact originalNormalPreferredTransition_sources_cover S s ⟨hzS, hzA⟩
  · filter_upwards [hetaSource, hetaAxis] with z hzS hzA
    exact originalNormalPreferredTransition_sources_cover S s ⟨hzS, hzA⟩
  · intro a
    let T := originalNormalPreferredTransition S s a
    have hsub : T.source ⊆ C.source := by
      intro z hz
      have hR := (originalNormalPreferredTransition_source_iff S s a z).mp hz
      exact ((originalNormalRegularChart_source_iff S s a z).mp hR.1).1
    have htar : T.target ⊆ (extChartAt (𝓡 4) a).target := by
      intro y hy
      have hp : y ∈ (chartAt (Model 4) a).target := hy.1
      simpa [extChartAt, OpenPartialHomeomorph.extend] using hp
    have hsigma : AEMeasurable (originalChartDensity S a) (volume.restrict (T '' T.source)) := by
      rw [T.image_source_eq_target]
      exact ((originalChartDensity_continuousOn S a).mono htar).aemeasurable T.open_target.measurableSet
    have hmap := coordinateDensity_map_of_jacobian T.source T.open_source.measurableSet T
      (fun z => fderiv ℝ T z)
      (fun z hz => originalNormalPreferredTransition_hasFDerivWithinAt S s a z hz) T.injOn
      rho (originalChartDensity S a) hrho.aemeasurable.restrict hsigma
      (fun z hz => originalNormalPreferredTransition_densityJacobian S hS s a z hz)
    rw [T.image_source_eq_target] at hmap
    apply coordinateChart_map_restrict_injective (originalNormalCoordinateMeasure S s) eta T
    have hetaMap : Measure.map T (eta.restrict T.source) =
        (((volume : Measure (Model 4)).withDensity
          (fun z => ENNReal.ofReal (originalChartDensity S a z))).restrict T.target) := by
      change Measure.map T (((volume.withDensity (fun z => ENNReal.ofReal (rho z))).restrict
        C.source).restrict T.source) = _
      rw [Measure.restrict_restrict_of_subset hsub]
      exact hmap
    exact (originalNormalPreferredTransition_measure S hS s a).trans hetaMap.symm

/-- A finite neighborhood exists at each ORIGINAL singular-surface point. -/
theorem originalFullMeasure_finiteAt_axis (hS : S.GeometryConditions)
    (s : Completion.Surface d) :
    (originalFullMeasure S).FiniteAtFilter (𝓝 (Completion.surfaceMap d s)) := by
  let C := (S.metricData.normalCharts s).chart
  let x := C.symm (Completion.surfaceMap d s)
  have ht : Completion.surfaceMap d s ∈ C.target := hS.metric.2.1.1 s
  have hx : x ∈ C.source := C.map_target ht
  obtain ⟨r, hr, hsub⟩ : ∃ r : ℝ, 0 < r ∧ Metric.closedBall x r ⊆ C.source :=
    Metric.nhds_basis_closedBall.mem_iff.mp (C.open_source.mem_nhds hx)
  let k := Metric.closedBall x r
  have hk : IsCompact k := isCompact_closedBall x r
  refine ⟨C '' k, ?_, ?_⟩
  · have hnh := C.image_mem_nhds hx (Metric.closedBall_mem_nhds x hr)
    simpa only [x, C.right_inv ht] using hnh
  · rw [← originalNormalCoordinateMeasure_image S s k hk.measurableSet hsub,
      originalNormalCoordinateMeasure_eq_metricDensity S hS s,
      Measure.restrict_apply hk.measurableSet, Set.inter_eq_left.mpr hsub,
      withDensity_apply _ hk.measurableSet]
    exact (originalConeDensityExtension_integrableOn_compact nu
      (S.metricData.surfaceMetrics s) k hk).setLIntegral_lt_top

/-- Full local finiteness of the SAME original inclusion-pushforward measure. -/
theorem originalFullMeasure_locallyFinite (hS : S.GeometryConditions) :
    IsLocallyFiniteMeasure (originalFullMeasure S) := by
  constructor
  intro q
  by_cases hq : q ∈ Set.range (Completion.surfaceMap d)
  · obtain ⟨s, rfl⟩ := hq
    exact originalFullMeasure_finiteAt_axis S hS s
  · exact originalFullMeasure_finiteAt_regular S hS ⟨q, hq⟩

/-- Compact finiteness includes compact sets meeting the ORIGINAL axis. -/
theorem originalFullMeasure_finiteOnCompacts (hS : S.GeometryConditions) :
    IsFiniteMeasureOnCompacts (originalFullMeasure S) := by
  let := originalFullMeasure_locallyFinite S hS
  infer_instance

#print axioms originalNormalCoordinateMeasure_eq_metricDensity
#print axioms originalFullMeasure_finiteAt_axis
#print axioms originalFullMeasure_locallyFinite
#print axioms originalFullMeasure_finiteOnCompacts
end KnotHolonomy.P002I02
