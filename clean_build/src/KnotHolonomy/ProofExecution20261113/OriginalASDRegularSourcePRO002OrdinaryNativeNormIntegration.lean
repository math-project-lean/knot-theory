import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002NativeOrdinaryBodyRead

noncomputable section
open Set Function Filter MeasureTheory Manifold Bundle
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113
open scoped Topology ENNReal ContDiff Manifold
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 300000
set_option linter.style.haveILetI false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryNativeNormIntegration
universe u

/-- On the same original compact ordinary chart, an actual supported native
norm is controlled in L2 by its coordinate majorant. This is the reverse
metric-volume estimate required for a native return. It does not assert the
measurability of a preferred-frame tensor value or its core admission. -/
theorem same_original_compact_chart_integrates_the_native_return_norm_bound
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    let P := ASDGeometry.Complement S.completion
    letI : MeasurableSpace P := borel P
    ∀ (a : P) (L : Set (Model 4)), IsCompact L →
      L ⊆ (extChartAt (𝓡 4) a).target →
    let e := extChartAt (𝓡 4) a
    let V := e.source ∩ e ⁻¹' L
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧
      ∀ (N : P → ℝ), AEStronglyMeasurable N S.measure → Function.support N ⊆ V →
      ∀ (f : Model 4 → ℝ), Continuous f →
      ∀ C : ℝ, (∀ q ∈ V, ‖N q‖ ≤ C * ‖f (e q)‖) →
      eLpNorm N 2 S.measure ≤ (M * ENNReal.ofReal C) * eLpNorm f 2 volume := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro P
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro a L hL hLt e V
  have hV : MeasurableSet V := by
    have hEq : V = e.symm '' L := by
      ext q
      constructor
      · intro h
        exact ⟨e q,h.2,e.left_inv h.1⟩
      · rintro ⟨z,hz,rfl⟩
        refine ⟨e.map_target (hLt hz),?_⟩
        simpa only [Set.mem_preimage,e.right_inv (hLt hz)] using hz
    rw [hEq]
    exact (hL.image_of_continuousOn
      ((continuousOn_extChartAt_symm a).mono hLt)).isClosed.measurableSet
  let μL := PhysicalChartL2Comparison.chartWeighted S.completion S.metricData.metric a L
  have hmap : Measure.map e (S.measure.restrict V) = μL :=
    PhysicalChartL2Comparison.metricVolume_map_restrict_compact
      S.metricData.metric a S.measure hGeom.volume L hL hLt
  have he : AEMeasurable e (S.measure.restrict V) :=
    (MetricVolumeChartRestriction.chart_aemeasurable_restrict_source a S.measure).mono_measure
      (Measure.restrict_mono Set.inter_subset_left le_rfl)
  obtain ⟨lo,hi,_hlo,_hhi,_hDensity,_hLower,hUpper⟩ :=
    PhysicalChartL2Comparison.compact_measure_bounds S.metricData.metric a L hL hLt
  let M : ℝ≥0∞ := ENNReal.ofReal hi ^ (1 / (2 : ℝ≥0∞)).toReal
  refine ⟨M, ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top, ?_⟩
  intro N hN hNL f hf C hBound
  have hRestrict : eLpNorm N 2 S.measure = eLpNorm N 2 (S.measure.restrict V) := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hV, Set.indicator_eq_self.mpr hNL]
  have hPoint : ∀ᵐ q ∂S.measure.restrict V, ‖N q‖ ≤ C * ‖(f ∘ e) q‖ :=
    (ae_restrict_mem hV).mono fun q hq => hBound q hq
  have hMapNorm : eLpNorm (f ∘ e) 2 (S.measure.restrict V) = eLpNorm f 2 μL := by
    rw [← hmap, eLpNorm_map_measure hf.stronglyMeasurable.aestronglyMeasurable he]
  have hCoordinate : eLpNorm f 2 μL ≤ M * eLpNorm f 2 volume :=
    (eLpNorm_le_of_measure_le_smul hUpper).trans
      (mul_le_mul_right (eLpNorm_mono_measure f Measure.restrict_le_self) M)
  calc
    _ = eLpNorm N 2 (S.measure.restrict V) := hRestrict
    _ ≤ ENNReal.ofReal C * eLpNorm (f ∘ e) 2 (S.measure.restrict V) :=
      eLpNorm_le_mul_eLpNorm_of_ae_le_mul (hN.mono_measure Measure.restrict_le_self) hPoint 2
    _ = ENNReal.ofReal C * eLpNorm f 2 μL := by rw [hMapNorm]
    _ ≤ ENNReal.ofReal C * (M * eLpNorm f 2 volume) := mul_le_mul_right hCoordinate _
    _ = _ := by rw [← mul_assoc, mul_comm (ENNReal.ofReal C) M]

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002OrdinaryNativeNormIntegration
