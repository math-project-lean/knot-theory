import KnotHolonomy.ProofExecution20261113.OriginalASDCompactChartDivergenceHasItsActualMetricVolumeCancellation

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 8000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDMetricVolumeHasFullSupport

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1069:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_7e13fe935026_B1069_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

open KnotHolonomy.ProofExecution20261113

theorem the_same_original_metric_volume_is_positive_on_every_nonempty_open_set :
∀ {K : Representative} {disk : ImmersedDisk K}
    (G : Completion.Geometry disk) (g : ASDGeometry.Metric G)
    (μ : ASDGeometry.VolumeMeasure G),
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
  ASDGeometry.MetricVolumeCondition G g μ → Measure.IsOpenPosMeasure μ
:= by
  intro K disk G g μ
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let P := ASDGeometry.Complement G
  let _ : MeasurableSpace P := borel P
  let _ : BorelSpace P := ⟨rfl⟩
  intro hVolume
  constructor
  intro U hU hNonempty
  obtain ⟨a, ha⟩ := hNonempty
  let c := extChartAt (𝓡 4) a
  let ρ := AdjointCoordinateDensity.density G g a
  let center := c a
  let lower := ρ center / 2
  have hSource : IsOpen c.source := isOpen_extChartAt_source a
  have hTarget : IsOpen c.target := isOpen_extChartAt_target a
  have haSource : a ∈ c.source := mem_extChartAt_source a
  have hCenter : center ∈ c.target := mem_extChartAt_target a
  have hρCenter : 0 < ρ center := AdjointCoordinateDensity.density_pos (G := G) g a center hCenter
  have hLower : 0 < lower := half_pos hρCenter
  let W := (c.target ∩ c.symm ⁻¹' U) ∩ (c.target ∩ ρ ⁻¹' Ioi lower)
  have hWT : W ⊆ c.target := fun _ hz => hz.1.1
  have hWOpen : IsOpen W :=
    ((continuousOn_extChartAt_symm (I := 𝓡 4) a).isOpen_inter_preimage hTarget hU).inter
      ((AdjointCoordinateDensity.density_contDiffOn (G := G) g a).continuousOn.isOpen_inter_preimage
        hTarget isOpen_Ioi)
  have hWCenter : center ∈ W := by
    refine ⟨⟨hCenter, ?_⟩, ⟨hCenter, ?_⟩⟩
    · change c.symm (c a) ∈ U
      rwa [c.left_inv haSource]
    · change lower < ρ center
      exact half_lt_self hρCenter
  have hSub : c ⁻¹' W ∩ c.source ⊆ U := by
    intro q hq
    have hq' : c.symm (c q) ∈ U := hq.1.1.2
    rwa [c.left_inv hq.2] at hq'
  let m : Measure (Model 4) := volume
  have hLebesgue : 0 < m W := hWOpen.measure_pos m ⟨center, hWCenter⟩
  have hChart : AEMeasurable c (μ.restrict c.source) :=
    MetricVolumeChartRestriction.chart_aemeasurable_restrict_source (G := G) a μ
  have hMass : μ (c ⁻¹' W ∩ c.source) = ∫⁻ z in W, ENNReal.ofReal (ρ z) ∂m := by
    have hEq := congrArg (fun η : Measure (Model 4) => η W)
      (AdjointCoordinateDensity.metricVolume_map_density (G := G) g a μ hVolume)
    change Measure.map c (μ.restrict c.source) W =
      ((m.restrict c.target).withDensity (fun z => ENNReal.ofReal (ρ z))) W at hEq
    rw [Measure.map_apply_of_aemeasurable hChart hWOpen.measurableSet,
      Measure.restrict_apply' hSource.measurableSet, withDensity_apply _ hWOpen.measurableSet,
      Measure.restrict_restrict_of_subset hWT] at hEq
    exact hEq
  have hIntegral :
      (∫⁻ _ in W, ENNReal.ofReal lower ∂m) ≤ ∫⁻ z in W, ENNReal.ofReal (ρ z) ∂m := by
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := m) hWOpen.measurableSet] with z hz
    exact ENNReal.ofReal_le_ofReal (le_of_lt hz.2.2)
  rw [setLIntegral_const, ← hMass] at hIntegral
  have hPositive : 0 < ENNReal.ofReal lower * m W := bot_lt_iff_ne_bot.mpr
    (mul_ne_zero (ENNReal.ofReal_pos.mpr hLower).ne' hLebesgue.ne')
  exact ((hPositive.trans_le hIntegral).trans_le (measure_mono hSub)).ne'

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDMetricVolumeHasFullSupport
