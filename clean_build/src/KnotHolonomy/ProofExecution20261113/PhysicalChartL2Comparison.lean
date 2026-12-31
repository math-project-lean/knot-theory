import KnotHolonomy.ProofExecution20261113.MetricVolumeChartRestriction
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Function Bundle Manifold MeasureTheory
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open scoped BigOperators Topology ContDiff Manifold Matrix
run_cmd do let err ← IO.getStderr; err.putStrLn "B102_BOUNDARY:BEGIN:NOT_PASS"; err.flush
namespace KnotHolonomy.ProofExecution20261113.PhysicalChartL2Comparison

def chartDensity {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G) : Model 4 → ℝ :=
  AdjointCoordinateDensity.density G g a

theorem chartDensity_full_value {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G) :
    chartDensity G g a = AdjointCoordinateDensity.density G g a := rfl

def chartLebesgue (C : Set (Model 4)) : Measure (Model 4) := volume.restrict C

theorem chartLebesgue_full_value (C : Set (Model 4)) :
    chartLebesgue C = (volume : Measure (Model 4)).restrict C := rfl

def chartWeighted {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
    (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G) (C : Set (Model 4)) :
    Measure (Model 4) := (chartLebesgue C).withDensity (fun z => ENNReal.ofReal (chartDensity G g a z))

theorem chartWeighted_full_value {K : Representative} {d : ImmersedDisk K}
    (G : Completion.Geometry d) (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G)
    (C : Set (Model 4)) : chartWeighted G g a C =
    ((volume : Measure (Model 4)).restrict C).withDensity
      (fun z => ENNReal.ofReal (AdjointCoordinateDensity.density G g a z)) := rfl

def chartPhysical : ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}, letI := G.ambientCharts; letI := G.ambientManifold; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ASDGeometry.VolumeMeasure G → ASDGeometry.Complement G → Set (Model 4) → Measure (ASDGeometry.Complement G) := by
  intro K d G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  exact fun μ a C => μ.restrict ((extChartAt (𝓡 4) a).source ∩ (extChartAt (𝓡 4) a) ⁻¹' C)

theorem chartPhysical_full_value : ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}, letI := G.ambientCharts; letI := G.ambientManifold; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ (μ : ASDGeometry.VolumeMeasure G) (a : ASDGeometry.Complement G) (C : Set (Model 4)), chartPhysical μ a C = μ.restrict ((extChartAt (𝓡 4) a).source ∩ (extChartAt (𝓡 4) a) ⁻¹' C) := by
  intro K d G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro μ a C
  rfl
run_cmd do let err ← IO.getStderr; err.putStrLn "B102_BOUNDARY:COMPACT_MAP:NOT_PASS"; err.flush
theorem metricVolume_map_restrict_compact :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}, letI := G.ambientCharts; letI := G.ambientManifold; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G) (μ : ASDGeometry.VolumeMeasure G), ASDGeometry.MetricVolumeCondition G g μ → ∀ (C : Set (Model 4)), IsCompact C → C ⊆ (extChartAt (𝓡 4) a).target → Measure.map (extChartAt (𝓡 4) a) (μ.restrict ((extChartAt (𝓡 4) a).source ∩ (extChartAt (𝓡 4) a) ⁻¹' C)) = chartWeighted G g a C := by
  intro K d G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro g a μ hμ C hC hCt
  have he := MetricVolumeChartRestriction.chart_aemeasurable_restrict_source a μ
  have hm := Measure.restrict_map_of_aemeasurable he hC.measurableSet
  rw [Measure.restrict_restrict' (isOpen_extChartAt_source a).measurableSet,
    Set.inter_comm] at hm
  rw [chartWeighted_full_value, ← hm,
    AdjointCoordinateDensity.metricVolume_map_density g a μ hμ,
    MeasureTheory.restrict_withDensity hC.measurableSet,
    Measure.restrict_restrict_of_subset hCt]

run_cmd do let err ← IO.getStderr; err.putStrLn "B102_BOUNDARY:COMPACT_BOUNDS:NOT_PASS"; err.flush
theorem density_compact_bounds :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}, letI := G.ambientCharts; letI := G.ambientManifold; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G) (C : Set (Model 4)), IsCompact C → C ⊆ (extChartAt (𝓡 4) a).target → ∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧ ∀ z ∈ C, lo ≤ chartDensity G g a z ∧ chartDensity G g a z ≤ hi := by
  intro K d G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro g a C hC hCt
  have hcont : ContinuousOn (chartDensity G g a) C :=
    (AdjointCoordinateDensity.density_contDiffOn g a).continuousOn.mono hCt
  have hpos : ∀ z ∈ C, 0 < chartDensity G g a z :=
    fun z hz => AdjointCoordinateDensity.density_pos g a z (hCt hz)
  by_cases hn : C.Nonempty
  · obtain ⟨lo, hlo, hbound⟩ := hC.exists_forall_le' hcont hpos
    obtain ⟨z, hz, hmax⟩ := hC.exists_isMaxOn hn hcont
    refine ⟨lo, chartDensity G g a z + 1, hlo, ?_, ?_⟩
    · linarith [hpos z hz]
    · intro x hx
      exact ⟨hbound x hx, le_trans (hmax hx) (le_add_of_nonneg_right (by norm_num))⟩
  · have hempty : C = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    subst C
    exact ⟨1, 1, by norm_num, by norm_num, by simp⟩

run_cmd do let err ← IO.getStderr; err.putStrLn "B102_BOUNDARY:MEASURE_BOUNDS:NOT_PASS"; err.flush
theorem compact_measure_bounds :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}, letI := G.ambientCharts; letI := G.ambientManifold; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G) (C : Set (Model 4)), IsCompact C → C ⊆ (extChartAt (𝓡 4) a).target → ∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧ (∀ z ∈ C, lo ≤ chartDensity G g a z ∧ chartDensity G g a z ≤ hi) ∧ (ENNReal.ofReal lo) • chartLebesgue C ≤ chartWeighted G g a C ∧ chartWeighted G g a C ≤ (ENNReal.ofReal hi) • chartLebesgue C := by
  intro K d G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro g a C hC hCt
  obtain ⟨lo, hi, hlo, hhi, hbound⟩ := density_compact_bounds g a C hC hCt
  refine ⟨lo, hi, hlo, hhi, hbound, ?_, ?_⟩
  · rw [← MeasureTheory.withDensity_const]
    apply MeasureTheory.withDensity_mono
    filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
    exact ENNReal.ofReal_le_ofReal (hbound z hz).1
  · rw [← MeasureTheory.withDensity_const]
    apply MeasureTheory.withDensity_mono
    filter_upwards [ae_restrict_mem hC.measurableSet] with z hz
    exact ENNReal.ofReal_le_ofReal (hbound z hz).2
universe v
run_cmd do let err ← IO.getStderr; err.putStrLn "B102_BOUNDARY:MEMLP_MAP:NOT_PASS"; err.flush
theorem memLp_chartPhysical_iff_weighted :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}, letI := G.ambientCharts; letI := G.ambientManifold; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G) (μ : ASDGeometry.VolumeMeasure G), ASDGeometry.MetricVolumeCondition G g μ → ∀ (C : Set (Model 4)), IsCompact C → C ⊆ (extChartAt (𝓡 4) a).target → ∀ {ι : Type v} [Fintype ι] (f : Model 4 → EuclideanSpace ℝ ι), StronglyMeasurable f → (MemLp (f ∘ (extChartAt (𝓡 4) a)) 2 (chartPhysical μ a C) ↔ MemLp f 2 (chartWeighted G g a C)) := by
  intro K d G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro g a μ hμ C hC hCt ι inst f hf
  have he : AEMeasurable (extChartAt (𝓡 4) a) (chartPhysical μ a C) := by
    rw [chartPhysical_full_value]
    exact (MetricVolumeChartRestriction.chart_aemeasurable_restrict_source a μ).mono_measure
      (Measure.restrict_mono_set μ inter_subset_left)
  have hm : Measure.map (extChartAt (𝓡 4) a) (chartPhysical μ a C) = chartWeighted G g a C := by
    rw [chartPhysical_full_value]
    exact metricVolume_map_restrict_compact g a μ hμ C hC hCt
  have h := memLp_map_measure_iff (p := (2 : ENNReal)) hf.aestronglyMeasurable he
  rw [hm] at h
  exact h.symm
run_cmd do let err ← IO.getStderr; err.putStrLn "B102_BOUNDARY:MEMLP_COMPARE:NOT_PASS"; err.flush
theorem memLp_chartLebesgue_iff_weighted :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}, letI := G.ambientCharts; letI := G.ambientManifold; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G) (C : Set (Model 4)), IsCompact C → C ⊆ (extChartAt (𝓡 4) a).target → ∀ {ι : Type v} [Fintype ι] (f : Model 4 → EuclideanSpace ℝ ι), MemLp f 2 (chartLebesgue C) ↔ MemLp f 2 (chartWeighted G g a C) := by
  intro K d G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro g a C hC hCt ι inst f
  obtain ⟨lo, hi, hlo, hhi, hb, hl, hu⟩ := compact_measure_bounds g a C hC hCt
  have hc0 : ENNReal.ofReal lo ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hlo)
  have hct : ENNReal.ofReal lo ≠ ⊤ := ENNReal.ofReal_ne_top
  have hrev : chartLebesgue C ≤ (ENNReal.ofReal lo)⁻¹ • chartWeighted G g a C := by
    calc
      chartLebesgue C = (ENNReal.ofReal lo)⁻¹ • ((ENNReal.ofReal lo) • chartLebesgue C) := by
        rw [smul_smul, ENNReal.inv_mul_cancel hc0 hct, one_smul]
      _ ≤ (ENNReal.ofReal lo)⁻¹ • chartWeighted G g a C := smul_le_smul_left _ hl
  constructor
  · intro hf
    exact hf.of_measure_le_smul ENNReal.ofReal_ne_top hu
  · intro hf
    exact hf.of_measure_le_smul (ENNReal.inv_ne_top.mpr hc0) hrev
run_cmd do let err ← IO.getStderr; err.putStrLn "B102_BOUNDARY:SQUARED_NORM:NOT_PASS"; err.flush
private theorem sq_norm_le_of_measure_le_smul {α : Type*} [MeasurableSpace α]
    {ι : Type v} [Fintype ι] (f : α → EuclideanSpace ℝ ι) (hf : StronglyMeasurable f)
    {μ ν : Measure α} {c : ENNReal} (h : ν ≤ c • μ) :
    (eLpNorm f 2 ν)^2 ≤ c * (eLpNorm f 2 μ)^2 := by
  have hμ := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (by norm_num) (μ := μ) hf.aestronglyMeasurable
  have hν := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (by norm_num) (μ := ν) hf.aestronglyMeasurable
  have hi := lintegral_mono' h (f := fun x => ‖f x‖ₑ ^ (2 : ℝ)) le_rfl
  rw [lintegral_smul_measure] at hi
  simp only [NNReal.coe_two, ENNReal.coe_two, ENNReal.rpow_ofNat, ENNReal.rpow_natCast] at hμ hν hi
  rw [← hν, ← hμ] at hi
  simpa only [ENNReal.rpow_natCast, smul_eq_mul] using hi

theorem compact_squared_norm_bounds :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}, letI := G.ambientCharts; letI := G.ambientManifold; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G) (C : Set (Model 4)), IsCompact C → C ⊆ (extChartAt (𝓡 4) a).target → ∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧ (∀ z ∈ C, lo ≤ chartDensity G g a z ∧ chartDensity G g a z ≤ hi) ∧ (ENNReal.ofReal lo) • chartLebesgue C ≤ chartWeighted G g a C ∧ chartWeighted G g a C ≤ (ENNReal.ofReal hi) • chartLebesgue C ∧ ∀ {ι : Type v} [Fintype ι] (f : Model 4 → EuclideanSpace ℝ ι), StronglyMeasurable f → ENNReal.ofReal lo * (eLpNorm f 2 (chartLebesgue C))^2 ≤ (eLpNorm f 2 (chartWeighted G g a C))^2 ∧ (eLpNorm f 2 (chartWeighted G g a C))^2 ≤ ENNReal.ofReal hi * (eLpNorm f 2 (chartLebesgue C))^2 := by
  intro K d G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro g a C hC hCt
  obtain ⟨lo, hi, hlo, hhi, hb, hl, hu⟩ := compact_measure_bounds g a C hC hCt
  refine ⟨lo, hi, hlo, hhi, hb, hl, hu, ?_⟩
  intro ι inst f hf
  have hμ := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (by norm_num) (μ := chartLebesgue C) hf.aestronglyMeasurable
  have hω := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : NNReal)) (by norm_num) (μ := chartWeighted G g a C) hf.aestronglyMeasurable
  have hlow := lintegral_mono' hl (f := fun x => ‖f x‖ₑ ^ (2 : ℝ)) le_rfl
  rw [lintegral_smul_measure] at hlow
  constructor
  · simp only [NNReal.coe_two, ENNReal.coe_two, ENNReal.rpow_ofNat, ENNReal.rpow_natCast] at hμ hω hlow
    rw [← hμ, ← hω] at hlow
    simpa only [ENNReal.rpow_natCast, smul_eq_mul] using hlow
  · exact sq_norm_le_of_measure_le_smul f hf hu
run_cmd do let err ← IO.getStderr; err.putStrLn "B102_BOUNDARY:NORM_MAP:NOT_PASS"; err.flush
theorem eLpNorm_chartPhysical_eq_weighted :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}, letI := G.ambientCharts; letI := G.ambientManifold; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ (g : ASDGeometry.Metric G) (a : ASDGeometry.Complement G) (μ : ASDGeometry.VolumeMeasure G), ASDGeometry.MetricVolumeCondition G g μ → ∀ (C : Set (Model 4)), IsCompact C → C ⊆ (extChartAt (𝓡 4) a).target → ∀ {ι : Type v} [Fintype ι] (f : Model 4 → EuclideanSpace ℝ ι), StronglyMeasurable f → eLpNorm (f ∘ (extChartAt (𝓡 4) a)) 2 (chartPhysical μ a C) = eLpNorm f 2 (chartWeighted G g a C) := by
  intro K d G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  letI : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩
  intro g a μ hμ C hC hCt ι inst f hf
  have he : AEMeasurable (extChartAt (𝓡 4) a) (chartPhysical μ a C) := by
    rw [chartPhysical_full_value]
    exact (MetricVolumeChartRestriction.chart_aemeasurable_restrict_source a μ).mono_measure
      (Measure.restrict_mono_set μ inter_subset_left)
  have hm : Measure.map (extChartAt (𝓡 4) a) (chartPhysical μ a C) = chartWeighted G g a C := by
    rw [chartPhysical_full_value]
    exact metricVolume_map_restrict_compact g a μ hμ C hC hCt
  have h := eLpNorm_map_measure (p := (2 : ENNReal)) hf.aestronglyMeasurable he
  rw [hm] at h
  exact h.symm
run_cmd do let err ← IO.getStderr; err.putStrLn "B102_BOUNDARY:SEQUENCE:NOT_PASS"; err.flush
private theorem tendsto_zero_of_le_const_mul {u w : ℕ → ENNReal} {c : ENNReal}
    (hc : c ≠ ⊤) (hbound : ∀ n, u n ≤ c * w n)
    (hw : Filter.Tendsto w Filter.atTop (nhds 0)) :
    Filter.Tendsto u Filter.atTop (nhds 0) := by
  have hc0 : Filter.Tendsto (fun n => c * w n) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, mul_zero] using ((ENNReal.continuous_const_mul hc).tendsto 0).comp hw
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hc0
    (fun _ => bot_le) hbound

theorem chartL2_sequence_tendsto_iff :
    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}, letI := G.ambientCharts; letI := G.ambientManifold; letI : MeasurableSpace (ASDGeometry.Complement G) := borel _; ∀ (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G), ASDGeometry.MetricVolumeCondition G g μ → ∀ (a : ASDGeometry.Complement G) (C : Set (Model 4)), IsCompact C → C ⊆ (extChartAt (𝓡 4) a).target → ∀ {ι : Type v} [Fintype ι] (fs : ℕ → Model 4 → EuclideanSpace ℝ ι) (f : Model 4 → EuclideanSpace ℝ ι), (∀ n, StronglyMeasurable (fs n)) → StronglyMeasurable f → (∀ n, MemLp (fun z => fs n z - f z) 2 (chartLebesgue C)) → (Filter.Tendsto (fun n => eLpNorm (fun z => fs n z - f z) 2 (chartLebesgue C)) Filter.atTop (nhds 0) ↔ Filter.Tendsto (fun n => eLpNorm ((fun z => fs n z - f z) ∘ (extChartAt (𝓡 4) a)) 2 (chartPhysical μ a C)) Filter.atTop (nhds 0)) := by
  intro K d G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro g μ hμ a C hC hCt ι inst fs f hfs hf hmem
  obtain ⟨lo, hi, hlo, hhi, hb, hl, hu⟩ := compact_measure_bounds g a C hC hCt
  have hc0 : ENNReal.ofReal lo ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hlo)
  have hct : ENNReal.ofReal lo ≠ ⊤ := ENNReal.ofReal_ne_top
  have hrev : chartLebesgue C ≤ (ENNReal.ofReal lo)⁻¹ • chartWeighted G g a C := by
    calc
      chartLebesgue C = (ENNReal.ofReal lo)⁻¹ • ((ENNReal.ofReal lo) • chartLebesgue C) := by
        rw [smul_smul, ENNReal.inv_mul_cancel hc0 hct, one_smul]
      _ ≤ (ENNReal.ofReal lo)⁻¹ • chartWeighted G g a C := smul_le_smul_left _ hl
  let q : ℝ := (1 / (2 : ENNReal)).toReal
  have hq : 0 ≤ q := ENNReal.toReal_nonneg
  have hkhi : (ENNReal.ofReal hi)^q ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq ENNReal.ofReal_ne_top
  have hklo : ((ENNReal.ofReal lo)⁻¹)^q ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hq (ENNReal.inv_ne_top.mpr hc0)
  have hstrong (n : ℕ) : StronglyMeasurable (fun z => fs n z - f z) := (hfs n).sub hf
  have hmap (n : ℕ) := eLpNorm_chartPhysical_eq_weighted g a μ hμ C hC hCt (fun z => fs n z - f z) (hstrong n)
  constructor
  · intro h
    apply tendsto_zero_of_le_const_mul hkhi _ h
    intro n
    rw [hmap n]
    simpa only [q, smul_eq_mul] using (eLpNorm_le_of_measure_le_smul (p := (2 : ENNReal)) (f := fun z => fs n z - f z) hu)
  · intro h
    apply tendsto_zero_of_le_const_mul hklo _ h
    intro n
    rw [hmap n]
    simpa only [q, smul_eq_mul] using (eLpNorm_le_of_measure_le_smul (p := (2 : ENNReal)) (f := fun z => fs n z - f z) hrev)
run_cmd do let err ← IO.getStderr; err.putStrLn "B102_BOUNDARY:WHOLE_CONSUMER:NOT_PASS"; err.flush
theorem physicalChartL2Comparison :∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d},
 letI := G.ambientCharts; letI := G.ambientManifold;
 letI : MeasurableSpace (ASDGeometry.Complement G) := borel _;
 ∀ (g : ASDGeometry.Metric G) (μ : ASDGeometry.VolumeMeasure G),
 ASDGeometry.MetricVolumeCondition G g μ →
 ∀ (a : ASDGeometry.Complement G) (C : Set (Model 4)), IsCompact C →
 C ⊆ (extChartAt (𝓡 4) a).target →
 Measure.map (extChartAt (𝓡 4) a) (chartPhysical μ a C) = chartWeighted G g a C ∧
 ∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧
 (∀ z ∈ C, lo ≤ chartDensity G g a z ∧ chartDensity G g a z ≤ hi) ∧
 ENNReal.ofReal lo • chartLebesgue C ≤ chartWeighted G g a C ∧
 chartWeighted G g a C ≤ ENNReal.ofReal hi • chartLebesgue C ∧
 (∀ {ι : Type v} [Fintype ι] (f : Model 4 → EuclideanSpace ℝ ι), StronglyMeasurable f →
   (MemLp f 2 (chartLebesgue C) ↔ MemLp f 2 (chartWeighted G g a C)) ∧
   (MemLp (f ∘ (extChartAt (𝓡 4) a)) 2 (chartPhysical μ a C) ↔ MemLp f 2 (chartLebesgue C)) ∧
   ENNReal.ofReal lo * (eLpNorm f 2 (chartLebesgue C)) ^ 2 ≤
      (eLpNorm (f ∘ (extChartAt (𝓡 4) a)) 2 (chartPhysical μ a C)) ^ 2 ∧
   (eLpNorm (f ∘ (extChartAt (𝓡 4) a)) 2 (chartPhysical μ a C)) ^ 2 ≤
      ENNReal.ofReal hi * (eLpNorm f 2 (chartLebesgue C)) ^ 2) ∧
 (∀ {ι : Type v} [Fintype ι] (fs : ℕ → Model 4 → EuclideanSpace ℝ ι)
   (f : Model 4 → EuclideanSpace ℝ ι), (∀ n, StronglyMeasurable (fs n)) → StronglyMeasurable f →
   (∀ n, MemLp (fun z => fs n z - f z) 2 (chartLebesgue C)) →
   (Filter.Tendsto (fun n => eLpNorm (fun z => fs n z - f z) 2 (chartLebesgue C)) Filter.atTop (nhds 0) ↔
    Filter.Tendsto (fun n => eLpNorm ((fun z => fs n z - f z) ∘ (extChartAt (𝓡 4) a)) 2 (chartPhysical μ a C)) Filter.atTop (nhds 0)))
 := by
  intro K d G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (ASDGeometry.Complement G) := borel _
  intro g μ hμ a C hC hCt
  constructor
  · rw [chartPhysical_full_value]
    exact metricVolume_map_restrict_compact g a μ hμ C hC hCt
  · obtain ⟨lo, hi, hlo, hhi, hb, hl, hu, hn⟩ := compact_squared_norm_bounds g a C hC hCt
    refine ⟨lo, hi, hlo, hhi, hb, hl, hu, ?_, ?_⟩
    · intro ι inst f hf
      have hbase := memLp_chartLebesgue_iff_weighted g a C hC hCt f
      have hmap := memLp_chartPhysical_iff_weighted g a μ hμ C hC hCt f hf
      have hnorm := eLpNorm_chartPhysical_eq_weighted g a μ hμ C hC hCt f hf
      have hbound := hn f hf
      refine ⟨hbase, hmap.trans hbase.symm, ?_, ?_⟩
      · rw [hnorm]
        exact hbound.1
      · rw [hnorm]
        exact hbound.2
    · intro ι inst fs f hfs hf hmem
      exact chartL2_sequence_tendsto_iff g μ hμ a C hC hCt fs f hfs hf hmem
run_cmd do let err ← IO.getStderr; err.putStrLn "B102_BOUNDARY:SOURCE_EOF:NOT_PASS"; err.flush
end KnotHolonomy.ProofExecution20261113.PhysicalChartL2Comparison














