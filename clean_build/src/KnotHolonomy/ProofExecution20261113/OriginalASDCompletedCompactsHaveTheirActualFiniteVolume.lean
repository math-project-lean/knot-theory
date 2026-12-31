import KnotHolonomy.ProofExecution20261113.OriginalASDAxisWindowsKeepTheirActualCompactLowerNativeSlots

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient KnotHolonomy.ProofExecution20261113 KnotHolonomy.ProofExecution20261113.OriginalASDLinearizationToNativeFredholm KnotHolonomy.Dots.Development.SingularAnalysis
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal NNReal Pointwise Matrix.Norms.Elementwise InnerProductSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 300000
set_option maxHeartbeats 14000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDCompletedCompactsHaveTheirActualFiniteVolume

universe u

def ExpectedWholeB2283 : Prop :=
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let M := Completion.Ambient disk;
  let P := ASDGeometry.Complement G;
  letI := G.ambientT2;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  S.GeometryConditions →
    (∀ x : M, ∃ O : Set M, IsOpen O ∧ x ∈ O ∧
      S.measure ((fun q : P => q.val) ⁻¹' O) < ⊤) ∧
    (∀ Q : Set M, IsCompact Q →
      S.measure ((fun q : P => q.val) ⁻¹' Q) < ⊤)


open Metric
open scoped MeasureTheory
open private compact_density_upper from
  KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalCompactSetsGiveTheSameNativeOrderOneRellich

private theorem finite_mass_of_compact_volume_bound {Q : Set (Model 4)}
    (hQ : IsCompact Q) (μ : Measure (Model 4)) (c : ℝ≥0∞) (hc : c < ⊤)
    (hμ : μ ≤ c • (volume : Measure (Model 4)).restrict Q) :
    μ Set.univ < ⊤ := by
  apply (Measure.le_iff'.mp hμ Set.univ).trans_lt
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top hc hQ.measure_lt_top

section Geometry

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
variable (S : ASDSetup.Raw.{u} disk ν omega)

local notation "P" => ASDGeometry.Complement S.completion
local notation "M" => Completion.Ambient disk
local notation "E4" => Model 4
local instance : MeasurableSpace P := borel P
local instance : BorelSpace P := ⟨rfl⟩

set_option linter.style.haveILetI false in
private theorem regular_neighborhood_has_finite_volume
    (hGeom : S.GeometryConditions) (a : P) :
    ∃ O : Set M, IsOpen O ∧ a.val ∈ O ∧
      S.measure ((fun q : P => q.val) ⁻¹' O) < ⊤ := by
  letI := S.completion.ambientT2
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let e := extChartAt (𝓡 4) a
  have heT : IsOpen e.target := isOpen_extChartAt_target a
  have haT : e a ∈ e.target := mem_extChartAt_target a
  obtain ⟨ε, hε, hQe⟩ : ∃ ε > 0, Metric.closedBall (e a) ε ⊆ e.target :=
    Metric.nhds_basis_closedBall.mem_iff.mp (heT.mem_nhds haT)
  let Q := Metric.closedBall (e a) ε
  have hQ : IsCompact Q := isCompact_closedBall _ _
  let W := e.source ∩ e ⁻¹' Metric.ball (e a) ε
  let V := e.source ∩ e ⁻¹' Q
  let ι : P → M := Subtype.val
  let O := ι '' W
  have hW : IsOpen W :=
    (continuousOn_extChartAt a).isOpen_inter_preimage (isOpen_extChartAt_source a) Metric.isOpen_ball
  have hO : IsOpen O := S.completion.complementOpen.isOpen.isOpenMap_subtype_val W hW
  refine ⟨O, hO, ⟨a, ⟨mem_extChartAt_source a, Metric.mem_ball_self hε⟩, rfl⟩, ?_⟩
  have hOV : ι ⁻¹' O ⊆ V := by
    rintro q ⟨y, hy, hyq⟩
    have h : y = q := Subtype.val_injective hyq
    exact ⟨h ▸ hy.1, h ▸ Metric.ball_subset_closedBall hy.2⟩
  let g := S.metricData.metric
  have he : AEMeasurable e (S.measure.restrict V) :=
    (MetricVolumeChartRestriction.chart_aemeasurable_restrict_source a S.measure).mono_measure
      (Measure.restrict_mono (show V ⊆ e.source from Set.inter_subset_left) le_rfl)
  have hmap : Measure.map e (S.measure.restrict V) =
      PhysicalChartL2Comparison.chartWeighted S.completion g a Q :=
    PhysicalChartL2Comparison.metricVolume_map_restrict_compact g a S.measure hGeom.volume Q hQ hQe
  obtain ⟨_, hi, _, _, _, _, hUpper⟩ :=
    PhysicalChartL2Comparison.compact_measure_bounds g a Q hQ hQe
  have hFinite : (PhysicalChartL2Comparison.chartWeighted S.completion g a Q) Set.univ < ⊤ :=
    finite_mass_of_compact_volume_bound hQ _ (ENNReal.ofReal hi) ENNReal.ofReal_lt_top hUpper
  have hMass : (PhysicalChartL2Comparison.chartWeighted S.completion g a Q) Set.univ =
      S.measure V := by
    rw [← hmap, Measure.map_apply_of_aemeasurable he MeasurableSet.univ, Set.preimage_univ,
      Measure.restrict_apply_univ]
  exact (measure_mono hOV).trans_lt (hMass ▸ hFinite)

set_option linter.style.haveILetI false in
private theorem axis_neighborhood_has_finite_volume (hGeom : S.GeometryConditions)
    (hP : Nonempty P) (s : Completion.Surface disk) :
    ∃ O : Set M, IsOpen O ∧ Completion.surfaceMap disk s ∈ O ∧
      S.measure ((fun q : P => q.val) ⁻¹' O) < ⊤ := by
  letI := S.completion.ambientT2
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let C := (S.atlas.charts s).chart
  let b := Completion.surfaceMap disk s
  have hb : b ∈ C.chart.target := by
    change b ∈ (S.atlas.charts s).chart.chart.target
    rw [hGeom.atlasReduction.1 s]
    exact hGeom.metric.2.1.1 s
  have hb' : C.chart.symm b ∈ C.chart.source := C.chart.map_target hb
  obtain ⟨ε, hε, hQe⟩ : ∃ ε > 0, Metric.closedBall (C.chart.symm b) ε ⊆ C.chart.source :=
    Metric.nhds_basis_closedBall.mem_iff.mp (C.chart.open_source.mem_nhds hb')
  let Q := Metric.closedBall (C.chart.symm b) ε
  have hQ : IsCompact Q := isCompact_closedBall _ _
  let O := C.chart.target ∩ C.chart.symm ⁻¹' Metric.ball (C.chart.symm b) ε
  have hO : IsOpen O := C.chart.isOpen_inter_preimage_symm Metric.isOpen_ball
  let ιP : P → M := Subtype.val
  let V := ιP ⁻¹' O
  have hιP : Continuous ιP := continuous_subtype_val
  have hV : MeasurableSet V := (hO.preimage hιP).measurableSet
  refine ⟨O, hO, ⟨hb, Metric.mem_ball_self hε⟩, ?_⟩
  let N := ASDGeometry.normalUniformizingCoordinates ν
  let Z := N ⁻¹' Q
  have hZ : IsCompact Z := actual_normal_uniformizing_coordinates_preimage_isCompact ν Q hQ
  let D := ASDAdjoint.OffAxisSource (G := S.completion) ν C
  let ι : D → E4 := Subtype.val
  let φ : D → P := ASDAdjoint.coverPoint ν C
  let e := actualNativeNormalCoordinates S.completion C hP
  let ρ := actualNormalizedCoverDensity ν (S.metricData.surfaceMetrics s)
    (S.metricData.normalConnections s)
  let μc := (volume : Measure E4).withDensity (fun z => ENNReal.ofReal (ρ z))
  let μd := Measure.comap ι μc
  have hVsrc : V ⊆ e.source := by
    rw [actual_native_normal_coordinates_source]
    exact fun q hq => hq.1
  have hVpre : φ ⁻¹' V ⊆ ι ⁻¹' Z := by
    intro z hz
    have hx := z.property.1
    change N z.val ∈ C.chart.source at hx
    have h := Metric.ball_subset_closedBall (show C.chart.symm (φ z).val ∈
      Metric.ball (C.chart.symm b) ε from hz.2)
    change C.chart.symm (C.chart (N z.val)) ∈ Q at h
    change N z.val ∈ Q
    simpa only [C.chart.left_inv hx] using h
  have hφ : MeasurePreserving φ μd (S.measure.restrict e.source) :=
    actual_raw_original_cover_point_measurePreserving S hGeom hP s
  have hD : MeasurableSet D := (actual_original_off_axis_source_open S.completion ν C).measurableSet
  have hι : MeasurePreserving ι μd (μc.restrict D) :=
    ⟨measurable_subtype_coe, map_comap_subtype_coe hD μc⟩
  have hρ : Continuous ρ := (actual_normalized_cover_density_smooth ν _ _
    (hGeom.metric.2.1.2.1 s)).continuous
  obtain ⟨c, hUpper⟩ := compact_density_upper hZ hρ.continuousOn
  have hFinite : μc.restrict Z Set.univ < ⊤ :=
    finite_mass_of_compact_volume_bound hZ _ (c : ℝ≥0∞) ENNReal.coe_lt_top hUpper
  change S.measure V < ⊤
  calc
    S.measure V = (S.measure.restrict e.source) V := by
      rw [Measure.restrict_apply hV, Set.inter_eq_left.mpr hVsrc]
    _ = μd (φ ⁻¹' V) := (hφ.measure_preimage hV.nullMeasurableSet).symm
    _ ≤ μd (ι ⁻¹' Z) := measure_mono hVpre
    _ = μc.restrict D Z := hι.measure_preimage hZ.isClosed.measurableSet.nullMeasurableSet
    _ ≤ μc Z := Measure.restrict_apply_le D Z
    _ = μc.restrict Z Set.univ := (Measure.restrict_apply_univ Z).symm
    _ < ⊤ := hFinite

end Geometry

set_option linter.style.haveILetI false in
/-- The original volume has finite mass near every completed point and over
the physical inverse image of every ambient compact set. -/
theorem the_original_asd_completed_compacts_have_their_actual_finite_volume :
    ExpectedWholeB2283.{u} := by
  classical
  intro K disk ν omega S G M P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  intro hGeom
  have hLocal (x : M) : ∃ O : Set M, IsOpen O ∧ x ∈ O ∧
      S.measure ((fun q : P => q.val) ⁻¹' O) < ⊤ := by
    by_cases hx : x ∈ range (Completion.surfaceMap disk)
    · obtain ⟨s, rfl⟩ := hx
      by_cases hP : Nonempty P
      · exact axis_neighborhood_has_finite_volume S hGeom hP s
      · have hEmpty : (fun q : P => q.val) ⁻¹' (Set.univ : Set M) = ∅ :=
          Set.eq_empty_iff_forall_notMem.mpr (fun q _ => hP ⟨q⟩)
        exact ⟨Set.univ, isOpen_univ, Set.mem_univ _, by simp [hEmpty]⟩
    · exact regular_neighborhood_has_finite_volume S hGeom ⟨x, hx⟩
  refine ⟨hLocal, ?_⟩
  intro Q hQ
  choose O hO hx hμ using hLocal
  obtain ⟨indices, hCover⟩ :=
    hQ.elim_finite_subcover O hO (fun x _ => Set.mem_iUnion.mpr ⟨x, hx x⟩)
  let V (x : M) := (fun q : P => q.val) ⁻¹' O x
  have hPre : (fun q : P => q.val) ⁻¹' Q ⊆ ⋃ x ∈ indices, V x := by
    intro q hq
    obtain ⟨x, hxi⟩ := Set.mem_iUnion.mp (hCover hq)
    obtain ⟨hi, hqO⟩ := Set.mem_iUnion.mp hxi
    exact Set.mem_iUnion.mpr ⟨x, Set.mem_iUnion.mpr ⟨hi, hqO⟩⟩
  exact ((measure_mono hPre).trans (measure_biUnion_finset_le indices V)).trans_lt
    (ENNReal.sum_lt_top.mpr (fun x _ => hμ x))

end KnotHolonomy.ProofExecution20261113.OriginalASDCompletedCompactsHaveTheirActualFiniteVolume
