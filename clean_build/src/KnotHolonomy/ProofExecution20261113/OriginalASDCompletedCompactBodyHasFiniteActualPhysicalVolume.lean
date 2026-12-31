import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientReferenceOperator
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientLocalH1L4

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDCompletedCompactBodyHasFiniteActualPhysicalVolume

universe u

open _root_.Topology
open scoped InnerProductSpace
open KnotHolonomy.ProofExecution20261113

private def recordBoundary (stage : String) : IO Unit := do
  let msg := s!"B1499:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn msg
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_627e2120b1b8_B1499_BOUNDARIES.log" .append fun out => do
      out.putStrLn msg
      out.flush

run_cmd recordBoundary "ACTUAL_IMPORTS_READY"


set_option linter.style.haveILetI false in
set_option backward.isDefEq.respectTransparency false in
private theorem finiteAxisNeighborhood
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ (_q₀ : ASDGeometry.Complement S.completion) (s : Completion.Surface disk),
      ∃ V : Set (Completion.Ambient disk), IsOpen V ∧ Completion.surfaceMap disk s ∈ V ∧
        (S.measure : Measure (ASDGeometry.Complement S.completion))
          {q | q.val ∈ V} < ⊤ := by
  classical
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro q₀ s
  let C := (S.atlas.charts s).chart
  obtain ⟨χ,V,_,hc,hs,hV,hx,hVtarget,hone⟩ :=
    original_axis_neighborhood_has_cutoff_one_on_every_cover_preimage G ν C
      (Completion.surfaceMap disk s) (S.atlas.covers_surface s) ⟨s,rfl⟩
  let Ω : Set P := {q | q.val ∈ V}
  let μ : Measure P := S.measure
  let target := (originalComplementAdaptedChart G C q₀).target
  have hΩopen : IsOpen Ω := hV.preimage continuous_subtype_val
  have hΩ : MeasurableSet Ω := hΩopen.measurableSet
  have hΩtarget : Ω ⊆ target := by
    change Ω ⊆ (originalComplementAdaptedChart G C q₀).target
    rw [original_complement_adapted_chart_target]
    exact fun q hq => hVtarget hq
  let Q := tsupport χ
  have hQD : Q ⊆ ASDGeometry.uniformizingSource G ν (S.metricData.normalCharts s) := by
    rw [← hGeom.atlasReduction.1 s]
    exact hs
  have hupper := original_same_native_integral_le_compact_cover_integral G ν hGeom.metric.1
    S.metricData hGeom.metric.2.1 S.measure hGeom.volume s q₀ Q hc hQD
  rw [← hGeom.atlasReduction.1 s] at hupper
  obtain ⟨M,_,hM⟩ := hupper
  let F : P → ℝ≥0∞ := Ω.indicator 1
  have hF : AEMeasurable F μ := (measurable_const.indicator hΩ).aemeasurable
  let f : Model 4 → ℝ≥0∞ := fun z =>
    if hz : z ∈ ASDAdjoint.OffAxisSource (G := G) ν C
    then F (ASDAdjoint.coverPoint ν C ⟨z,hz⟩) else 0
  have hf (z : ASDAdjoint.OffAxisSource (G := G) ν C) :
      f z.val = F (ASDAdjoint.coverPoint ν C z) := by
    simp only [f,dite_eq_left z.property]
  have hSupport (z : Model 4) (_ : z ∈ ASDGeometry.uniformizingSource G ν C) (hzQ : z ∉ Q) :
      f z = 0 := by
    by_cases hz : z ∈ ASDAdjoint.OffAxisSource (G := G) ν C
    · have hn : ASDAdjoint.coverPoint ν C ⟨z,hz⟩ ∉ Ω := by
        intro hzV
        have hχ : χ z ≠ 0 := by rw [hone ⟨z,hz⟩ hzV]; exact one_ne_zero
        exact hzQ (subset_closure hχ)
      simp only [f,dite_eq_left hz,F,Set.indicator_of_notMem hn]
    · simp only [f,dite_eq_right hz]
  have hBound (z : Model 4) : f z ≤ 1 := by
    by_cases hz : z ∈ ASDAdjoint.OffAxisSource (G := G) ν C
    · change (if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν C
        then F (ASDAdjoint.coverPoint ν C ⟨z,h⟩) else 0) ≤ 1
      rw [dite_eq_left hz]
      exact Set.indicator_le_self' (fun _ _ => zero_le_one) _
    · simp only [f,dite_eq_right hz,zero_le]
  have hIntegral : (∫⁻ q in target, F q ∂μ) = μ Ω := by
    change (∫⁻ q in target, Ω.indicator (1 : P → ℝ≥0∞) q ∂μ) = _
    rw [lintegral_indicator_one hΩ, Measure.restrict_apply hΩ, Set.inter_eq_left.mpr hΩtarget]
  have hCover : (∫⁻ z in Q, f z) ≤ (volume : Measure (Model 4)) Q := by
    calc
      _ ≤ ∫⁻ _ in Q, (1 : ℝ≥0∞) := lintegral_mono hBound
      _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ, one_mul]
  refine ⟨V,hV,hx,?_⟩
  change μ Ω < ⊤
  rw [← hIntegral]
  apply (hM F hF f hf hSupport).trans_lt
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hCover.trans_lt hc.measure_lt_top)

run_cmd recordBoundary "ACTUAL_AXIS_NEIGHBORHOOD_VOLUME_VIA_COMPACT_COVER"

set_option linter.style.haveILetI false in
private theorem compact_chart_measure_lt_top
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    let G := S.completion;
    let P := ASDGeometry.Complement G;
    letI := G.ambientCharts;
    letI := G.ambientManifold;
    letI : MeasurableSpace P := borel P;
    ∀ (a : P) (L : Set (Model 4)), IsCompact L → L ⊆ (extChartAt (𝓡 4) a).target →
      (S.measure : Measure P) ((extChartAt (𝓡 4) a).symm '' L) < ⊤ := by
  intro G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro a L hL hTarget
  let c := extChartAt (𝓡 4) a
  let H := c.symm '' L
  let μ : Measure P := S.measure
  have hPre : c ⁻¹' L ∩ c.source = H := by
    ext q
    constructor
    · rintro ⟨hqL, hqS⟩
      exact ⟨c q, hqL, c.left_inv hqS⟩
    · rintro ⟨z, hz, rfl⟩
      have hzT := hTarget hz
      exact ⟨by change c (c.symm z) ∈ L; rwa [c.right_inv hzT], c.map_target hzT⟩
  let ρ := AdjointCoordinateDensity.density G S.metricData.metric a
  have hmap : Measure.map c (μ.restrict c.source) L = μ H := by
    rw [Measure.map_apply_of_aemeasurable
      (MetricVolumeChartRestriction.chart_aemeasurable_restrict_source a μ) hL.measurableSet,
      Measure.restrict_apply' (isOpen_extChartAt_source a).measurableSet, hPre]
  have hVol := AdjointCoordinateDensity.metricVolume_map_density S.metricData.metric a μ hGeom.volume
  have hρ : ContinuousOn ρ L :=
    (AdjointCoordinateDensity.density_contDiffOn S.metricData.metric a).continuousOn.mono hTarget
  obtain ⟨B, hB⟩ := hL.bddAbove_image hρ
  have hV : (volume : Measure (Model 4)).restrict c.target L < ⊤ :=
    (Measure.restrict_le_self (s := c.target) (μ := (volume : Measure (Model 4))) L).trans_lt
      hL.measure_lt_top
  rw [← hmap, hVol, withDensity_apply _ hL.measurableSet]
  have hUpper : ENNReal.ofReal B * (volume : Measure (Model 4)).restrict c.target L < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hV
  apply lt_of_le_of_lt _ hUpper
  calc
    _ ≤ ∫⁻ _ in L, ENNReal.ofReal B ∂(volume : Measure (Model 4)).restrict c.target := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hL.measurableSet] with z hz
      exact ENNReal.ofReal_le_ofReal (hB ⟨z, hz, rfl⟩)
    _ = ENNReal.ofReal B * (volume : Measure (Model 4)).restrict c.target L := by
      rw [lintegral_const, Measure.restrict_apply_univ]


set_option linter.style.haveILetI false in
set_option backward.isDefEq.respectTransparency false in
private theorem finiteRegularCompactSet
    {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (hGeom : S.GeometryConditions) :
    letI : MeasurableSpace (ASDGeometry.Complement S.completion) := borel _
    ∀ L : Set (ASDGeometry.Complement S.completion), IsCompact L →
      (S.measure : Measure (ASDGeometry.Complement S.completion)) L < ⊤ := by
  classical
  let G := S.completion
  let P := ASDGeometry.Complement G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI : MeasurableSpace P := borel P
  let μ : Measure P := S.measure
  intro L hL
  have hLocal (p : P) : ∃ U : Set P, IsOpen U ∧ p ∈ U ∧ μ U < ⊤ := by
    let c := extChartAt (𝓡 4) p
    obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp (extChartAt_target_mem_nhds (I := 𝓡 4) p)
    let ρ := ε / 2
    have hρ : 0 < ρ := half_pos hε
    let Q := Metric.closedBall (c p) ρ
    have hQ : Q ⊆ c.target := (Metric.closedBall_subset_ball (half_lt_self hε)).trans hBall
    let U := c.source ∩ c ⁻¹' Metric.ball (c p) ρ
    have hU : IsOpen U := (continuousOn_extChartAt (I := 𝓡 4) p).isOpen_inter_preimage
      (isOpen_extChartAt_source p) Metric.isOpen_ball
    have hSub : U ⊆ c.symm '' Q := by
      intro q hq
      exact ⟨c q, Metric.ball_subset_closedBall hq.2, c.left_inv hq.1⟩
    have hμQ : μ (c.symm '' Q) < ⊤ :=
      compact_chart_measure_lt_top S hGeom p Q (isCompact_closedBall _ _) hQ
    exact ⟨U,hU,⟨mem_extChartAt_source p, Metric.mem_ball_self hρ⟩,(measure_mono hSub).trans_lt hμQ⟩
  choose U hU hMem hFin using hLocal
  have hCov : L ⊆ ⋃ q : P, U q := fun q _ => mem_iUnion.mpr ⟨q,hMem q⟩
  obtain ⟨t,ht⟩ := hL.elim_finite_subcover U hU hCov
  exact (measure_mono ht).trans_lt ((measure_biUnion_finset_le t U).trans_lt
    (ENNReal.sum_lt_top.mpr fun q _ => hFin q))

run_cmd recordBoundary "ALL_ACTUAL_COMPACT_REGULAR_SETS_HAVE_FINITE_VOLUME"

set_option linter.style.haveILetI false in
set_option backward.isDefEq.respectTransparency false in
theorem the_actual_original_measure_is_finite_on_each_completed_compact_body :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI : MeasurableSpace P := borel P;
  S.GeometryConditions →
  ∀ height : ℝ, (S.measure : Measure P) {q : P | q.val ∈ originalCompletionCompactBody disk height} < ⊤
:= by
  classical
  intro K disk ν omega S G P
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  letI := G.surfaceCharts
  letI := G.surfaceManifold
  intro hGeom height
  let μ : Measure P := S.measure
  let B := originalCompletionCompactBody disk height
  by_cases hP : Nonempty P
  · let q₀ : P := Classical.choice hP
    let face := Completion.surfaceMap disk
    let hLocal := finiteAxisNeighborhood S hGeom q₀
    choose V hVopen hVa hVfinite using hLocal
    let W (s : Completion.Surface disk) := face ⁻¹' V s
    have hWopen (s : Completion.Surface disk) : IsOpen (W s) :=
      (hVopen s).preimage G.surfaceEmbedding.isEmbedding.continuous
    have hCov : face ⁻¹' B ⊆ ⋃ s, W s := fun s _ => mem_iUnion.mpr ⟨s,hVa s⟩
    obtain ⟨t,ht⟩ := (original_surface_axis_in_compact_body_isCompact G height).elim_finite_subcover
      W hWopen hCov
    let N : Set (Completion.Ambient disk) := ⋃ s ∈ t, V s
    have hN : IsOpen N := isOpen_iUnion fun s => isOpen_iUnion fun _ => hVopen s
    have hAxis (s : Completion.Surface disk) (hs : face s ∈ B) : face s ∈ N := by
      obtain ⟨a, ha, hsa⟩ := mem_iUnion₂.mp (ht hs)
      exact mem_iUnion₂.mpr ⟨a,ha,hsa⟩
    let regular : Set P := (fun q : P => q.val) ⁻¹' (B \ N)
    have hRegular : IsCompact regular :=
      original_body_away_from_axis_neighborhood_isCompact_in_complement G height N hN hAxis
    have hRegularFin : μ regular < ⊤ := finiteRegularCompactSet S hGeom regular hRegular
    let A (s : Completion.Surface disk) : Set P := {q | q.val ∈ V s}
    have hAxisFin : μ (⋃ s ∈ t, A s) < ⊤ := (measure_biUnion_finset_le t A).trans_lt
      (ENNReal.sum_lt_top.mpr fun s _ => hVfinite s)
    have hSub : {q : P | q.val ∈ B} ⊆ (⋃ s ∈ t, A s) ∪ regular := by
      intro q hq
      by_cases hqN : q.val ∈ N
      · obtain ⟨s, hs, hv⟩ := mem_iUnion₂.mp hqN
        exact Or.inl (mem_iUnion₂.mpr ⟨s,hs,hv⟩)
      · exact Or.inr ⟨hq,hqN⟩
    exact (measure_mono hSub).trans_lt ((measure_union_le _ _).trans_lt
      (ENNReal.add_lt_top.mpr ⟨hAxisFin,hRegularFin⟩))
  · have hEmpty : {q : P | q.val ∈ B} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro q _
      exact hP ⟨q⟩
    change μ {q : P | q.val ∈ B} < ⊤
    rw [hEmpty, measure_empty]
    exact ENNReal.zero_lt_top

run_cmd recordBoundary "LITERAL_COMPACT_BODY_PHYSICAL_MEASURE_FINITE"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDCompletedCompactBodyHasFiniteActualPhysicalVolume
