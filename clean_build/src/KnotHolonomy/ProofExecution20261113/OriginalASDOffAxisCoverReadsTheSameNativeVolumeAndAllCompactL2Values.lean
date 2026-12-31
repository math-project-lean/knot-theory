import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientFullAxisSobolev
import KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotientCoverGeometry

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 26000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDOffAxisCoverReadsTheSameNativeVolumeAndAllCompactL2Values

universe u v

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1175:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_48257d71ae4c_B1175_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private theorem offAxisMeasurePreserving {P : Type u} [MeasurableSpace P]
    {A : Set (Model 4)} (hA : MeasurableSet A) {φ : A → P} (hφ : Measurable φ)
    {ρ : Model 4 → ℝ≥0∞} (hρ : Measurable ρ) {μ : Measure P}
    (hIntegral : ∀ (F : P → ℝ≥0∞), Measurable F → ∀ f : Model 4 → ℝ≥0∞,
      (∀ z : A, f z.val = F (φ z)) →
      (∫⁻ x in A, ρ x * f x) = ∫⁻ p, F p ∂μ) :
    MeasurePreserving φ
      ((Measure.comap (Subtype.val : A → Model 4) volume).withDensity (ρ ∘ Subtype.val)) μ := by
  classical
  let ν := Measure.comap (Subtype.val : A → Model 4) volume
  let η := ν.withDensity (ρ ∘ Subtype.val)
  refine ⟨hφ, ?_⟩
  change Measure.map φ η = μ
  apply Measure.ext
  intro T hT
  let F : P → ℝ≥0∞ := T.indicator 1
  have hF : Measurable F := measurable_const.indicator hT
  let f : Model 4 → ℝ≥0∞ := fun x => if hx : x ∈ A then F (φ ⟨x, hx⟩) else 0
  have hf (z : A) : f z.val = F (φ z) := by simp only [f, dite_eq_left z.property]
  have hι : Measurable (Subtype.val : A → Model 4) := measurable_subtype_coe
  calc
    _ = ∫⁻ p, F p ∂Measure.map φ η := (lintegral_indicator_one hT).symm
    _ = ∫⁻ z, F (φ z) ∂η := lintegral_map hF hφ
    _ = ∫⁻ z : A, ρ z.val * F (φ z) ∂ν :=
      lintegral_withDensity_eq_lintegral_mul ν (hρ.comp hι) (hF.comp hφ)
    _ = ∫⁻ z : A, ρ z.val * f z.val ∂ν :=
      lintegral_congr (fun z => congrArg (ρ z.val * ·) (hf z).symm)
    _ = ∫⁻ x in A, ρ x * f x := lintegral_subtype_comap hA (fun x => ρ x * f x)
    _ = ∫⁻ p, F p ∂μ := hIntegral F hF f hf
    _ = _ := lintegral_indicator_one hT

private theorem smulMeasureMono {P : Type u} [MeasurableSpace P] {μ η : Measure P}
    (h : μ ≤ η) (c : ℝ≥0∞) : c • μ ≤ c • η := by
  intro T
  simpa only [Measure.smul_apply, smul_eq_mul] using mul_le_mul_right (h T) c

private theorem compactComap_le_weighted {A Q : Set (Model 4)} (hA : MeasurableSet A)
    (hQ : MeasurableSet Q) {ρ : Model 4 → ℝ≥0∞} {c : ℝ≥0∞} (hc : c ≠ 0) (hcTop : c ≠ ⊤)
    (hmin : ∀ x ∈ Q, c ≤ ρ x) :
    Measure.comap (Subtype.val : A → Model 4) (volume.restrict Q) ≤
      c⁻¹ • (Measure.comap (Subtype.val : A → Model 4) volume).withDensity
        (ρ ∘ Subtype.val) := by
  let ι : A → Model 4 := Subtype.val
  let ν := Measure.comap ι volume
  let νQ := Measure.comap ι (volume.restrict Q)
  let η := ν.withDensity (ρ ∘ ι)
  have hι : MeasurableEmbedding ι := MeasurableEmbedding.subtype_coe hA
  have hPre : MeasurableSet (ι ⁻¹' Q) := hι.measurable hQ
  have hνQ : νQ = ν.restrict (ι ⁻¹' Q) := hι.comap_restrict volume Q
  have hle : c • νQ ≤ η := by
    calc
      _ = νQ.withDensity (fun _ => c) := (withDensity_const c).symm
      _ ≤ νQ.withDensity (ρ ∘ ι) := by
        apply withDensity_mono
        rw [hνQ]
        filter_upwards [ae_restrict_mem hPre] with z hz
        exact hmin (ι z) hz
      _ = η.restrict (ι ⁻¹' Q) := by
        rw [hνQ]
        exact (restrict_withDensity (μ := ν) hPre (ρ ∘ ι)).symm
      _ ≤ _ := Measure.restrict_le_self
  change νQ ≤ c⁻¹ • η
  calc
    νQ = c⁻¹ • (c • νQ) := by rw [smul_smul, ENNReal.inv_mul_cancel hc hcTop, one_smul]
    _ ≤ _ := smulMeasureMono hle _

run_cmd recordBoundary "EXACT_SUBTYPE_MEASURE_AND_COMPACT_DOMINATION_LEMMAS"

private theorem pullback_under_map_bound {Z : Type} [MeasurableSpace Z]
    {P : Type u} [MeasurableSpace P] {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : Z → P} (hφ : Measurable φ) {ν : Measure Z} {μ : Measure P}
    {D : ℝ≥0∞} (hD : D ≠ ⊤) (hMap : Measure.map φ ν ≤ D • μ) :
    (∀ f : P → F, MemLp f 2 μ →
      MemLp (f ∘ φ) 2 ν ∧ eLpNorm (f ∘ φ) 2 ν ≤ D ^ (1/2 : ℝ) * eLpNorm f 2 μ) ∧
    ∀ f g : P → F, f =ᵐ[μ] g → (f ∘ φ) =ᵐ[ν] (g ∘ φ) := by
  constructor
  · intro f hf
    have hMapMem : MemLp f 2 (Measure.map φ ν) := hf.of_measure_le_smul hD hMap
    refine ⟨hMapMem.comp_of_map hφ.aemeasurable, ?_⟩
    have hExp : (1 / (2 : ℝ≥0∞)).toReal = (1/2 : ℝ) := by
      norm_num [ENNReal.toReal_div]
    rw [← eLpNorm_map_measure hMapMem.aestronglyMeasurable hφ.aemeasurable]
    simpa only [hExp, smul_eq_mul] using (eLpNorm_le_of_measure_le_smul (f := f) (p := 2) hMap)
  · intro f g heq
    exact ae_of_ae_map hφ.aemeasurable ((Measure.absolutelyContinuous_of_le_smul hMap).ae_eq heq)

run_cmd recordBoundary "EXACT_MEMLP_NORM_AND_AE_PULLBACK_LEMMA"

set_option linter.style.haveILetI false in
/-- The original off-axis covering reads the native restricted measure
and the same compact ordinary `L²` data. -/
theorem actual_singular_chart_preserves_physical_volume_and_reads_compact_ordinary_L2 :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let E := Model 4;
  let mu := S.measure;
  ∀ hGeom : S.GeometryConditions,
    ∀ (s : Completion.Surface disk) (q : P),
      let C := S.metricData.normalCharts s;
      let U := ASDGeometry.uniformizingSource G ν C;
      let Z := ↥(ASDAdjoint.OffAxisSource (G := G) ν C);
      let ι : Z → E := fun z => z.val;
      let phi : Z → P := ASDAdjoint.coverPoint ν C;
      let e := originalComplementAdaptedChart G C q;
      let rho := fun z : E => ENNReal.ofReal (originalConeVolumeDensity ν (S.metricData.surfaceMetrics s) z);
      let nu := Measure.comap ι (volume : Measure E);
      (S.atlas.charts s).chart = C ∧
      MeasurePreserving phi (nu.withDensity (rho ∘ ι)) (mu.restrict e.target) ∧
      ∀ Q : Set E, IsCompact Q → Q ⊆ U →
        let nuQ := Measure.comap ι ((volume : Measure E).restrict Q);
        ∃ D : ℝ≥0∞, 0 < D ∧ D ≠ ⊤ ∧
          Measure.map phi nuQ ≤ D • mu ∧
          ∀ (F : Type v) [NormedAddCommGroup F] [NormedSpace ℝ F],
            (∀ f : P → F, MemLp f 2 mu →
              MemLp (f ∘ phi) 2 nuQ ∧
              eLpNorm (f ∘ phi) 2 nuQ ≤ D ^ (1/2 : ℝ) * eLpNorm f 2 mu) ∧
            ∀ f g : P → F, f =ᵐ[mu] g → (f ∘ phi) =ᵐ[nuQ] (g ∘ phi) := by
  intro K disk ν omega S G P E mu hGeom s q C U Z ι phi e rho nu
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  let A := ASDAdjoint.OffAxisSource (G := G) ν C
  let N := ASDGeometry.normalUniformizingCoordinates ν
  have hA : IsOpen A := original_off_axis_source_isOpen G ν C
  have hN (z : Z) : N (ι z) ∈ e.source := by
    change z.val ∈ ASDGeometry.normalUniformizingCoordinates ν ⁻¹'
      (originalComplementAdaptedChart G C q).source
    rw [original_adapted_chart_normal_cover_preimage]
    exact z.property
  have hPoint (z : Z) : phi z = e (N (ι z)) := by
    symm
    exact Subtype.ext (original_complement_adapted_chart_value G C q (N (ι z)) (hN z))
  have hNCont : Continuous (N ∘ ι) :=
    (ASDGeometry.normalUniformizingCoordinates_continuous ν).comp continuous_subtype_val
  have hPhiCont : Continuous phi := by
    have heq : phi = e ∘ (N ∘ ι) := funext hPoint
    rw [heq, ← continuousOn_univ]
    exact e.continuousOn.comp hNCont.continuousOn (fun z _ => hN z)
  have hPhi : Measurable phi := hPhiCont.measurable
  have hRho : Measurable rho :=
    (original_cone_volume_density_continuous ν (S.metricData.surfaceMetrics s)).measurable.ennreal_ofReal
  have hRestrict : (volume : Measure E).restrict U = volume.restrict A := by
    apply Measure.restrict_congr_set
    filter_upwards [original_normal_axis_ae_nonzero] with z hz
    apply propext
    change (z ∈ ASDGeometry.uniformizingSource G ν C) ↔ z ∈ ASDAdjoint.OffAxisSource (G := G) ν C
    rw [original_off_axis_source_eq]
    exact ⟨fun h => ⟨h, hz⟩, And.left⟩
  have hMP : MeasurePreserving phi (nu.withDensity (rho ∘ ι)) (mu.restrict e.target) := by
    apply offAxisMeasurePreserving hA.measurableSet hPhi hRho
    intro F hF f hf
    rw [← hRestrict]
    exact original_cover_same_native_weighted_lintegral G ν hGeom.metric.1
      S.metricData hGeom.metric.2.1 S.measure hGeom.volume s q F hF.aemeasurable f hf
  refine ⟨hGeom.atlasReduction.1 s, hMP, ?_⟩
  intro Q hQ _ nuQ
  obtain ⟨c, hc, hMin⟩ := original_cone_volume_density_compact_lower_bound
    hGeom.metric.1 (S.metricData.surfaceMetrics s) Q hQ
  let a := ENNReal.ofReal c
  let D := a⁻¹
  have ha : a ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  have haTop : a ≠ ⊤ := ENNReal.ofReal_ne_top
  have hD : D ≠ ⊤ := ENNReal.inv_ne_top.mpr ha
  have hDom : nuQ ≤ D • nu.withDensity (rho ∘ ι) :=
    compactComap_le_weighted hA.measurableSet hQ.measurableSet ha haTop
      (fun x hx => ENNReal.ofReal_le_ofReal (hMin x hx))
  have hMap : Measure.map phi nuQ ≤ D • mu := by
    calc
      _ ≤ Measure.map phi (D • nu.withDensity (rho ∘ ι)) := Measure.map_mono hDom hPhi
      _ = D • mu.restrict e.target := by
        rw [Measure.map_smul D hPhi.aemeasurable, hMP.map_eq]
      _ ≤ _ := smulMeasureMono Measure.restrict_le_self _
  refine ⟨D, ENNReal.inv_pos.mpr haTop, hD, hMap, ?_⟩
  intro F normF realF
  exact pullback_under_map_bound hPhi hD hMap

run_cmd recordBoundary "EXACT_ACTUAL_OFF_AXIS_NATIVE_VOLUME_AND_COMPACT_L2"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDOffAxisCoverReadsTheSameNativeVolumeAndAllCompactL2Values
