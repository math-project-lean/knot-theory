import KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryBodyCoefficientsNormalizeInTheirSameActualSmallCell
import KnotHolonomy.ProofExecution20261113.OriginalASDCompactChartDivergenceHasItsActualMetricVolumeCancellation
import KnotHolonomy.ProofExecution20261113.PhysicalChartL2Comparison

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise Matrix.Norms.Elementwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 20000000

open scoped InnerProductSpace
namespace KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryChartL2HasItsActualReadAndZeroExtension

universe u

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1230:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_05239a65f0e4_B1230_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

private theorem realize_bounded_l2_map
    {P V A : Type*} [MeasurableSpace P] [MeasurableSpace V]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    {μ : Measure P} {haar : Measure V} (C : ℝ) (value : Lp A 2 μ → V → A)
    (hMem : ∀ f, MemLp (value f) 2 haar)
    (hAdd : ∀ f g, value (f + g) =ᵐ[haar] value f + value g)
    (hSmul : ∀ (r : ℝ) f, value (r • f) =ᵐ[haar] r • value f)
    (hBound : ∀ f, (eLpNorm (value f) 2 haar).toReal ≤ C * ‖f‖) :
    ∃ R : Lp A 2 μ →L[ℝ] Lp A 2 haar,
      (∀ f, (fun z => R f z) =ᵐ[haar] value f) ∧ ∀ f, ‖R f‖ ≤ C * ‖f‖ := by
  let Rl : Lp A 2 μ →ₗ[ℝ] Lp A 2 haar :=
    { toFun := fun f => (hMem f).toLp (value f)
      map_add' := by
        intro f g
        apply Lp.ext
        exact ((hMem (f + g)).coeFn_toLp.trans (hAdd f g)).trans
          ((Lp.coeFn_add _ _).trans ((hMem f).coeFn_toLp.add (hMem g).coeFn_toLp)).symm
      map_smul' := by
        intro r f
        apply Lp.ext
        exact ((hMem (r • f)).coeFn_toLp.trans (hSmul r f)).trans
          ((Lp.coeFn_smul r _).trans ((hMem f).coeFn_toLp.const_smul r)).symm }
  have hNorm (f : Lp A 2 μ) : ‖Rl f‖ ≤ C * ‖f‖ := by
    change ‖(hMem f).toLp (value f)‖ ≤ C * ‖f‖
    simpa only [Lp.norm_toLp] using hBound f
  exact ⟨Rl.mkContinuous C hNorm, fun f => (hMem f).coeFn_toLp, hNorm⟩

private theorem real_l2_bound {a b k : ℝ≥0∞} (hk : k ≠ ⊤) (hb : b ≠ ⊤)
    (h : a ≤ k ^ (1 / (2 : ℝ≥0∞)).toReal * b) :
    a.toReal ≤ (1 + (k ^ (1 / (2 : ℝ≥0∞)).toReal).toReal) * b.toReal := by
  have hPow := ENNReal.rpow_ne_top_of_nonneg (y := (1 / (2 : ℝ≥0∞)).toReal)
    ENNReal.toReal_nonneg hk
  have hReal := ENNReal.toReal_mono (ENNReal.mul_ne_top hPow hb) h
  rw [ENNReal.toReal_mul] at hReal
  exact hReal.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)) ENNReal.toReal_nonneg)

run_cmd recordBoundary "BOUNDED_L2_REPRESENTATIVE_HELPERS_CHECKED"

set_option linter.unusedTactic false in
private theorem measured_chart_l2
    {P V A : Type*} [MeasurableSpace P] [MeasurableSpace V]
    [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    (μ : Measure P) (ν : Measure V) (s : Set P) (Q : Set V)
    (hs : MeasurableSet s) (hQ : MeasurableSet Q)
    (c : P → V) (b : V → P) (ρ : V → ℝ)
    (hc : AEMeasurable c (μ.restrict s))
    (hb : AEMeasurable b ((ν.restrict Q).withDensity (fun z => ENNReal.ofReal (ρ z))))
    (hLeft : ∀ x ∈ s, b (c x) = x)
    (hRight : ∀ z ∈ Q, c (b z) = z) (hBack : MapsTo b Q s)
    (hMap : Measure.map c (μ.restrict s) =
      (ν.restrict Q).withDensity (fun z => ENNReal.ofReal (ρ z)))
    (hρ : AEMeasurable ρ (ν.restrict Q)) (hρpos : ∀ z ∈ Q, 0 ≤ ρ z)
    (lower upper : ℝ≥0∞) (hLower : lower ≠ ⊤) (hUpper : upper ≠ ⊤)
    (hLo : ν.restrict Q ≤ lower • (ν.restrict Q).withDensity (fun z => ENNReal.ofReal (ρ z)))
    (hHi : (ν.restrict Q).withDensity (fun z => ENNReal.ofReal (ρ z)) ≤ upper • ν.restrict Q) :
    let Y := Lp A 2 μ
    let H := Lp A 2 (ν.restrict Q)
    ∃ Dr > (0 : ℝ), ∃ De > (0 : ℝ), ∃ (R : Y →L[ℝ] H) (E : H →L[ℝ] Y),
      (∀ f : Y, (fun z => R f z) =ᵐ[ν.restrict Q] fun z => f (b z)) ∧
      (∀ h : H, (fun x => E h x) =ᵐ[μ] s.indicator (fun x => h (c x))) ∧
      (∀ f : Y, ‖R f‖ ≤ Dr * ‖f‖) ∧ (∀ h : H, ‖E h‖ ≤ De * ‖h‖) ∧
      R.comp E = ContinuousLinearMap.id ℝ H ∧
      (∀ f : Y, (fun x => E (R f) x) =ᵐ[μ] s.indicator (fun x => f x)) ∧
      (∀ f h : Y, (fun x => f x) =ᵐ[μ.restrict sᶜ] (fun _ => 0) →
        (fun x => h x) =ᵐ[μ.restrict sᶜ] (fun _ => 0) → R f = R h → f = h) ∧
      ∀ f h : H,
        (∫ x : P, inner ℝ (E f x) (E h x) ∂μ) =
          ∫ z : V, ρ z * inner ℝ (f z) (h z) ∂(ν.restrict Q) := by
  classical
  intro Y H
  let m := μ.restrict s
  let haar := ν.restrict Q
  let w := haar.withDensity (fun z => ENNReal.ofReal (ρ z))
  have hMapOn : Measure.map c m = w := hMap
  have hInvMap : Measure.map b w = m := calc
    _ = Measure.map b (Measure.map c m) := congrArg (Measure.map b) hMapOn.symm
    _ = Measure.map (b ∘ c) m := by
      have hbMap : AEMeasurable b (Measure.map c m) := hMapOn.symm ▸ hb
      exact hbMap.map_map_of_aemeasurable hc
    _ = m := (Measure.map_congr (ae_restrict_of_forall_mem hs hLeft)).trans Measure.map_id
  have hLoAE := (Measure.absolutelyContinuous_of_le_smul hLo).ae_le
  have hHiAE := (Measure.absolutelyContinuous_of_le_smul hHi).ae_le
  have pullBack {p : P → Prop} (hp : ∀ᵐ x ∂m, p x) : ∀ᵐ z ∂haar, p (b z) :=
    (ae_of_ae_map hb (hInvMap.symm ▸ hp)).filter_mono hLoAE
  have pullChart {p : V → Prop} (hp : ∀ᵐ z ∂haar, p z) : ∀ᵐ x ∂m, p (c x) :=
    ae_of_ae_map hc (hMapOn.symm ▸ hp.filter_mono hHiAE)
  let read (f : Y) := fun z => f (b z)
  let extend (f : H) := s.indicator (fun x => f (c x))
  have hReadBase (f : Y) : MemLp (fun x => f x) 2 (Measure.map b w) :=
    hInvMap.symm ▸ (Lp.memLp f).restrict s
  have hReadMem (f : Y) : MemLp (read f) 2 haar :=
    ((hReadBase f).comp_of_map hb).of_measure_le_smul hLower hLo
  have hDensityMem (f : H) : MemLp (fun z => f z) 2 w :=
    (Lp.memLp f).of_measure_le_smul hUpper hHi
  have hExtendMapped (f : H) : MemLp (fun z => f z) 2 (Measure.map c m) :=
    hMapOn.symm ▸ hDensityMem f
  have hExtendMem (f : H) : MemLp (extend f) 2 μ :=
    (memLp_indicator_iff_restrict hs).2 ((hExtendMapped f).comp_of_map hc)
  have hReadAdd (f g : Y) : read (f + g) =ᵐ[haar] read f + read g :=
    pullBack ((Lp.coeFn_add f g).restrict)
  have hReadSmul (r : ℝ) (f : Y) : read (r • f) =ᵐ[haar] r • read f :=
    pullBack ((Lp.coeFn_smul r f).restrict)
  have hExtendAdd (f g : H) : extend (f + g) =ᵐ[μ] extend f + extend g := by
    filter_upwards [(ae_restrict_iff' hs).1 (pullChart (Lp.coeFn_add f g))] with x hx
    by_cases hxs : x ∈ s
    · simpa only [extend, Set.indicator_of_mem hxs, Pi.add_apply] using hx hxs
    · simp [extend, hxs]
  have hExtendSmul (r : ℝ) (f : H) : extend (r • f) =ᵐ[μ] r • extend f := by
    filter_upwards [(ae_restrict_iff' hs).1 (pullChart (Lp.coeFn_smul r f))] with x hx
    by_cases hxs : x ∈ s
    · simpa only [extend, Set.indicator_of_mem hxs, Pi.smul_apply] using hx hxs
    · simp [extend, hxs]
  let power : ℝ := (1 / (2 : ℝ≥0∞)).toReal
  let Dr := 1 + (lower ^ power).toReal
  let De := 1 + (upper ^ power).toReal
  have hReadBound (f : Y) : (eLpNorm (read f) 2 haar).toReal ≤ Dr * ‖f‖ := by
    rw [Lp.norm_def]
    apply real_l2_bound hLower (Lp.eLpNorm_ne_top f)
    calc
      eLpNorm (read f) 2 haar ≤ lower ^ power * eLpNorm (read f) 2 w := by
        simpa only [power, smul_eq_mul] using (eLpNorm_le_of_measure_le_smul
          (p := 2) (f := read f) hLo)
      _ = lower ^ power * eLpNorm (fun x => f x) 2 m := by
        have hNorm : eLpNorm (read f) 2 w = eLpNorm (fun x => f x) 2 (Measure.map b w) :=
          (eLpNorm_map_measure (p := 2) (hReadBase f).aestronglyMeasurable hb).symm
        rw [hNorm, hInvMap]
      _ ≤ lower ^ power * eLpNorm (fun x => f x) 2 μ :=
        mul_le_mul_of_nonneg_left (eLpNorm_mono_measure _ Measure.restrict_le_self)
          (show (0 : ℝ≥0∞) ≤ lower ^ power from zero_le)
  have hExtendBound (f : H) : (eLpNorm (extend f) 2 μ).toReal ≤ De * ‖f‖ := by
    rw [Lp.norm_def]
    apply real_l2_bound hUpper (Lp.eLpNorm_ne_top f)
    calc
      eLpNorm (extend f) 2 μ = eLpNorm (fun x => f (c x)) 2 m :=
        eLpNorm_indicator_eq_eLpNorm_restrict hs
      _ = eLpNorm (fun z => f z) 2 w := by
        exact (eLpNorm_map_measure (p := 2) (hExtendMapped f).aestronglyMeasurable hc).symm.trans
          (congrArg (fun measure : Measure V => eLpNorm (fun z => f z) 2 measure) hMapOn)
      _ ≤ upper ^ power * eLpNorm (fun z => f z) 2 haar := by
        simpa only [power, smul_eq_mul] using (eLpNorm_le_of_measure_le_smul
          (p := 2) (f := fun z => f z) hHi)
  obtain ⟨R, hR, hRN⟩ := realize_bounded_l2_map Dr read hReadMem hReadAdd hReadSmul hReadBound
  obtain ⟨E, hE, hEN⟩ := realize_bounded_l2_map De extend hExtendMem hExtendAdd hExtendSmul hExtendBound
  run_tac liftM (recordBoundary "ACTUAL_L2_READ_AND_ZERO_EXTENSION_BOUNDED")
  have hRE : R.comp E = ContinuousLinearMap.id ℝ H := by
    apply ContinuousLinearMap.ext
    intro f
    apply Lp.ext
    filter_upwards [hR (E f), pullBack ((hE f).restrict), ae_restrict_mem hQ] with z hr he hz
    change R (E f) z = f z
    simpa only [read, extend, Set.indicator_of_mem (hBack hz), hRight z hz] using hr.trans he
  have hER (f : Y) : (fun x => E (R f) x) =ᵐ[μ] s.indicator (fun x => f x) := by
    filter_upwards [hE (R f), (ae_restrict_iff' hs).1 (pullChart (hR f))] with x he hr
    by_cases hx : x ∈ s
    · simpa only [extend, Set.indicator_of_mem hx, read, hLeft x hx, hr hx] using he
    · simpa only [extend, Set.indicator_of_notMem hx] using he
  refine ⟨Dr, by dsimp [Dr]; positivity, De, by dsimp [De]; positivity,
    R, E, hR, hE, hRN, hEN, hRE, hER, ?_, ?_⟩
  · intro f g hf hg hEq
    apply Lp.ext
    have hOn : ∀ᵐ x ∂m, f x = g x := by
      filter_upwards [(hER f).restrict, (hER g).restrict, ae_restrict_mem hs] with x hfx hgx hx
      rw [Set.indicator_of_mem hx] at hfx hgx
      exact hfx.symm.trans ((congrArg (fun y : H => E y x) hEq).trans hgx)
    exact ae_of_ae_restrict_of_ae_restrict_compl s hOn (hf.trans hg.symm)
  · intro f g
    let ip := fun z : V => inner ℝ (f z) (g z)
    have hFM := hDensityMem f
    have hGM := hDensityMem g
    have hInt : Integrable ip w :=
      (L2.integrable_inner (𝕜 := ℝ) (hFM.toLp (fun z => f z)) (hGM.toLp (fun z => g z))).congr (by
        filter_upwards [hFM.coeFn_toLp, hGM.coeFn_toLp] with z hz hz'
        simp only [ip, hz, hz'])
    calc
      (∫ x : P, inner ℝ (E f x) (E g x) ∂μ) = ∫ x : P, s.indicator (ip ∘ c) x ∂μ := by
        apply integral_congr_ae
        filter_upwards [hE f, hE g] with x hf hg
        rw [hf, hg]
        by_cases hx : x ∈ s
        · simp only [extend, Set.indicator_of_mem hx, Function.comp_apply, ip]
        · simp [extend, hx]
      _ = ∫ x : P, ip (c x) ∂m := integral_indicator hs
      _ = ∫ z : V, ip z ∂w := by
        have hm : AEStronglyMeasurable ip (Measure.map c m) := hMapOn.symm ▸ hInt.aestronglyMeasurable
        calc
          _ = ∫ z : V, ip z ∂(Measure.map c m) := (integral_map hc hm).symm
          _ = _ := congrArg (fun m' : Measure V => ∫ z : V, ip z ∂m') hMapOn
      _ = ∫ z : V, ρ z * ip z ∂haar := by
        rw [integral_withDensity_eq_integral_toReal_smul₀ hρ.ennreal_ofReal
          (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) ip]
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hQ] with z hz
        rw [ENNReal.toReal_ofReal (hρpos z hz), smul_eq_mul]

run_cmd recordBoundary "GENERIC_RESTRICTED_CHART_INVERSES_AND_DENSITY_PAIRING_CHECKED"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option backward.isDefEq.respectTransparency false in
theorem the_actual_regular_chart_has_its_bounded_read_and_supported_zero_extension :
∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
  let G := S.completion;
  let P := ASDGeometry.Complement G;
  letI := G.ambientCharts;
  letI := G.ambientManifold;
  letI : MeasurableSpace P := borel P;
  let g := S.metricData.metric;
  let μ := S.measure;
  S.GeometryConditions →
  ∀ (a : P) (Q : Set (Model 4)),
    let c := extChartAt (𝓡 4) a;
    IsCompact Q → Q ⊆ c.target →
    let Pq := c.source ∩ c ⁻¹' Q;
    let muHaar := (volume : Measure (Model 4)).restrict Q;
    let ρ := AdjointCoordinateDensity.density G g a;
    let muDens := muHaar.withDensity (fun z => ENNReal.ofReal (ρ z));
    IsCompact Pq ∧ Measure.map c (μ.restrict Pq) = muDens ∧
    ∃ (lo hi : ℝ), 0 < lo ∧ 0 < hi ∧
      (∀ z ∈ Q, lo ≤ ρ z ∧ ρ z ≤ hi) ∧
      ENNReal.ofReal lo • muHaar ≤ muDens ∧ muDens ≤ ENNReal.ofReal hi • muHaar ∧
      ∀ (ι : Type) [Fintype ι],
        let A := EuclideanSpace ℝ ι;
        let Y := Lp A 2 μ;
        let H := Lp A 2 muHaar;
        ∃ Dr > (0 : ℝ), ∃ De > (0 : ℝ), ∃ (R : Y →L[ℝ] H) (E : H →L[ℝ] Y),
          (∀ f : Y, (fun z : Model 4 => R f z) =ᵐ[muHaar] fun z => f (c.symm z)) ∧
          (∀ h : H, (fun q : P => E h q) =ᵐ[μ] Pq.indicator (fun q => h (c q))) ∧
          (∀ f : Y, ‖R f‖ ≤ Dr * ‖f‖) ∧ (∀ h : H, ‖E h‖ ≤ De * ‖h‖) ∧
          R.comp E = ContinuousLinearMap.id ℝ H ∧
          (∀ f : Y, (fun q : P => E (R f) q) =ᵐ[μ] Pq.indicator (fun q => f q)) ∧
          (∀ f h : Y, (fun q : P => f q) =ᵐ[μ.restrict (Pqᶜ)] (fun _ => 0) →
            (fun q : P => h q) =ᵐ[μ.restrict (Pqᶜ)] (fun _ => 0) → R f = R h → f = h) ∧
          ∀ f h : H,
            (∫ q : P, inner ℝ (E f q) (E h q) ∂μ) =
              ∫ z : Model 4, ρ z * inner ℝ (f z) (h z) ∂muHaar
:= by
  classical
  intro K disk ν omega S G P
  letI := G.ambientT2
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace P := borel P
  letI : BorelSpace P := ⟨rfl⟩
  intro g μ hGeom a Q c hQ hQt Pq muHaar ρ muDens
  have hInverseOn : ContinuousOn c.symm Q :=
    (continuousOn_extChartAt_symm (I := 𝓡 4) a).mono hQt
  have hLeft (p : P) (hp : p ∈ Pq) : c.symm (c p) = p := c.left_inv hp.1
  have hRight (z : Model 4) (hz : z ∈ Q) : c (c.symm z) = z := c.right_inv (hQt hz)
  have hBack : MapsTo c.symm Q Pq := fun z hz =>
    ⟨c.map_target (hQt hz), show c (c.symm z) ∈ Q from (hRight z hz).symm ▸ hz⟩
  have hImage : Pq = c.symm '' Q := by
    apply Set.Subset.antisymm
    · intro p hp
      exact ⟨c p, hp.2, hLeft p hp⟩
    · rintro p ⟨z, hz, rfl⟩
      exact hBack hz
  have hPq : IsCompact Pq := hImage.symm ▸ hQ.image_of_continuousOn hInverseOn
  have hMap : Measure.map c (μ.restrict Pq) = muDens :=
    PhysicalChartL2Comparison.metricVolume_map_restrict_compact (G := G) g a μ hGeom.volume Q hQ hQt
  obtain ⟨lo, hi, hlo, hhi, hBounds, hLow, hHigh⟩ :=
    PhysicalChartL2Comparison.compact_measure_bounds (G := G) g a Q hQ hQt
  have hLo : ENNReal.ofReal lo • muHaar ≤ muDens := hLow
  have hHi : muDens ≤ ENNReal.ofReal hi • muHaar := hHigh
  refine ⟨hPq, hMap, lo, hi, hlo, hhi, hBounds, hLo, hHi, ?_⟩
  run_tac liftM (recordBoundary "ACTUAL_COMPACT_PHYSICAL_CHART_AND_FIXED_PUSH_DENSITY_ATTACHED")
  intro ι instι A Y H
  have hChart : AEMeasurable c (μ.restrict Pq) :=
    (MetricVolumeChartRestriction.chart_aemeasurable_restrict_source (G := G) a μ).mono_measure
      (Measure.restrict_mono_set μ Set.inter_subset_left)
  have hBackHaar : AEMeasurable c.symm muHaar :=
    aemeasurable_restrict_of_measurable_subtype hQ.measurableSet hInverseOn.domRestrict.measurable
  have hBackDens : AEMeasurable c.symm muDens :=
    hBackHaar.mono_ac (Measure.absolutelyContinuous_of_le_smul hHi)
  have hρContinuous : ContinuousOn ρ Q :=
    (AdjointCoordinateDensity.density_contDiffOn g a).continuousOn.mono hQt
  have hρMeas : AEMeasurable ρ muHaar :=
    aemeasurable_restrict_of_measurable_subtype hQ.measurableSet hρContinuous.domRestrict.measurable
  have hρPos (z : Model 4) (hz : z ∈ Q) : 0 ≤ ρ z :=
    hlo.le.trans (hBounds z hz).1
  have hl0 : ENNReal.ofReal lo ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hlo)
  have hReverse : muHaar ≤ (ENNReal.ofReal lo)⁻¹ • muDens := calc
    _ = (ENNReal.ofReal lo)⁻¹ • (ENNReal.ofReal lo • muHaar) := by
      rw [smul_smul, ENNReal.inv_mul_cancel hl0 ENNReal.ofReal_ne_top, one_smul]
    _ ≤ _ := smul_le_smul_left _ hLo
  exact measured_chart_l2 (A := A) μ volume Pq Q hPq.measurableSet hQ.measurableSet
    c c.symm ρ hChart hBackDens hLeft hRight hBack hMap hρMeas hρPos
    (ENNReal.ofReal lo)⁻¹ (ENNReal.ofReal hi) (ENNReal.inv_ne_top.mpr hl0)
    ENNReal.ofReal_ne_top hReverse hHi

run_cmd recordBoundary "SAME_PHYSICAL_READ_ZERO_RESTORE_AND_PAIRING_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDOrdinaryChartL2HasItsActualReadAndZeroExtension
