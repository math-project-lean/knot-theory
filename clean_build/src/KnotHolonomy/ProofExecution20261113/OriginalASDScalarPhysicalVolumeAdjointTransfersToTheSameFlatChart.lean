import KnotHolonomy.ProofExecution20261113.OriginalASDScalarPeriodicFormalAdjointHasItsActualPrincipalPart
import KnotHolonomy.ProofExecution20261113.OriginalASDSmoothPhysicalReadoutDeterminesAllItsActualJets
import KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix
import KnotHolonomy.ProofExecution20261113.FourTorusPhysicalChartScalingAndFourier

noncomputable section
open Set Filter MeasureTheory Function
open scoped ContDiff BigOperators ENNReal InnerProductSpace _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 25000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDScalarPhysicalVolumeAdjointTransfersToTheSameFlatChart

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1165:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_2f7d516d90fd_B1165_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

local instance fixedUnitCircleMeasure : MeasureSpace UnitAddCircle :=
  ⟨AddCircle.haarAddCircle⟩

private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev Color (r : ℕ) := EuclideanSpace ℝ (Fin r)
private abbrev EndColor (r : ℕ) := Color r →L[ℝ] Color r
private abbrev Torus := UnitAddTorus (Fin 4)
private abbrev period : ℝ := 2 * Real.pi
private abbrev lattice (k : Fin 4 → ℤ) : E4 :=
  WithLp.toLp 2 (fun i => period * (k i : ℝ))
private abbrev openBox : Set E4 := {x | ∀ i : Fin 4, x.ofLp i ∈ Ioo (-Real.pi) Real.pi}
private abbrev closedBox : Set E4 := {x | ∀ i : Fin 4, x.ofLp i ∈ Icc (-Real.pi) Real.pi}
private abbrev cell : Set E4 := {x | ∀ i : Fin 4, x.ofLp i ∈ Ioc (-Real.pi) Real.pi}
private abbrev readPhysical (z : Torus) : E4 :=
  WithLp.toLp 2 (period •
    (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 4 => -(1 / 2 : ℝ)) z).val)
private abbrev scale : ℝ := (period ^ 4)⁻¹

private abbrev axis (i : Fin 4) : E4 := EuclideanSpace.single i (1 : ℝ)

private abbrev partialD {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) (f : E4 → F) (x : E4) : F := fderiv ℝ f x (axis i)

private def body {r : ℕ} (a : Fin 4 → Fin 4 → E4 → ℝ)
    (B : Fin 4 → E4 → EndColor r) (Z : E4 → EndColor r) (u : E4 → Color r) (x : E4) : Color r :=
  -(∑ i : Fin 4, partialD i (partialD i u) x) +
    (∑ i : Fin 4, ∑ j : Fin 4, a i j x • partialD i (partialD j u) x) +
    (∑ i : Fin 4, B i x (partialD i u x)) + Z x (u x)

private def CompactTest {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Set E4) (v : E4 → F) : Prop :=
  ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ U

-- The proof reuses the actual AGY17 periodization from the pinned object.
elab "periodicAGY17% " key:str : term => do
  let mod := `KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix
  let name := Lean.mkPrivateNameCore mod (mod.str key.getString)
  Lean.Meta.mkConstWithFreshMVarLevels name

private abbrev periodized {F : Type} [NormedAddCommGroup F] (f : E4 → F) : E4 → F :=
  (periodicAGY17% "periodize") f

private theorem derivative_eqOn {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E4} (hU : IsOpen U) {f v : E4 → F} (h : EqOn f v U) (i : Fin 4) :
    EqOn (partialD i f) (partialD i v) U := by
  intro x hx
  have he : f =ᶠ[𝓝 x] v := Filter.Eventually.mono (hU.mem_nhds hx) (fun _ hy => h hy)
  exact congrArg (fun L : E4 →L[ℝ] F => L (axis i)) he.fderiv_eq

private theorem body_eqOn {r : ℕ} (a : Fin 4 → Fin 4 → E4 → ℝ)
    (B : Fin 4 → E4 → EndColor r) (Z : E4 → EndColor r)
    {U : Set E4} (hU : IsOpen U) {f v : E4 → Color r} (h : EqOn f v U) :
    EqOn (body a B Z f) (body a B Z v) U := by
  intro x hx
  simp only [body, h hx, derivative_eqOn hU h _ hx,
    derivative_eqOn hU (derivative_eqOn hU h _) _ hx]

private theorem partialD_smooth {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E4 → F} (hf : ContDiff ℝ ∞ f) (i : Fin 4) : ContDiff ℝ ∞ (partialD i f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem body_continuous {r : ℕ} {a : Fin 4 → Fin 4 → E4 → ℝ}
    {B : Fin 4 → E4 → EndColor r} {Z : E4 → EndColor r} {f : E4 → Color r}
    (ha : ∀ i j, Continuous (a i j)) (hB : ∀ i, Continuous (B i))
    (hZ : Continuous Z) (hf : ContDiff ℝ ∞ f) : Continuous (body a B Z f) := by
  have h₂ (i j : Fin 4) := (partialD_smooth (partialD_smooth hf j) i).continuous
  exact (((continuous_finsetSum _ (fun i _ => h₂ i i)).neg.add
    (continuous_finsetSum _ (fun i _ =>
      continuous_finsetSum _ (fun j _ => (ha i j).smul (h₂ i j))))).add
    (continuous_finsetSum _ (fun i _ => (hB i).clm_apply (partialD_smooth hf i).continuous))).add
      (hZ.clm_apply hf.continuous)

private theorem compact_test_smul {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E4} (hU : IsOpen U) {rho : E4 → ℝ} (hρ : ContDiffOn ℝ ∞ rho U)
    {v : E4 → F} (hv : CompactTest U v) :
    CompactTest U (fun x => rho x • v x) := by
  have hSupport : tsupport (fun x => rho x • v x) ⊆ tsupport v :=
    tsupport_smul_subset_right rho v
  refine ⟨?_, hv.2.1.of_isClosed_subset (isClosed_tsupport _) hSupport, hSupport.trans hv.2.2⟩
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x ∈ U
  · exact ((hρ.smul hv.1.contDiffOn) x hx).contDiffAt (hU.mem_nhds hx)
  · have he : (fun y => rho y • v y) =ᶠ[𝓝 x] (fun _ => (0 : F)) := by
      filter_upwards [(isClosed_tsupport v).isOpen_compl.mem_nhds (fun h => hx (hv.2.2 h))] with y hy
      simp only [image_eq_zero_of_notMem_tsupport hy, smul_zero]
    exact contDiffAt_const.congr_of_eventuallyEq he

run_cmd recordBoundary "EXACT_COMPACT_TEST_GERMS_AND_OPERATOR_LOCALITY_CHECKED"

private theorem physical_cell_integral (f : E4 → ℝ) :
    (∫ z : Torus, f (readPhysical z) ∂volume) =
      scale * ∫ x in cell, f x := by
  obtain ⟨hemb, hmp, _⟩ :=
    FourTorusPhysicalChartScalingAndFourier.original_four_torus_physical_box_scaled_fourier_measure
  have hEmbed : MeasurableEmbedding readPhysical := hemb
  have hMap : Measure.map readPhysical (volume : Measure Torus) =
      ENNReal.ofReal scale • (volume : Measure E4).restrict cell := hmp.map_eq
  have hScale : 0 < scale := inv_pos.mpr (pow_pos (mul_pos (by norm_num) Real.pi_pos) 4)
  rw [← hEmbed.integral_map f, hMap, integral_smul_measure, ENNReal.toReal_ofReal hScale.le, smul_eq_mul]

private theorem cell_measurable : MeasurableSet cell := by
  have he : cell = ⋂ i : Fin 4, (fun x : E4 => x.ofLp i) ⁻¹' Ioc (-Real.pi) Real.pi := by
    ext x
    simp only [cell, mem_ofPred_eq, mem_iInter, mem_preimage]
  rw [he]
  exact MeasurableSet.iInter (fun i => (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable measurableSet_Ioc)

private theorem integral_support_restriction {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set E4} (hU : MeasurableSet U) {μ : Measure E4} {f : E4 → G}
    (hf : ∀ x ∉ U, f x = 0) :
    (∫ x, f x ∂μ.restrict U) = ∫ x, f x ∂μ := by
  have hi : U.indicator f = f := by
    funext x
    by_cases hx : x ∈ U
    · exact indicator_of_mem hx f
    · rw [indicator_of_notMem hx, hf x hx]
  rw [← integral_indicator hU, hi]

private theorem compact_flat_green {r : ℕ} (a : Fin 4 → Fin 4 → E4 → ℝ)
    (B Bstar : Fin 4 → E4 → EndColor r) (Z Zstar : E4 → EndColor r)
    (hGreen : ∀ F V : E4 → Color r, ContDiff ℝ ∞ F → ContDiff ℝ ∞ V →
      (∀ k x, F (x + lattice k) = F x) → (∀ k x, V (x + lattice k) = V x) →
      (∫ z : Torus, inner ℝ (body a B Z F (readPhysical z)) (V (readPhysical z)) ∂volume) =
        ∫ z : Torus, inner ℝ (F (readPhysical z)) (body a Bstar Zstar V (readPhysical z)) ∂volume)
    {U : Set E4} (hU : IsOpen U) (hUBox : U ⊆ openBox)
    {f v : E4 → Color r} (hf : CompactTest U f) (hv : CompactTest U v) :
    (∫ x in U, inner ℝ (body a B Z f x) (v x)) =
      ∫ x in U, inner ℝ (f x) (body a Bstar Zstar v x) := by
  have hClo (x : E4) (hx : x ∈ cell) : x ∈ closedBox :=
    fun i => ⟨(hx i).1.le, (hx i).2⟩
  have hUC : U ⊆ cell := fun x hx i => ⟨(hUBox hx i).1, (hUBox hx i).2.le⟩
  have hCell {w : E4 → Color r} (hw : CompactTest U w) :
      EqOn (periodized w) w cell := by
    intro x hx
    exact (periodicAGY17% "periodize_closedBox")
      ((subset_tsupport w).trans (hw.2.2.trans hUBox)) (hClo x hx)
  have hF := hGreen (periodized f) (periodized v)
    ((periodicAGY17% "periodize_contDiff") hf.1 hf.2.1)
    ((periodicAGY17% "periodize_contDiff") hv.1 hv.2.1)
    ((periodicAGY17% "periodize_periodic") f)
    ((periodicAGY17% "periodize_periodic") v)
  let L : E4 → ℝ := fun x => inner ℝ (body a B Z (periodized f) x) (periodized v x)
  let R : E4 → ℝ := fun x => inner ℝ (periodized f x) (body a Bstar Zstar (periodized v) x)
  change (∫ z : Torus, L (readPhysical z) ∂volume) =
    ∫ z : Torus, R (readPhysical z) ∂volume at hF
  rw [physical_cell_integral L, physical_cell_integral R] at hF
  have hScale : scale ≠ 0 := (inv_pos.mpr (pow_pos (mul_pos (by norm_num) Real.pi_pos) 4)).ne'
  have hEq := mul_left_cancel₀ hScale hF
  have hLeft : (∫ x in cell, inner ℝ (body a B Z (periodized f) x) (periodized v x)) =
      ∫ x in cell, inner ℝ (body a B Z f x) (v x) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem cell_measurable] with x hx
    rw [hCell hv hx]
    by_cases h : x ∈ U
    · rw [body_eqOn a B Z hU ((hCell hf).mono hUC) h]
    · rw [image_eq_zero_of_notMem_tsupport (fun hx' => h (hv.2.2 hx')), inner_zero_right, inner_zero_right]
  have hRight : (∫ x in cell, inner ℝ (periodized f x) (body a Bstar Zstar (periodized v) x)) =
      ∫ x in cell, inner ℝ (f x) (body a Bstar Zstar v x) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem cell_measurable] with x hx
    rw [hCell hf hx]
    by_cases h : x ∈ U
    · rw [body_eqOn a Bstar Zstar hU ((hCell hv).mono hUC) h]
    · rw [image_eq_zero_of_notMem_tsupport (fun hx' => h (hf.2.2 hx')), inner_zero_left, inner_zero_left]
  rw [hLeft, hRight] at hEq
  have hOne : (∫ x in U, inner ℝ (body a B Z f x) (v x)) =
      ∫ x in cell, inner ℝ (body a B Z f x) (v x) := by
    rw [← Measure.restrict_restrict_of_subset hUC]
    apply integral_support_restriction hU.measurableSet
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun hx' => hx (hv.2.2 hx')), inner_zero_right]
  have hTwo : (∫ x in U, inner ℝ (f x) (body a Bstar Zstar v x)) =
      ∫ x in cell, inner ℝ (f x) (body a Bstar Zstar v x) := by
    rw [← Measure.restrict_restrict_of_subset hUC]
    apply integral_support_restriction hU.measurableSet
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun hx' => hx (hf.2.2 hx')), inner_zero_left]
  exact hOne.trans (hEq.trans hTwo.symm)

run_cmd recordBoundary "EXACT_PHYSICAL_HAAR_GREEN_ON_COMPACT_TESTS_CHECKED"

private theorem flat_compact_pairing_separates {r : ℕ} {U : Set E4} (hU : IsOpen U)
    {F G : E4 → Color r} (hF : ContinuousOn F U) (hG : ContinuousOn G U)
    (hTests : ∀ f : E4 → Color r, CompactTest U f →
      (∫ x in U, inner ℝ (f x) (F x)) = ∫ x in U, inner ℝ (f x) (G x)) :
    EqOn F G U := by
  let μ := (volume : Measure E4).restrict U
  let H := fun x => F x - G x
  have hH : ContinuousOn H U := hF.sub hG
  have hIntegral {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
      {K : Set E4} (hK : IsCompact K) {f : E4 → W} (hf : ContinuousOn f K)
      (hZero : ∀ x ∉ K, f x = 0) : Integrable f μ := by
    have hInd : K.indicator f = f := by
      funext x
      by_cases hx : x ∈ K
      · exact indicator_of_mem hx f
      · rw [indicator_of_notMem hx, hZero x hx]
    rw [← hInd, integrable_indicator_iff hK.measurableSet]
    exact ContinuousOn.integrableOn_compact hK hf
  have hLoc : LocallyIntegrableOn H U μ := hH.locallyIntegrableOn hU.measurableSet
  have hAE : ∀ᵐ x ∂μ, x ∈ U → H x = 0 := by
    apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hLoc
    intro φ hφ hComp hSupp
    have hV : Integrable (fun x => φ x • H x) μ :=
      hIntegral hComp (hφ.continuous.continuousOn.smul (hH.mono hSupp))
        (fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx, zero_smul])
    apply integral_eq_zero_of_forall_integral_inner_eq_zero ℝ _ hV
    intro c
    let f : E4 → Color r := fun x => φ x • c
    have hf : CompactTest U f :=
      ⟨hφ.smul_const c, hComp.smul_right, (tsupport_smul_subset_left φ (fun _ => c)).trans hSupp⟩
    have hPair := hTests f hf
    have hP {P : E4 → Color r} (hP : ContinuousOn P U) :
        Integrable (fun x => inner ℝ (f x) (P x)) μ :=
      hIntegral hComp ((hf.1.continuous.continuousOn).inner (hP.mono hSupp)) (fun x hx => by
        simp only [f, image_eq_zero_of_notMem_tsupport hx, zero_smul, inner_zero_left])
    calc
      _ = ∫ x, inner ℝ (f x) (F x) - inner ℝ (f x) (G x) ∂μ := by
        apply integral_congr_ae
        exact Eventually.of_forall fun x => by
          change inner ℝ c (φ x • (F x - G x)) =
            inner ℝ (φ x • c) (F x) - inner ℝ (φ x • c) (G x)
          rw [real_inner_smul_right, inner_sub_right, real_inner_smul_left, real_inner_smul_left, mul_sub]
      _ = 0 := by rw [integral_sub (hP hF) (hP hG), hPair, sub_self]
  have hEq : F =ᵐ[μ] G := by
    filter_upwards [ae_restrict_mem hU.measurableSet, hAE] with x hx h
    exact sub_eq_zero.mp (h hx)
  exact Measure.eqOn_open_of_ae_eq hEq hU hF hG

private theorem weighted_inner_integral {r : ℕ} {U : Set E4} (hU : IsOpen U)
    {rho : E4 → ℝ} (hρ : ContinuousOn rho U) (hPos : ∀ x ∈ U, 0 < rho x)
    (f v : E4 → Color r) :
    (∫ x, inner ℝ (f x) (v x) ∂((volume : Measure E4).restrict U).withDensity
      (fun x => ENNReal.ofReal (rho x))) =
      ∫ x in U, inner ℝ (f x) (rho x • v x) := by
  have hMeas : AEMeasurable (fun x => ENNReal.ofReal (rho x)) ((volume : Measure E4).restrict U) :=
    (hρ.aemeasurable hU.measurableSet).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul₀ hMeas
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
  rw [ENNReal.toReal_ofReal (hPos x hx).le, real_inner_smul_right, smul_eq_mul]

private theorem compact_measure_domination {U K : Set E4} {rho : E4 → ℝ}
    (hρ : ContinuousOn rho U) (hPos : ∀ x ∈ U, 0 < rho x)
    (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ c : ℝ≥0∞, c ≠ ⊤ ∧ (volume : Measure E4).restrict K ≤ c •
      ((volume : Measure E4).restrict U).withDensity (fun x => ENNReal.ofReal (rho x)) := by
  let phys := ((volume : Measure E4).restrict U).withDensity (fun x => ENNReal.ofReal (rho x))
  obtain ⟨m, hm, hLow⟩ : ∃ m > (0 : ℝ), ∀ x ∈ K, m ≤ rho x := by
    rcases eq_empty_or_nonempty K with h | h
    · exact ⟨1, zero_lt_one, fun x hx => by simp [h] at hx⟩
    · obtain ⟨a, ha, hMin⟩ := hK.exists_isMinOn h (hρ.mono hKU)
      exact ⟨rho a, hPos a (hKU ha), fun x hx => hMin hx⟩
  let d := ENNReal.ofReal m
  have hd : d ≠ 0 := (ENNReal.ofReal_pos.mpr hm).ne'
  have hdTop : d ≠ ⊤ := ENNReal.ofReal_ne_top
  have hBound : d • (volume : Measure E4).restrict K ≤ phys := by
    rw [← withDensity_const]
    calc
      _ ≤ ((volume : Measure E4).restrict K).withDensity (fun x => ENNReal.ofReal (rho x)) := by
        apply withDensity_mono
        filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
        exact ENNReal.ofReal_le_ofReal (hLow x hx)
      _ = phys.restrict K := by
        change _ = (((volume : Measure E4).restrict U).withDensity fun x => ENNReal.ofReal (rho x)).restrict K
        rw [restrict_withDensity hK.measurableSet, Measure.restrict_restrict_of_subset hKU]
      _ ≤ phys := Measure.restrict_le_self
  refine ⟨d⁻¹, ENNReal.inv_ne_top.mpr hd, ?_⟩
  calc
    (volume : Measure E4).restrict K = d⁻¹ • (d • (volume : Measure E4).restrict K) := by
      rw [smul_smul, ENNReal.inv_mul_cancel hd hdTop, one_smul]
    _ ≤ d⁻¹ • phys := by
      intro s
      simp only [Measure.smul_apply, smul_eq_mul]
      gcongr
      simpa only [Measure.smul_apply, smul_eq_mul] using hBound s

run_cmd recordBoundary "SAME_DENSITY_INTEGRAL_AND_COMPACT_COMPARISON_CHECKED"

/-- The genuine physical adjoint is conjugate to the same flat local adjoint
by the original positive density on its chart. -/
theorem the_same_positive_physical_volume_weak_test_is_the_actual_flat_adjoint_test :
∀ r : ℕ,
  let E := EuclideanSpace ℝ (Fin 4);
  let C := EuclideanSpace ℝ (Fin r);
  let EndC := C →L[ℝ] C;
  let d := fun i : Fin 4 => EuclideanSpace.single i (1 : ℝ);
  let period := 2 * Real.pi;
  let lattice := fun n : Fin 4 → ℤ => (WithLp.toLp 2 (fun i => period * (n i : ℝ)) : E);
  let openBox : Set E := {x | ∀ i : Fin 4, x.ofLp i ∈ Ioo (-Real.pi) Real.pi};
  let I := ContinuousLinearMap.id ℝ C;
  let delta := fun {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 4) (f : E → F) x => fderiv ℝ f x (d i);
  ∀ (a : Fin 4 → Fin 4 → E → ℝ) (b : Fin 4 → E → EndC) (c : E → EndC),
    (∀ i j, ContDiff ℝ ∞ (a i j)) → (∀ i, ContDiff ℝ ∞ (b i)) → ContDiff ℝ ∞ c →
    (∀ (n : Fin 4 → ℤ) x, (∀ i j, a i j (x+lattice n)=a i j x) ∧
      (∀ i, b i (x+lattice n)=b i x) ∧ c (x+lattice n)=c x) →
    let bstar := fun (j : Fin 4) (x : E) =>
      ((∑ i : Fin 4, (delta i (a i j) x + delta i (a j i) x)) • I) - (b j x).adjoint;
    let cstar := fun x : E =>
      ((∑ i : Fin 4, ∑ j : Fin 4, delta i (delta j (a i j)) x) • I) -
        (∑ i : Fin 4, (delta i (b i) x).adjoint) + (c x).adjoint;
    let op := fun (B : Fin 4 → E → EndC) (Z : E → EndC) (u : E → C) (x : E) =>
      -(∑ i : Fin 4, delta i (delta i u) x) +
      (∑ i : Fin 4, ∑ j : Fin 4, a i j x • delta i (delta j u) x) +
      (∑ i : Fin 4, B i x (delta i u x)) + Z x (u x);
    let P := op b c;
    let Ps := op bstar cstar;
    ∀ (U : Set E) (rho : E → ℝ), IsOpen U → U ⊆ openBox →
       ContDiffOn ℝ ∞ rho U → (∀ x ∈ U, 0 < rho x) →
      let flat := (volume : Measure E).restrict U;
      let phys := flat.withDensity (fun x => ENNReal.ofReal (rho x));
      let Test := fun (v : E → C) => ContDiff ℝ ∞ v ∧ HasCompactSupport v ∧ tsupport v ⊆ U;
      ∀ (Q : (E → C) → E → C),
        (∀ v, Test v → ContinuousOn (Q v) U) →
        (∀ f v, Test f → Test v →
          (∫ x : E, inner ℝ (P f x) (v x) ∂phys) = ∫ x : E, inner ℝ (f x) (Q v x) ∂phys) →
        let times := fun (v : E → C) x => rho x • v x;
        (∀ v, Test v → ∀ x ∈ U, (rho x) • Q v x = Ps (times v) x) ∧
        (∀ (u g : E → C), MemLp u 2 phys → MemLp g 2 phys →
          ((∀ v, Test v →
              (∫ x : E, inner ℝ (u x) (Q v x) ∂phys) = ∫ x : E, inner ℝ (g x) (v x) ∂phys) ↔
            ∀ v, Test v →
              (∫ x : E, inner ℝ (u x) (Ps v x) ∂flat) = ∫ x : E, inner ℝ (g x) (v x) ∂flat)) ∧
        ∀ K : Set E, IsCompact K → K ⊆ U →
          ∃ D : ℝ≥0∞, D ≠ ⊤ ∧ ∀ u : E → C, MemLp u 2 phys →
            MemLp u 2 ((volume : Measure E).restrict K) ∧
            eLpNorm u 2 ((volume : Measure E).restrict K) ≤ D * eLpNorm u 2 phys := by
  intro r E C EndC d w lat box I delta a b c ha hb hc hPer bstar cstar op P Ps U rho hU hBox hRho hPos
    flat phys Test Q hQ hGreen times
  obtain ⟨hStarB, hStarC, _, _, hPeriodicGreen⟩ :=
    OriginalASDScalarPeriodicFormalAdjointHasItsActualPrincipalPart.the_actual_periodic_scalar_operator_and_formal_adjoint_have_the_same_second_order_coefficients
      r a b c ha hb hc hPer
  have hPG (F V : E4 → Color r) (hF : ContDiff ℝ ∞ F) (hV : ContDiff ℝ ∞ V)
      (hFp : ∀ k x, F (x + lattice k) = F x) (hVp : ∀ k x, V (x + lattice k) = V x) :
      (∫ z : Torus, inner ℝ (body a b c F (readPhysical z)) (V (readPhysical z)) ∂volume) =
        ∫ z : Torus, inner ℝ (F (readPhysical z)) (body a bstar cstar V (readPhysical z)) ∂volume := by
    have h := (hPeriodicGreen 0 F V hF hV hFp hVp).2.2
    simpa only [body, partialD, zero_smul, add_zero] using h
  have hFlatGreen (f v : E → C) (hf : Test f) (hv : Test v) :
      (∫ x, inner ℝ (P f x) (v x) ∂flat) = ∫ x, inner ℝ (f x) (Ps v x) ∂flat :=
    compact_flat_green a b bstar c cstar hPG hU hBox hf hv
  have hWeight (f v : E → C) :
      (∫ x, inner ℝ (f x) (v x) ∂phys) =
        ∫ x, inner ℝ (f x) (times v x) ∂flat :=
    weighted_inner_integral hU hRho.continuousOn hPos f v
  have hTestTimes (v : E → C) (hv : Test v) : Test (times v) :=
    compact_test_smul hU hRho hv
  have hConjugate (v : E → C) (hv : Test v) : EqOn (times (Q v)) (Ps (times v)) U := by
    apply flat_compact_pairing_separates hU (hRho.continuousOn.smul (hQ v hv))
      (body_continuous (fun i j => (ha i j).continuous) (fun i => (hStarB i).continuous)
        hStarC.continuous (hTestTimes v hv).1).continuousOn
    intro f hf
    calc
      (∫ x, inner ℝ (f x) (times (Q v) x) ∂flat) =
          ∫ x, inner ℝ (f x) (Q v x) ∂phys := (hWeight f (Q v)).symm
      _ = ∫ x, inner ℝ (P f x) (v x) ∂phys := (hGreen f v hf hv).symm
      _ = ∫ x, inner ℝ (P f x) (times v x) ∂flat := hWeight (P f) v
      _ = _ := hFlatGreen f (times v) hf (hTestTimes v hv)
  refine ⟨hConjugate, ?_, ?_⟩
  · intro u g hu hg
    have hLeft (v : E → C) (hv : Test v) :
        (∫ x, inner ℝ (u x) (Q v x) ∂phys) =
          ∫ x, inner ℝ (u x) (Ps (times v) x) ∂flat := by
      rw [hWeight]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
      rw [hConjugate v hv hx]
    constructor
    · intro h v hv
      let vi : E → C := fun x => (rho x)⁻¹ • v x
      have hvi : Test vi :=
        compact_test_smul hU (hRho.inv (fun x hx => (hPos x hx).ne')) hv
      have hSame : EqOn (times vi) v U := by
        intro x hx
        change rho x • ((rho x)⁻¹ • v x) = v x
        rw [smul_smul, mul_inv_cancel₀ (hPos x hx).ne', one_smul]
      have hPs : EqOn (Ps (times vi)) (Ps v) U := body_eqOn a bstar cstar hU hSame
      have hPair := h vi hvi
      rw [hLeft vi hvi, hWeight g vi] at hPair
      calc
        _ = ∫ x, inner ℝ (u x) (Ps (times vi) x) ∂flat := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
          rw [hPs hx]
        _ = ∫ x, inner ℝ (g x) (times vi x) ∂flat := hPair
        _ = _ := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem hU.measurableSet] with x hx
          rw [hSame hx]
    · intro h v hv
      rw [hLeft v hv, hWeight g v]
      exact h (times v) (hTestTimes v hv)
  · intro K hK hKU
    obtain ⟨c, hc, hdom⟩ := compact_measure_domination hRho.continuousOn hPos hK hKU
    refine ⟨c ^ (1 / (2 : ℝ≥0∞)).toReal, ENNReal.rpow_ne_top_of_nonneg (by positivity) hc, ?_⟩
    intro u hu
    exact ⟨hu.of_measure_le_smul hc hdom, eLpNorm_le_of_measure_le_smul hdom⟩

run_cmd recordBoundary "ACTUAL_FLAT_WEAK_EQUIVALENCE_AND_NORM_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.OriginalASDScalarPhysicalVolumeAdjointTransfersToTheSameFlatChart
