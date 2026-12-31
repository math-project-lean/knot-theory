import KnotHolonomy.ProofExecution20261113.OriginalASDOffAxisCoverReadsTheSameNativeVolumeAndAllCompactL2Values
import KnotHolonomy.ProofExecution20261113.OriginalASDMeasuredWeakFirstJetsExtendAcrossTheActualDeletedAxis

noncomputable section
open Set Filter Function MeasureTheory Manifold Bundle KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
open scoped _root_.Topology ContDiff Manifold BigOperators ENNReal Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 380000
set_option maxHeartbeats 26000000
namespace KnotHolonomy.ProofExecution20261113.OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure

open _root_.Topology
open KnotHolonomy.ProofExecution20261113.OriginalASDDataToCoulombQuotient
private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B1281:{stage}:TIMING_ONLY {← IO.monoMsNow}"
  let stderr ← IO.getStderr
  stderr.putStrLn message
  stderr.flush
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_1d44569ccb16_B1281_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush

run_cmd recordBoundary "IMPORTS_READY"

set_option linter.unusedVariables false in
private def literalOriginalJudgment : Prop :=
∀ (ν : ℕ), 0 < ν → ∀ (b : SmoothMetric (n := 2) (Model 2)),
  let E := Model 4;
  let ad := ASDAdjoint.AdjointModel;
  let AX : Set E := {x | ASDGeometry.normalProjection x = 0};
  let rho := originalConeVolumeDensity ν b;
  let r := fun x : E => ENNReal.ofReal (rho x);
  ContDiff ℝ ∞ rho ∧ (∀ x, 0 < rho x) ∧
  (∀ (k : ℤ) (x : E), rho (ASDAdjoint.deckCoordinates ν k x) = rho x) ∧
  ∀ (Gamma : Subgroup ((E ≃ₗᵢ[ℝ] E) × (ad ≃ₗᵢ[ℝ] ad))) [Fintype Gamma],
    (∀ h : Gamma, ∃ k : ℤ, ∀ x : E, h.val.1 x = ASDAdjoint.deckCoordinates ν k x) →
    ∀ W : Set E, IsOpen W → IsCompact (closure W) →
      (∀ h : Gamma, MapsTo (h.val.1 : E → E) W W) →
      let flat := (volume : Measure E).restrict W;
      let phys := flat.withDensity r;
      flat AX = 0 ∧ phys AX = 0 ∧
      (∀ h : Gamma,
        (∀ x : E, rho (h.val.1 x) = rho x) ∧
        MeasurePreserving (h.val.1 : E → E) flat flat ∧
        MeasurePreserving (h.val.1 : E → E) phys phys) ∧
      (∃ (lo hi : ℝ≥0∞), 0 < lo ∧ lo ≠ ⊤ ∧ hi ≠ ⊤ ∧
        lo • flat ≤ phys ∧ phys ≤ hi • flat) ∧
      ∀ (O : Set E), MeasurableSet O → W \ AX ⊆ O →
        let inc : O → E := Subtype.val;
        let pull := ((volume : Measure E).comap inc).withDensity (r ∘ inc);
        MeasurePreserving inc (pull.restrict (inc ⁻¹' W)) phys

run_cmd recordBoundary "LITERAL_PRODUCTION_TYPE_ELABORATED"


private abbrev E4 := Model 4

private theorem surface_density_smooth (ν : ℕ) (b : SmoothMetric (n := 2) (Model 2)) :
    ContDiff ℝ ∞ (originalConeVolumeDensity ν b) := by
  have hG : ContDiff ℝ ∞ (fun x : Model 2 => (originalSurfaceMetricGram b x).det) := by
    simp only [Matrix.det_apply']
    apply ContDiff.sum
    intro σ _
    exact contDiff_const.mul (contDiff_prod fun i _ => original_surface_metric_gram_entry_smooth b (σ i) i)
  have hD : ContDiff ℝ ∞
      (fun x : E4 => (originalSurfaceMetricGram b (ASDGeometry.baseCoordinates x)).det) :=
    hG.comp original_base_coordinates_contDiff
  have hP (x : E4) : (originalSurfaceMetricGram b (ASDGeometry.baseCoordinates x)).det ≠ 0 :=
    (original_surface_metric_gram_posDef b (ASDGeometry.baseCoordinates x)).det_pos.ne'
  exact contDiff_const.mul (hD.sqrt hP)

private theorem deck_base_unchanged (ν : ℕ) (k : ℤ) (x : E4) :
    ASDGeometry.baseCoordinates (ASDAdjoint.deckCoordinates ν k x) = ASDGeometry.baseCoordinates x := by
  ext i
  fin_cases i <;>
    simp [ASDAdjoint.deckCoordinates, ASDGeometry.baseCoordinates,
      ASDGeometry.tangentialProjection, ASDGeometry.normalInclusion,
      EuclideanSpace.inner_single_left]

private theorem deck_density_unchanged (ν : ℕ) (b : SmoothMetric (n := 2) (Model 2))
    (k : ℤ) (x : E4) :
    originalConeVolumeDensity ν b (ASDAdjoint.deckCoordinates ν k x) = originalConeVolumeDensity ν b x :=
  congrArg (fun z : Model 2 => (ν : ℝ)⁻¹ * Real.sqrt (originalSurfaceMetricGram b z).det)
    (deck_base_unchanged ν k x)

run_cmd recordBoundary "ACTUAL_CONE_DENSITY_SMOOTH_AND_DECK_BASE_FIXED"

private theorem map_pulled_density {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {η : Measure Y} {f : X → Y} (hf : MeasurePreserving f μ η)
    {r : Y → ℝ≥0∞} (hr : Measurable r) :
    MeasurePreserving f (μ.withDensity (r ∘ f)) (η.withDensity r) := by
  refine ⟨hf.measurable, ?_⟩
  apply Measure.ext
  intro s hs
  let v : Y → ℝ≥0∞ := s.indicator 1
  have hv : Measurable v := measurable_const.indicator hs
  calc
    _ = ∫⁻ y, v y ∂Measure.map f (μ.withDensity (r ∘ f)) := (lintegral_indicator_one hs).symm
    _ = ∫⁻ x, v (f x) ∂(μ.withDensity (r ∘ f)) := lintegral_map hv hf.measurable
    _ = ∫⁻ x, r (f x) * v (f x) ∂μ :=
      lintegral_withDensity_eq_lintegral_mul μ (hr.comp hf.measurable) (hv.comp hf.measurable)
    _ = ∫⁻ y, r y * v y ∂η := hf.lintegral_comp (hr.mul hv)
    _ = ∫⁻ y, v y ∂(η.withDensity r) := (lintegral_withDensity_eq_lintegral_mul η hr hv).symm
    _ = _ := lintegral_indicator_one hs

private theorem orthogonal_restrict {e : E4 ≃ₗᵢ[ℝ] E4} {W : Set E4}
    (hW : (e : E4 → E4) ⁻¹' W = W) :
    MeasurePreserving e ((volume : Measure E4).restrict W) ((volume : Measure E4).restrict W) := by
  have h := e.measurePreserving
  have he : MeasurableEmbedding e := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  refine ⟨h.measurable, ?_⟩
  calc
    _ = (Measure.map e volume).restrict W := by rw [he.restrict_map, hW]
    _ = _ := congrArg (fun μ : Measure E4 => μ.restrict W) h.map_eq

private theorem ambient_to_offAxis_and_back {W O AX : Set E4}
    (hW : MeasurableSet W) (hO : MeasurableSet O) (hSub : W \ AX ⊆ O)
    (hAX : (volume : Measure E4) AX = 0) {r : E4 → ℝ≥0∞} (hr : Measurable r) :
    let inc : O → E4 := Subtype.val
    let pull := ((volume : Measure E4).comap inc).withDensity (r ∘ inc)
    MeasurePreserving inc (pull.restrict (inc ⁻¹' W)) ((volume.restrict W).withDensity r) := by
  let inc : O → E4 := Subtype.val
  let μ : Measure E4 := volume.restrict W
  let pull : Measure O := (volume : Measure E4).comap inc
  have he : MeasurableEmbedding inc := MeasurableEmbedding.subtype_coe hO
  have hA : ∀ᵐ x ∂μ, x ∈ O := by
    rw [ae_iff]
    change (volume.restrict W) Oᶜ = 0
    rw [Measure.restrict_apply hO.compl]
    apply measure_mono_null _ hAX
    intro x hx
    by_contra h
    exact hx.1 (hSub ⟨hx.2,h⟩)
  have hμ : MeasurePreserving inc (pull.restrict (inc ⁻¹' W)) μ := by
    refine ⟨he.measurable, ?_⟩
    change (pull.restrict (inc ⁻¹' W)).map inc = μ
    have hR : pull.restrict (inc ⁻¹' W) = μ.comap inc :=
      (he.comap_restrict volume W).symm
    rw [hR, he.map_comap, show Set.range inc = O from Subtype.range_coe]
    exact Measure.restrict_eq_self_of_ae_mem hA
  change MeasurePreserving inc ((pull.withDensity (r ∘ inc)).restrict (inc ⁻¹' W)) (μ.withDensity r)
  rw [restrict_withDensity (he.measurable hW)]
  exact map_pulled_density hμ hr

run_cmd recordBoundary "SAME_WEIGHTED_MEASURE_MAP_AND_NULL_AXIS_INCLUSION"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
set_option linter.unusedVariables false in
theorem the_same_original_cone_density_controls_full_cover_and_punctured_tests : literalOriginalJudgment := by

  unfold literalOriginalJudgment
  intro ν hν b E ad AX rho r
  have hSmooth : ContDiff ℝ ∞ rho := surface_density_smooth ν b
  have hPos : ∀ x, 0 < rho x := original_cone_volume_density_pos hν b
  have hDeck : ∀ k x, rho (ASDAdjoint.deckCoordinates ν k x) = rho x := deck_density_unchanged ν b
  refine ⟨hSmooth,hPos,hDeck,?_⟩
  intro Gamma _ hActual W hW hCompact hMap flat phys
  have hr : Measurable r := hSmooth.continuous.measurable.ennreal_ofReal
  have hAxis : (volume : Measure E) AX = 0 :=
    (OriginalASDMeasuredWeakFirstJetsExtendAcrossTheActualDeletedAxis.the_actual_deleted_axis_does_not_change_the_measured_weak_first_chart_jets.{0}).1
  have hFlat : flat AX = 0 := by
    have h : flat AX ≤ (volume : Measure E) AX := Measure.restrict_le_self AX
    exact le_antisymm (h.trans_eq hAxis) zero_le
  have hPhys : phys AX = 0 := (withDensity_absolutelyContinuous flat r) hFlat
  refine ⟨hFlat,hPhys,?_,?_,?_⟩
  · intro h
    obtain ⟨k,hk⟩ := hActual h
    let e := h.val.1
    have hRho (x : E) : rho (e x) = rho x := (congrArg rho (hk x)).trans (hDeck k x)
    have hPre : (e : E → E) ⁻¹' W = W := by
      ext x
      change (e x ∈ W) ↔ x ∈ W
      constructor
      · intro hx
        have he := hMap h⁻¹ hx
        change e.symm (e x) ∈ W at he
        simpa only [LinearIsometryEquiv.symm_apply_apply] using he
      · exact fun hx => hMap h hx
    have hF : MeasurePreserving (e : E → E) flat flat := orthogonal_restrict hPre
    have hRE : r ∘ (e : E → E) = r := funext fun x => congrArg ENNReal.ofReal (hRho x)
    have hD : MeasurePreserving (e : E → E) phys phys := by
      simpa only [hRE] using map_pulled_density hF hr
    exact ⟨hRho,hF,hD⟩
  · obtain ⟨m,hm,hMin⟩ :=
      original_cone_volume_density_compact_lower_bound hν b (closure W) hCompact
    obtain ⟨M,hMax⟩ := hCompact.exists_bound_of_continuousOn hSmooth.continuous.continuousOn
    let lo := ENNReal.ofReal m
    let hi := ENNReal.ofReal M
    have hL : (fun _ : E => lo) ≤ᵐ[flat] r := by
      filter_upwards [ae_restrict_mem hW.measurableSet (μ := (volume : Measure E))] with x hx
      exact ENNReal.ofReal_le_ofReal (hMin x (subset_closure hx))
    have hH : r ≤ᵐ[flat] (fun _ : E => hi) := by
      filter_upwards [ae_restrict_mem hW.measurableSet (μ := (volume : Measure E))] with x hx
      have h : rho x ≤ ‖rho x‖ := by rw [Real.norm_eq_abs]; exact le_abs_self _
      exact ENNReal.ofReal_le_ofReal (h.trans (hMax x (subset_closure hx)))
    refine ⟨lo,hi,ENNReal.ofReal_pos.mpr hm,ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top,?_,?_⟩
    · exact (withDensity_const lo).ge.trans (withDensity_mono hL)
    · exact (withDensity_mono hH).trans (withDensity_const hi).le
  · intro O hO hSub
    exact ambient_to_offAxis_and_back hW.measurableSet hO hSub hAxis hr

run_cmd recordBoundary "SOURCE_EOF"
#print axioms the_same_original_cone_density_controls_full_cover_and_punctured_tests

end KnotHolonomy.ProofExecution20261113.OriginalASDConeDensityPreservesTheActualDeckTestsAndOffAxisMeasure
