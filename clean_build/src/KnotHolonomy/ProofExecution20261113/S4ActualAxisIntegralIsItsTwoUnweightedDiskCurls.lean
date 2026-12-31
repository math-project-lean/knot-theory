import KnotHolonomy.ProofExecution20261113.S4OriginalFixedAxisAreaInItsTwoOrientedDisks

noncomputable section
open Set Function MeasureTheory KnotHolonomy.ProofExecution20261113
open scoped BigOperators Real InnerProductSpace _root_.Topology Matrix ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4ActualAxisIntegralIsItsTwoUnweightedDiskCurls

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B785:{stage}:NOT_PASS {← IO.monoMsNow}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_6ac528b7b981_B785_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private abbrev XY := ℝ × ℝ

private theorem xy_preserves_disk_volume :
    MeasurePreserving (fun u : Plane => (u 0, u 1))
      ((volume : Measure Plane).restrict (Metric.closedBall 0 1))
      ((volume : Measure XY).restrict {x : XY | x.1^2 + x.2^2 ≤ 1}) := by
  let xy : Plane → XY := fun u => (u 0, u 1)
  have hxy : MeasurePreserving xy (volume : Measure Plane) (volume : Measure XY) :=
    (volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)).comp
      (PiLp.volume_preserving_ofLp (Fin 2))
  let disk : Set XY := {x : XY | x.1^2 + x.2^2 ≤ 1}
  have hdisk : MeasurableSet disk :=
    (isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2))
      continuous_const).measurableSet
  have hpreimage : Metric.closedBall (0 : Plane) 1 = xy ⁻¹' disk := by
    ext u
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖u‖ ≤ 1 ↔ (u 0)^2 + (u 1)^2 ≤ 1
    rw [← Fin.sum_univ_two (fun i : Fin 2 => (u i)^2), ← EuclideanSpace.real_norm_sq_eq]
    simpa only [one_pow] using (sq_le_sq₀ (norm_nonneg u) (show 0 ≤ (1 : ℝ) by norm_num)).symm
  refine ⟨hxy.measurable, ?_⟩
  change Measure.map xy ((volume : Measure Plane).restrict (Metric.closedBall 0 1)) =
    (volume : Measure XY).restrict disk
  rw [hpreimage, ← Measure.restrict_map hxy.measurable hdisk, hxy.map_eq]

private theorem actual_weight_measurable :
    Measurable (fun u : Plane =>
      (S4StereographicMetric.conformalFactor (!₂[u 0,u 1,0,0] : S4StereographicMetric.E4))^2) := by
  have hnorm (u : Plane) : ‖(!₂[u 0,u 1,0,0] : S4StereographicMetric.E4)‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_four, Fin.sum_univ_two]
    change (u 0)^2 + (u 1)^2 + (0 : ℝ)^2 + (0 : ℝ)^2 = (u 0)^2 + (u 1)^2
    ring
  change Measurable (fun u : Plane =>
    (2 / (1 + ‖(!₂[u 0,u 1,0,0] : S4StereographicMetric.E4)‖ ^ 2))^2)
  simp_rw [hnorm]
  have hDen (u : Plane) : (1 + ‖u‖ ^ 2 : ℝ) ≠ 0 := by positivity
  exact ((continuous_const.div (continuous_const.add (continuous_norm.pow 2)) hDen).pow 2).measurable

run_cmd recordBoundary "GEOMETRIC_XY_DISK_AND_MEASURE_CHECKED"

private theorem weighted_chart_integral {Axis : Type} [MeasurableSpace Axis]
    {m : Measure Plane} {n : Measure XY} {xy : Plane → XY}
    (hxy : MeasurePreserving xy m n)
    (chart : Plane → Axis) (hchart : Measurable chart)
    (f : Axis → ℂ) (hf : Measurable f)
    (weight : Plane → ℝ) (hw : Measurable weight) (hw0 : ∀ u, 0 ≤ weight u)
    (curl : XY → ℂ) (hc : Integrable curl n)
    (hcurl : ∀ᵐ u ∂m, curl (xy u) = weight u • f (chart u)) :
    Integrable f (Measure.map chart (m.withDensity (fun u => ENNReal.ofReal (weight u)))) ∧
      (∫ y, f y ∂Measure.map chart (m.withDensity (fun u => ENNReal.ofReal (weight u)))) =
        ∫ x, curl x ∂n := by
  let density : Plane → ℝ≥0∞ := fun u => ENNReal.ofReal (weight u)
  have hDensity : Measurable density := hw.ennreal_ofReal
  have hFinite : ∀ᵐ u ∂m, density u < ∞ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hReal (u : Plane) : (density u).toReal = weight u := ENNReal.toReal_ofReal (hw0 u)
  have hWeighted : Integrable (fun u => weight u • f (chart u)) m :=
    (hxy.integrable_comp_of_integrable hc).congr hcurl
  have hPullback : Integrable (f ∘ chart) (m.withDensity density) := by
    apply (integrable_withDensity_iff_integrable_smul' hDensity hFinite).2
    simpa only [hReal, Function.comp_apply] using hWeighted
  have hAxis : Integrable f (Measure.map chart (m.withDensity density)) :=
    (integrable_map_measure hf.stronglyMeasurable.aestronglyMeasurable
      hchart.aemeasurable).2 hPullback
  refine ⟨hAxis, ?_⟩
  change (∫ y, f y ∂Measure.map chart (m.withDensity density)) = ∫ x, curl x ∂n
  rw [integral_map hchart.aemeasurable hAxis.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hDensity hFinite]
  simp_rw [hReal]
  calc
    (∫ u, weight u • f (chart u) ∂m) = ∫ u, curl (xy u) ∂m :=
      integral_congr_ae (hcurl.mono fun _ hu => hu.symm)
    _ = ∫ x, curl x ∂n := by
      rw [← hxy.map_eq]
      exact (integral_map hxy.measurable.aemeasurable
        (hxy.map_eq.symm ▸ hc.aestronglyMeasurable)).symm

run_cmd recordBoundary "WEIGHTED_BOCHNER_TRANSFER_CHECKED"


run_cmd recordBoundary "EXACT_PUBLIC_TYPE_BEGIN"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem the_actual_axis_integral_is_its_two_unweighted_disk_curls :
let E2 := EuclideanSpace ℝ (Fin 2);
let E4 := S4StereographicMetric.E4;
let S4 := S4StereographicMetric.S4;
let Axis := ↥RoundS4CyclicGeometry.axis;
letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace;
letI : BorelSpace S4 := S4RoundVolume.borelSpace;
let X := ℝ × ℝ;
let emb := fun u : E2 => (!₂[u 0,u 1,0,0] : E4);
let xy := fun u : E2 => (u 0,u 1);
let adisk := Metric.closedBall (0 : E2) 1;
let disk := {x : X | x.1^2 + x.2^2 ≤ 1};
let weight := fun u : E2 => (S4StereographicMetric.conformalFactor (emb u))^2;
let full := (volume : Measure E2).withDensity (fun u => ENNReal.ofReal (weight u));
∀ (axZero axInfty : E2 → Axis),
  (∀ u : E2, (axZero u : S4) = S4StereographicMetric.sphereMap false (emb u)) →
  (∀ u : E2, (axInfty u : S4) = S4StereographicMetric.sphereMap true (emb u)) →
  Measurable axZero →
  let area := Measure.map axZero full;
  ∀ (f : Axis → ℂ) (curlZero curlInfty : X → ℂ),
    Measurable f →
    IntegrableOn curlZero disk (volume : Measure X) →
    IntegrableOn curlInfty disk (volume : Measure X) →
    (∀ u ∈ adisk, curlZero (xy u) = weight u • f (axZero u)) →
    (∀ u ∈ adisk, curlInfty (xy u) = weight u • f (axInfty u)) →
    Integrable f area ∧
    (∫ y : Axis, f y ∂area) =
      (∫ x in disk, curlZero x ∂(volume : Measure X)) +
      (∫ x in disk, curlInfty x ∂(volume : Measure X))
:= by
  run_tac do liftM (recordBoundary "EXACT_PUBLIC_PROOF_ENTER")
  intro E2 E4 S4 Axis
  letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
  letI : BorelSpace S4 := S4RoundVolume.borelSpace
  intro X emb xy adisk disk weight full axZero axInfty hZero hInfty hZeroMeas area
    f curlZero curlInfty hf hCurlZeroIntegrable hCurlInftyIntegrable hCurlZero hCurlInfty
  obtain ⟨actualInfty, hActualInfty, hActualInftyMeas, _, _, _, _, hSplit⟩ :=
    S4OriginalFixedAxisAreaInItsTwoOrientedDisks.the_original_fixed_axis_area_is_its_two_oriented_disk_measures
      axZero hZero hZeroMeas
  have hSameInfty : actualInfty = axInfty := by
    funext u
    exact Subtype.ext ((hActualInfty u).trans (hInfty u).symm)
  rw [hSameInfty] at hSplit hActualInftyMeas
  let m := (volume : Measure E2).restrict adisk
  let n := (volume : Measure X).restrict disk
  let diskMeasure := m.withDensity (fun u => ENNReal.ofReal (weight u))
  have hArea : area = Measure.map axZero diskMeasure + Measure.map axInfty diskMeasure := hSplit
  run_tac do liftM (recordBoundary "ACTUAL_B777_CHART_SPLIT_LINKED")
  have hXY : MeasurePreserving xy m n := xy_preserves_disk_volume
  have hw : Measurable weight := actual_weight_measurable
  have hw0 (u : E2) : 0 ≤ weight u := sq_nonneg _
  have hDiskMeas : MeasurableSet adisk := Metric.isClosed_closedBall.measurableSet
  have hMem : ∀ᵐ u ∂m, u ∈ adisk := ae_restrict_mem hDiskMeas
  have hZeroResult := weighted_chart_integral hXY axZero hZeroMeas f hf weight hw hw0
    curlZero hCurlZeroIntegrable (hMem.mono hCurlZero)
  have hInftyResult := weighted_chart_integral hXY axInfty hActualInftyMeas f hf weight hw hw0
    curlInfty hCurlInftyIntegrable (hMem.mono hCurlInfty)
  run_tac do liftM (recordBoundary "ACTUAL_TWO_WEIGHTED_CURLS_TRANSFERRED")
  rw [hArea]
  refine ⟨hZeroResult.1.add_measure hInftyResult.1, ?_⟩
  change (∫ y, f y ∂(Measure.map axZero diskMeasure + Measure.map axInfty diskMeasure)) =
    (∫ x, curlZero x ∂n) + ∫ x, curlInfty x ∂n
  rw [integral_add_measure hZeroResult.1 hInftyResult.1, hZeroResult.2, hInftyResult.2]


run_cmd recordBoundary "ORIGINAL_AXIS_INTEGRAL_THEOREM_KERNEL_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4ActualAxisIntegralIsItsTwoUnweightedDiskCurls
