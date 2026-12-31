import KnotHolonomy.ProofExecution20261113.S4OriginalFixedAxisAreaInItsTwoOrientedDisks
import KnotHolonomy.ProofExecution20261113.S4OriginalCurvatureHasItsIntrinsicOutwardHeatDensity

noncomputable section
open Set Function MeasureTheory KnotHolonomy.ProofExecution20261113
open scoped BigOperators Real InnerProductSpace _root_.Topology Matrix ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4OriginalRoundVolumeInItsTwoOrientedFourBalls

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B787:{stage}:NOT_PASS {← IO.monoMsNow}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_0f52a5643804_B787_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

private abbrev E4 := S4StereographicMetric.E4
private abbrev E5 := S4StereographicMetric.E5
private abbrev Sphere4 := S4StereographicMetric.S4

private theorem stereographic_zero_first (x : E4) :
    ((S4StereographicMetric.sphereMap false x : E5) 0) =
      (1 - ‖x‖ ^ 2) / (1 + ‖x‖ ^ 2) := rfl

private theorem stereographic_infinity_first (x : E4) :
    ((S4StereographicMetric.sphereMap true x : E5) 0) =
      (‖x‖ ^ 2 - 1) / (1 + ‖x‖ ^ 2) := rfl

private theorem reflection_norm_sq (x : E4) :
    ‖S4StereographicMetric.reflection x‖ ^ 2 = ‖x‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i = 0 <;> simp [S4StereographicMetric.reflection, PiLp.toLp_apply, hi]

private theorem reflection_twice (x : E4) :
    S4StereographicMetric.reflection (S4StereographicMetric.reflection x) = x := by
  apply WithLp.ofLp_injective 2
  funext i
  by_cases hi : i = 0 <;>
    simp [S4StereographicMetric.reflection, PiLp.toLp_apply, hi]

private theorem sphere_equator_coordinates (x : E4) (hx : ‖x‖ = 1) :
    S4StereographicMetric.sphereMap true (S4StereographicMetric.reflection x) =
      S4StereographicMetric.sphereMap false x := by
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change ((S4StereographicMetric.sphereMap true (S4StereographicMetric.reflection x) : E5) 0) =
      ((S4StereographicMetric.sphereMap false x : E5) 0)
    rw [stereographic_infinity_first, stereographic_zero_first, reflection_norm_sq, hx]
    norm_num
  · change 2 * S4StereographicMetric.reflection (S4StereographicMetric.reflection x) j /
      (1 + ‖S4StereographicMetric.reflection x‖ ^ 2) = 2 * x j / (1 + ‖x‖ ^ 2)
    rw [reflection_twice, reflection_norm_sq]

run_cmd recordBoundary "EXACT_STEREOGRAPHIC_HEAD_AND_EQUATOR_REFLECTION"
run_cmd recordBoundary "ORIGINAL_PUBLIC_TYPE_BEGIN"

set_option linter.style.haveILetI false in
set_option linter.unusedTactic false in
theorem the_original_round_volume_is_its_two_oriented_four_ball_measures :
let E4 := S4StereographicMetric.E4;
let E5 := S4StereographicMetric.E5;
let S4 := S4StereographicMetric.S4;
letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace;
letI : BorelSpace S4 := S4RoundVolume.borelSpace;
let μ := S4RoundVolume.roundVolume;
let disk := Metric.closedBall (0 : E4) 1;
let weight := fun x : E4 => (S4StereographicMetric.conformalFactor x)^4;
let diskMeasure := ((volume : Measure E4).restrict disk).withDensity (fun x => ENNReal.ofReal (weight x));
let σ₀ := S4StereographicMetric.sphereMap false;
let σ₁ := S4StereographicMetric.sphereMap true;
let north := {p : S4 | 0 ≤ (p : E5) 0};
let south := {p : S4 | (p : E5) 0 ≤ 0};
let equator := {p : S4 | (p : E5) 0 = 0};
(∀ x : E4, x ∈ disk ↔ σ₀ x ∈ north) ∧
(∀ x : E4, x ∈ disk ↔ σ₁ x ∈ south) ∧
(∀ x : E4, ‖x‖ = 1 → σ₁ (S4StereographicMetric.reflection x) = σ₀ x) ∧
μ equator = 0 ∧
μ.restrict north = Measure.map σ₀ diskMeasure ∧
μ.restrict south = Measure.map σ₁ diskMeasure ∧
μ = Measure.map σ₀ diskMeasure + Measure.map σ₁ diskMeasure ∧
∀ f : S4 → ℂ, Integrable f μ →
  IntegrableOn (fun x : E4 => weight x • f (σ₀ x)) disk (volume : Measure E4) ∧
  IntegrableOn (fun x : E4 => weight x • f (σ₁ x)) disk (volume : Measure E4) ∧
  (∫ p : S4, f p ∂μ) =
    (∫ x in disk, weight x • f (σ₀ x) ∂(volume : Measure E4)) +
    (∫ x in disk, weight x • f (σ₁ x) ∂(volume : Measure E4))
:= by
  intro E4 E5 S4
  letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
  letI : BorelSpace S4 := S4RoundVolume.borelSpace
  intro μ disk weight diskMeasure σ₀ σ₁ north south equator
  have hNorth (x : E4) : x ∈ disk ↔ σ₀ x ∈ north := by
    change x ∈ Metric.closedBall (0 : E4) 1 ↔
      0 ≤ ((S4StereographicMetric.sphereMap false x : E5) 0)
    rw [Metric.mem_closedBall, dist_zero_right, stereographic_zero_first,
      le_div_iff₀ (show 0 < (1 + ‖x‖ ^ 2 : ℝ) from S4StereographicMetric.denominator_positive x), zero_mul, sub_nonneg]
    simpa only [one_pow] using
      (sq_le_sq₀ (norm_nonneg x) (show (0 : ℝ) ≤ 1 by norm_num)).symm
  have hSouth (x : E4) : x ∈ disk ↔ σ₁ x ∈ south := by
    change x ∈ Metric.closedBall (0 : E4) 1 ↔
      ((S4StereographicMetric.sphereMap true x : E5) 0) ≤ 0
    rw [Metric.mem_closedBall, dist_zero_right, stereographic_infinity_first,
      div_le_iff₀ (show 0 < (1 + ‖x‖ ^ 2 : ℝ) from S4StereographicMetric.denominator_positive x), zero_mul, sub_nonpos]
    simpa only [one_pow] using
      (sq_le_sq₀ (norm_nonneg x) (show (0 : ℝ) ≤ 1 by norm_num)).symm
  have hPreNorth : σ₀ ⁻¹' north = disk := Set.ext fun x => (hNorth x).symm
  have hPreSouth : σ₁ ⁻¹' south = disk := Set.ext fun x => (hSouth x).symm
  have hPreEquator : σ₀ ⁻¹' equator = Metric.sphere (0 : E4) 1 := by
    ext x
    change ((S4StereographicMetric.sphereMap false x : E5) 0) = 0 ↔
      x ∈ Metric.sphere (0 : E4) 1
    rw [stereographic_zero_first, div_eq_zero_iff, Metric.mem_sphere, dist_zero_right]
    have hd : (1 + ‖x‖ ^ 2 : ℝ) ≠ 0 := ne_of_gt (S4StereographicMetric.denominator_positive x)
    simp only [hd, or_false, sub_eq_zero]
    rw [eq_comm (a := (1 : ℝ))]
    simpa only [one_pow] using
      sq_eq_sq₀ (norm_nonneg x) (show (0 : ℝ) ≤ 1 by norm_num)
  have hσ (c : Bool) : Measurable (S4StereographicMetric.sphereMap c) :=
    (S4StereographicMetric.sphereMap_smooth c 0).continuous.measurable
  have hCoord : Continuous (fun s : S4 => (s : E5) 0) :=
    (PiLp.proj 2 (fun _ : Fin 5 => ℝ) 0 : E5 →L[ℝ] ℝ).continuous.comp continuous_subtype_val
  have hMNorth : MeasurableSet north := (isClosed_le continuous_const hCoord).measurableSet
  have hMSouth : MeasurableSet south := (isClosed_le hCoord continuous_const).measurableSet
  have hMEquator : MeasurableSet equator := (isClosed_eq hCoord continuous_const).measurableSet
  have hDisk : MeasurableSet disk := Metric.isClosed_closedBall.measurableSet
  run_tac do liftM (recordBoundary "EXACT_DISK_AND_UNIT_SPHERE_PREIMAGES")

  let dens (x : E4) : ℝ≥0∞ := ENNReal.ofReal (weight x)
  let ν : Measure E4 := (volume : Measure E4).withDensity dens
  have hFull (c : Bool) : μ = Measure.map (S4StereographicMetric.sphereMap c) ν :=
    (S4OutwardRoundVolumeMeasure.roundVolume_stereographic_integral c).1
  have hFull₀ : μ = Measure.map σ₀ ν := hFull false
  have hFull₁ : μ = Measure.map σ₁ ν := hFull true
  have hνDisk : ν.restrict disk = diskMeasure := restrict_withDensity hDisk dens
  have hEquator : μ equator = 0 := by
    rw [hFull₀, Measure.map_apply (hσ false) hMEquator, hPreEquator]
    exact withDensity_absolutelyContinuous (volume : Measure E4) dens
      (Measure.addHaar_sphere (volume : Measure E4) 0 1)
  have hNorthMap : μ.restrict north = Measure.map σ₀ diskMeasure := by
    rw [hFull₀, Measure.restrict_map (hσ false) hMNorth, hPreNorth, hνDisk]
  have hSouthMap : μ.restrict south = Measure.map σ₁ diskMeasure := by
    rw [hFull₁, Measure.restrict_map (hσ true) hMSouth, hPreSouth, hνDisk]
  have hInt : north ∩ south = equator := by
    ext q
    change (0 ≤ (q : E5) 0 ∧ (q : E5) 0 ≤ 0) ↔ (q : E5) 0 = 0
    exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge,h.le⟩⟩
  have hUnion : north ∪ south = Set.univ := by
    ext q
    exact ⟨fun _ => Set.mem_univ q, fun _ => le_total 0 ((q : E5) 0)⟩
  have hAEDisjoint : AEDisjoint μ north south := by
    change μ (north ∩ south) = 0
    rw [hInt, hEquator]
  have hSplit : μ = μ.restrict north + μ.restrict south := by
    simpa only [hUnion, Measure.restrict_univ] using
      Measure.restrict_union₀ hAEDisjoint hMSouth.nullMeasurableSet
  have hMaps : μ = Measure.map σ₀ diskMeasure + Measure.map σ₁ diskMeasure :=
    hSplit.trans (congrArg₂ (· + ·) hNorthMap hSouthMap)
  run_tac do liftM (recordBoundary "ORIGINAL_ROUND_VOLUME_TWO_RESTRICTED_PUSHFORWARDS")

  refine ⟨hNorth,hSouth,sphere_equator_coordinates,hEquator,hNorthMap,hSouthMap,hMaps,?_⟩
  intro f hf
  have hMeasDens : Measurable dens := S4RoundVolume.density_measurable
  have hFinDens : ∀ᵐ x ∂(volume : Measure E4).restrict disk, dens x < ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hRealDens (x : E4) : (dens x).toReal = weight x :=
    ENNReal.toReal_ofReal (pow_nonneg (S4StereographicMetric.conformalFactor_positive x).le 4)
  have hPull (σ : E4 → S4) (hσm : Measurable σ) (hfm : Integrable f (Measure.map σ diskMeasure)) :
      IntegrableOn (fun x : E4 => weight x • f (σ x)) disk (volume : Measure E4) ∧
        (∫ q : S4, f q ∂Measure.map σ diskMeasure) =
          ∫ x in disk, weight x • f (σ x) ∂(volume : Measure E4) := by
    have hfSrc : Integrable (f ∘ σ) diskMeasure := hfm.comp_measurable hσm
    refine ⟨?_,?_⟩
    · have hw := (integrable_withDensity_iff_integrable_smul' hMeasDens hFinDens).mp hfSrc
      simpa only [IntegrableOn, Function.comp_apply, hRealDens] using hw
    · calc
        _ = (∫ x : E4, f (σ x) ∂diskMeasure) :=
          integral_map hσm.aemeasurable hfm.aestronglyMeasurable
        _ = _ := by
          simpa only [hRealDens] using
            integral_withDensity_eq_integral_toReal_smul hMeasDens hFinDens (fun x => f (σ x))
  have hfNorth : Integrable f (Measure.map σ₀ diskMeasure) := hNorthMap ▸ hf.restrict
  have hfSouth : Integrable f (Measure.map σ₁ diskMeasure) := hSouthMap ▸ hf.restrict
  obtain ⟨hf₀,hIntegral₀⟩ := hPull σ₀ (hσ false) hfNorth
  obtain ⟨hf₁,hIntegral₁⟩ := hPull σ₁ (hσ true) hfSouth
  refine ⟨hf₀,hf₁,?_⟩
  rw [hMaps, integral_add_measure hfNorth hfSouth, hIntegral₀, hIntegral₁]

run_cmd recordBoundary "ORIGINAL_COMPLEX_BOCHNER_TWO_FOUR_BALLS_KERNEL_CHECKED"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4OriginalRoundVolumeInItsTwoOrientedFourBalls
