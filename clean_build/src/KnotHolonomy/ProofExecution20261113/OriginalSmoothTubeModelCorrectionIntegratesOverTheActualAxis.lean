import KnotHolonomy.ProofExecution20261113.S4ActualFixedAxisTubeRoundMeasure
import KnotHolonomy.ProofExecution20261113.OriginalNormalAngularCutoffHasItsExactCurvatureIntegral
import KnotHolonomy.ProofExecution20261113.OriginalDiagNormalModelHasItsExactRelativeChernDensity

noncomputable section
open Set Function MeasureTheory KnotHolonomy.ProofExecution20261113
open scoped BigOperators Real InnerProductSpace _root_.Topology Matrix ENNReal ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 7500000

namespace KnotHolonomy.ProofExecution20261113.OriginalSmoothTubeModelCorrectionIntegratesOverTheActualAxis


private def recordBoundary (label : String) : IO Unit :=
  IO.eprintln ("B921:" ++ label ++ ":NOT_PASS")

private theorem normal_weight_nonnegative (r ε : ℝ)
    (hr : 0 ≤ r) (hrε : r < ε) (hε : ε < Real.pi / 2) :
    0 ≤ Real.cos r ^ 2 * Real.sinc r := by
  apply mul_nonneg (sq_nonneg _)
  by_cases h : r = 0
  · simp [h]
  rw [Real.sinc_of_ne_zero h]
  have hr' : 0 < r := lt_of_le_of_ne hr (Ne.symm h)
  have hπ : r < Real.pi := hrε.trans (hε.trans (by linarith [Real.pi_pos]))
  exact div_nonneg (Real.sin_pos_of_pos_of_lt_pi hr' hπ).le hr

#eval recordBoundary "ORIGINAL_TUBE_AND_NORMAL_MASS_BEGIN"

theorem the_original_smooth_tube_model_correction_integrates_over_the_actual_axis :
let E2 := EuclideanSpace ℝ (Fin 2);
let E4 := S4StereographicMetric.E4;
let E5 := S4StereographicMetric.E5;
let S4 := S4StereographicMetric.S4;
let Axis := ↥RoundS4CyclicGeometry.axis;
let W := ℝ × ℝ;
letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace;
letI : BorelSpace S4 := S4RoundVolume.borelSpace;
let μ := S4RoundVolume.roundVolume;
let radius := fun z : W => Real.sqrt (z.1^2 + z.2^2);
let normal := fun z : W =>
  z.1 • (EuclideanSpace.single 3 (1 : ℝ) : E5) +
    z.2 • (EuclideanSpace.single 4 (1 : ℝ) : E5);
let emb := fun u : E2 => (!₂[u 0,u 1,0,0] : E4);
let stereoFactor := S4StereographicMetric.conformalFactor;
let σ₀ := S4StereographicMetric.sphereMap false;
let R := fun p : S4 => radius ((p : E5) 3, (p : E5) 4);
let j := fun z : W => (Real.cos (radius z))^2 * Real.sinc (radius z);
∀ (F : Axis × W → S4) (axisChart : E2 → Axis),
  (∀ (y : Axis) (z : W), (F (y,z) : E5) =
    Real.cos (radius z) • ((y : S4) : E5) + Real.sinc (radius z) • normal z) →
  (∀ u : E2, (axisChart u : S4) = σ₀ (emb u)) →
  let area := Measure.map axisChart ((volume : Measure E2).withDensity
    (fun u : E2 => ENNReal.ofReal ((stereoFactor (emb u))^2)));
  ∀ (ε a c : ℝ) (cut : ℝ → ℝ) (angleWeight : ℝ),
    0 < ε → ε < Real.pi / 2 → 0 < a → a < c → c < ε →
    ContDiff ℝ ∞ cut → (∀ t, t ≤ a → cut t = 1) → (∀ t, c ≤ t → cut t = 0) →
    let tube := {p : S4 | R p < Real.sin ε};
    let Ω := fun z : W => deriv cut (radius z) / radius z;
    let normalize : ℂ := 1 / (8 * (Real.pi : ℂ)^2);
    ∀ (line : Axis → ℝ) (reference model : S4 → ℂ),
      Integrable line area → Integrable reference μ → Measurable model →
      (∀ p, p ∉ tube → model p = reference p) →
      (∀ (y : Axis) (z : W), (y : S4) ≠ S4RoundVolume.southPole → radius z < ε → z ≠ 0 →
        j z • (normalize * (model (F (y,z)) - reference (F (y,z)))) =
          (((angleWeight / (2 * Real.pi^2)) * line y * Ω z : ℝ) : ℂ)) →
      let m := -(∫ y, line y ∂area) / (2 * Real.pi);
      Integrable model μ ∧
      normalize * ((∫ p, model p ∂μ) - (∫ p, reference p ∂μ)) =
        ((2 * angleWeight * m : ℝ) : ℂ)
:= by
  intro E2 E4 E5 S4 Axis W
  let _ : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
  let _ : BorelSpace S4 := S4RoundVolume.borelSpace
  intro μ radius normal emb stereoFactor σ₀ R j F axisChart hGeom hChart
    area ε a c cut angleWeight hε hHalf ha hac hcε hCut hOne hZero
    tube Ω normalize line reference model hLine hReference hModel hOutside hLocal m
  obtain ⟨hFmeas, _, _, chart, hRead, _, hFinite, hPole, hTransport⟩ :=
    S4ActualFixedAxisTubeRoundMeasure.actual_fixed_tube_transports_round_volume_with_exact_normal_weight F hGeom
  have hChartEq : chart = axisChart := by
    funext u
    exact Subtype.ext ((hRead u).trans (hChart u).symm)
  subst chart
  let _ : IsFiniteMeasure area := hFinite
  obtain ⟨hMap, _⟩ := hTransport ε hε hHalf
  obtain ⟨_, _, _, _, _, hΩzero, hΩ, hMass⟩ :=
    OriginalNormalAngularCutoffHasItsExactCurvatureIntegral.the_original_normal_angular_cutoff_has_its_exact_curvature_integral
      a c cut ha hac hCut hOne hZero
  let product := area.prod (volume : Measure W)
  let disk : Set (Axis × W) := {q | radius q.2 < ε}
  let weight : Axis × W → ℝ≥0∞ := fun q => ENNReal.ofReal (j q.2)
  let D : S4 → ℂ := fun p => normalize * (model p - reference p)
  let k : ℝ := angleWeight / (2 * Real.pi^2)
  let v : Axis × W → ℝ := fun q => k * line q.1 * Ω q.2
  have hMap' : Measure.map F ((product.restrict disk).withDensity weight) = μ.restrict tube := hMap
  have hRadius : Continuous radius :=
    Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))
  have hDisk : MeasurableSet disk := (isOpen_lt (hRadius.comp continuous_snd) continuous_const).measurableSet
  have hCoord (i : Fin 5) : Continuous (fun p : S4 => ((p : E5) i)) :=
    (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
  have hTube : MeasurableSet tube :=
    (isOpen_lt (hRadius.comp ((hCoord 3).prodMk (hCoord 4))) continuous_const).measurableSet
  have hWeight : Measurable weight :=
    (((Real.continuous_cos.comp hRadius).pow 2).mul (Real.continuous_sinc.comp hRadius)).measurable.ennreal_ofReal.comp
      measurable_snd
  have hWFinite : ∀ᵐ q ∂product.restrict disk, weight q < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hAwayPole : ∀ᵐ q : Axis × W ∂product, (q.1 : S4) ≠ S4RoundVolume.southPole := by
    rw [ae_iff]
    have hSet : {q : Axis × W | ¬ (q.1 : S4) ≠ S4RoundVolume.southPole} =
        {y : Axis | (y : S4) = S4RoundVolume.southPole} ×ˢ (Set.univ : Set W) := by
      ext q
      simp
    rw [hSet]
    change area.prod (volume : Measure W) _ = 0
    rw [Measure.prod_prod, hPole, zero_mul]
  have hAwayZero : ∀ᵐ q : Axis × W ∂product, q.2 ≠ 0 := by
    rw [ae_iff]
    have hSet : {q : Axis × W | ¬ q.2 ≠ 0} =
        (Set.univ : Set Axis) ×ˢ ({(0 : W)} : Set W) := by
      ext q
      simp
    rw [hSet]
    change area.prod (volume : Measure W) _ = 0
    rw [Measure.prod_prod, measure_singleton, mul_zero]
  have hValue : (fun q => (weight q).toReal • D (F q)) =ᵐ[product.restrict disk]
      (fun q => (v q : ℂ)) := by
    filter_upwards [ae_restrict_mem hDisk, ae_restrict_of_ae hAwayPole,
      ae_restrict_of_ae hAwayZero] with q hq hnot hne
    have hr : radius q.2 < ε := hq
    have hj : 0 ≤ j q.2 := normal_weight_nonnegative _ _ (Real.sqrt_nonneg _) hr hHalf
    change (ENNReal.ofReal (j q.2)).toReal • D (F q) = _
    rw [ENNReal.toReal_ofReal hj]
    exact hLocal q.1 q.2 hnot hr hne
  have hvReal : Integrable v product := by
    simpa only [v, mul_assoc] using (hLine.mul_prod hΩ).const_mul k
  have hv : Integrable (fun q => (v q : ℂ)) product := hvReal.ofReal
  have hDmeas : AEStronglyMeasurable D μ :=
    (hModel.aestronglyMeasurable.sub hReference.aestronglyMeasurable).const_mul normalize
  have hSubMeas : AEStronglyMeasurable D (μ.restrict tube) :=
    hDmeas.mono_measure Measure.restrict_le_self
  have hSub : Integrable D (μ.restrict tube) := by
    rw [← hMap'] at hSubMeas ⊢
    apply (integrable_map_measure hSubMeas hFmeas.aemeasurable).mpr
    apply (integrable_withDensity_iff_integrable_smul' hWeight hWFinite).mpr
    exact (integrable_congr hValue).mpr (hv.mono_measure Measure.restrict_le_self)
  have hDzero (p : S4) (hp : p ∉ tube) : D p = 0 := by
    simp [D, hOutside p hp]
  have hComp : Integrable D (μ.restrict tubeᶜ) := by
    have hEq : D =ᵐ[μ.restrict tubeᶜ] (fun _ => 0) := by
      filter_upwards [ae_restrict_mem hTube.compl] with p hp
      exact hDzero p hp
    exact (integrable_congr hEq).mpr (integrable_zero S4 ℂ _)
  have hD : Integrable D μ := by
    rw [← Measure.restrict_add_restrict_compl (μ := μ) hTube]
    exact integrable_add_measure.mpr ⟨hSub, hComp⟩
  have hn : normalize ≠ 0 := by
    dsimp only [normalize]
    exact one_div_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ (by exact_mod_cast Real.pi_ne_zero)))
  have hDifference : Integrable (fun p => model p - reference p) μ :=
    (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hn) _).mp hD
  have hModelInt : Integrable model μ :=
    (hDifference.add hReference).congr (Filter.Eventually.of_forall fun p => sub_add_cancel _ _)
  have hTubeIntegral : (∫ p in tube, D p ∂μ) =
      ∫ q in disk, (v q : ℂ) ∂product := by
    rw [← hMap'] at hSubMeas ⊢
    rw [integral_map hFmeas.aemeasurable hSubMeas,
      integral_withDensity_eq_integral_toReal_smul hWeight hWFinite]
    exact integral_congr_ae hValue
  have hvZero (q : Axis × W) (hq : q ∉ disk) : (v q : ℂ) = 0 := by
    have hq' : ¬ radius q.2 < ε := hq
    have hz : Ω q.2 = 0 := hΩzero q.2 (Or.inr (hcε.trans_le (le_of_not_gt hq')))
    simp [v, hz]
  refine ⟨hModelInt, ?_⟩
  calc
    normalize * ((∫ p, model p ∂μ) - (∫ p, reference p ∂μ))
        = ∫ p, D p ∂μ := by
          dsimp only [D]
          rw [integral_const_mul, integral_sub hModelInt hReference]
    _ = ∫ p in tube, D p ∂μ := (setIntegral_eq_integral_of_forall_compl_eq_zero hDzero).symm
    _ = ∫ q in disk, (v q : ℂ) ∂product := hTubeIntegral
    _ = ∫ q, (v q : ℂ) ∂product := setIntegral_eq_integral_of_forall_compl_eq_zero hvZero
    _ = ((k * ((∫ y, line y ∂area) * (∫ z, Ω z ∂(volume : Measure W))) : ℝ) : ℂ) := by
      rw [integral_complex_ofReal]
      congr 1
      simp only [v, mul_assoc]
      rw [integral_const_mul]
      congr 1
      exact integral_prod_mul line Ω
    _ = ((2 * angleWeight * m : ℝ) : ℂ) := by
      rw [hMass]
      congr 1
      dsimp only [k, m]
      field_simp [Real.pi_ne_zero]

#eval recordBoundary "ORIGINAL_SIGNED_CORRECTION_END"

end KnotHolonomy.ProofExecution20261113.OriginalSmoothTubeModelCorrectionIntegratesOverTheActualAxis

#eval IO.eprintln "B921:SOURCE_EOF:NOT_PASS"

