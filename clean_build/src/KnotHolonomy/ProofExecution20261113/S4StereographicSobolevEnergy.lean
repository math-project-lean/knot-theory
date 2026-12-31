import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection
import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.S4RoundVolume
import KnotHolonomy.ProofExecution20261113.S4OutwardRoundVolumeMeasure
import KnotHolonomy.ProofExecution20261113.S4RoundJetEnergyTrace
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

namespace KnotHolonomy.ProofExecution20261113.S4StereographicSobolevEnergy

universe u

open Set Filter Bundle Manifold MeasureTheory
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped _root_.Topology Manifold MeasureTheory ENNReal BigOperators InnerProductSpace

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B272:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_6550f728c4ab_B272_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B272" then
    IO.FS.withFile "B272_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private theorem exists_native_frame_basis (c : Bool) (x : E4) :
    ∃ b : Module.Basis (Fin 4) ℝ (TangentSpace (𝓡 4) (sphereMap c x)),
      ⇑b = nativeFrame c x := by
  let a : TangentSpace (𝓡 4) (sphereMap c x) →ₗ[ℝ] E5 :=
    (mvfderiv (𝓡 4) ((↑) : S4 → E5) (sphereMap c x)).toLinearMap
  have hOrtho : Orthonormal ℝ (a ∘ nativeFrame c x) := by
    rw [orthonormal_iff_ite]
    intro i j
    change roundInner (sphereMap c x) (nativeFrame c x i) (nativeFrame c x j) =
      if i = j then 1 else 0
    exact (physical_frame_energy c x 0).1 i j
  have hIndep : LinearIndependent ℝ (nativeFrame c x) :=
    LinearIndependent.of_comp a hOrtho.linearIndependent
  have hCard : Fintype.card (Fin 4) =
      Module.finrank ℝ (TangentSpace (𝓡 4) (sphereMap c x)) := by
    change Fintype.card (Fin 4) = Module.finrank ℝ E4
    simpa only [Fintype.card_fin] using (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm
  exact ⟨basisOfLinearIndependentOfCardEqFinrank hIndep hCard,
    coe_basisOfLinearIndependentOfCardEqFinrank hIndep hCard⟩

run_cmd recordBoundary "ACTUAL_NORMALIZED_STEREOGRAPHIC_FRAME_END"

theorem stereographic_projected_jet_energy_scale :
    ∀ (F : Type u) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
      [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] (c : Bool) (x : E4)
      (L : TangentSpace (𝓡 4) (sphereMap c x) →L[ℝ] F),
      (∑ i : Fin 4, ‖L (nativeTangent c x (basis i))‖ ^ 2) =
        conformalFactor x ^ 2 * ∑ j : Fin 5,
          ‖L (S4NativeProjectedConnection.tangentProjection (sphereMap c x)
            (EuclideanSpace.single j (1 : ℝ)))‖ ^ 2 := by
  intro F _ _ _ _ c x L
  obtain ⟨b, hb⟩ := exists_native_frame_basis c x
  have hGram (i j : Fin 4) :
      roundInner (sphereMap c x) (b i) (b j) = if i = j then 1 else 0 := by
    rw [hb]
    exact (physical_frame_energy c x 0).1 i j
  have hTrace := S4RoundJetEnergyTrace.round_jet_energy_trace F (sphereMap c x) L b hGram
  have hPositive := conformalFactor_positive x
  rw [hTrace]
  calc
    _ = ∑ i : Fin 4, conformalFactor x ^ 2 * ‖L (b i)‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      have hv : nativeTangent c x (basis i) = conformalFactor x • b i := by
        rw [hb, nativeFrame, smul_smul, mul_inv_cancel₀ hPositive.ne', one_smul]
      rw [hv, L.map_smul, norm_smul, Real.norm_of_nonneg hPositive.le, mul_pow]
    _ = _ := (Finset.mul_sum ..).symm

run_cmd recordBoundary "EXACT_FIVE_TO_FOUR_JET_TRACE_END"

private abbrev μE := (volume : Measure E4)
private abbrev μRound := S4RoundVolume.roundVolume

private theorem conformalFactor_le_two (x : E4) : conformalFactor x ≤ 2 := by
  unfold conformalFactor
  rw [div_le_iff₀ (denominator_positive x)]
  unfold denominator
  nlinarith [sq_nonneg ‖x‖]

private theorem measurable_in_roundBorel (e : S4 → ℝ) (he : Measurable e) :
    @Measurable S4 ℝ S4RoundVolume.borelMeasurableSpace Real.measurableSpace e := by
  change @Measurable S4 ℝ (borel S4) Real.measurableSpace e
  have hBorel : (inferInstance : MeasurableSpace S4) = borel S4 :=
    BorelSpace.measurable_eq (α := S4)
  rw [← hBorel]
  exact he

private theorem round_integrable_iff_weighted (c : Bool) (e : S4 → ℝ) (he : Measurable e) :
    Integrable e μRound ↔
      Integrable (fun x : E4 => conformalFactor x ^ 4 * e (sphereMap c x)) μE := by
  have heBorel := measurable_in_roundBorel e he
  letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
  haveI : BorelSpace S4 := ⟨rfl⟩
  let ρ := fun x : E4 => ENNReal.ofReal (conformalFactor x ^ 4)
  have hρ : Measurable ρ := S4RoundVolume.density_measurable
  have hρFinite : ∀ᵐ x ∂μE, ρ x < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hMapMeas : Measurable (sphereMap c) := (sphereMap_smooth c 0).continuous.measurable
  have hVolume : μRound = Measure.map (sphereMap c) (μE.withDensity ρ) :=
    (S4OutwardRoundVolumeMeasure.roundVolume_stereographic_integral c).1
  have hValue (x : E4) : (ρ x).toReal = conformalFactor x ^ 4 :=
    ENNReal.toReal_ofReal (pow_nonneg (conformalFactor_positive x).le 4)
  rw [hVolume,
    integrable_map_measure heBorel.aestronglyMeasurable hMapMeas.aemeasurable,
    integrable_withDensity_iff_integrable_smul' hρ hρFinite]
  simp only [Function.comp_apply, hValue, smul_eq_mul]

private theorem weighted_energy_bound (p : ℕ) (M : ℝ) (hM : (2 : ℝ) ^ p = M)
    (e : E4 → ℝ) (he : Integrable e μE) (heNonneg : ∀ x, 0 ≤ e x) :
    Integrable (fun x : E4 => conformalFactor x ^ p * e x) μE ∧
    (∫ x : E4, conformalFactor x ^ p * e x ∂μE) ≤ M * ∫ x : E4, e x ∂μE := by
  have hWeight : Measurable (fun x : E4 => conformalFactor x ^ p) := by
    unfold conformalFactor denominator
    fun_prop
  have hBound (x : E4) : conformalFactor x ^ p * e x ≤ M * e x := by
    rw [← hM]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (conformalFactor_positive x).le (conformalFactor_le_two x) p) (heNonneg x)
  have hMajor : Integrable (fun x : E4 => M * e x) μE := he.const_mul M
  have hWeighted : Integrable (fun x : E4 => conformalFactor x ^ p * e x) μE :=
    hMajor.mono_nonneg (hWeight.aestronglyMeasurable.mul he.aestronglyMeasurable)
      (Eventually.of_forall fun x => mul_nonneg (pow_nonneg (conformalFactor_positive x).le p)
        (heNonneg x))
      (Eventually.of_forall hBound)
  refine ⟨hWeighted, ?_⟩
  rw [← integral_const_mul M e]
  exact integral_mono hWeighted hMajor hBound

run_cmd recordBoundary "ROUND_MEASURE_AND_WEIGHTED_COMPARISON_END"

theorem round_energy_of_stereographic_l2_readouts :
    let C := EuclideanSpace ℂ (Fin 2 × Fin 2);
    let μ : Measure E4 := volume;
    let μS := S4RoundVolume.roundVolume;
    ∀ (c : Bool) (f : E4 → C) (w : Fin 4 → E4 → C) (sEnergy jEnergy : S4 → ℝ),
      MemLp f 2 μ → (∀ i : Fin 4, MemLp (w i) 2 μ) →
      Measurable sEnergy → Measurable jEnergy →
      (∀ᵐ x : E4 ∂μ,
        sEnergy (sphereMap c x) = ‖f x‖ ^ 2 ∧
        conformalFactor x ^ 2 * jEnergy (sphereMap c x) = ∑ i : Fin 4, ‖w i x‖ ^ 2) →
      Integrable sEnergy μS ∧ Integrable jEnergy μS ∧
      (∫ q, sEnergy q ∂μS) = (∫ x, conformalFactor x ^ 4 * ‖f x‖ ^ 2 ∂μ) ∧
      (∫ q, jEnergy q ∂μS) = (∫ x, conformalFactor x ^ 2 * (∑ i : Fin 4, ‖w i x‖ ^ 2) ∂μ) ∧
      (∫ q, sEnergy q ∂μS) ≤ 16 * (∫ x, ‖f x‖ ^ 2 ∂μ) ∧
      (∫ q, jEnergy q ∂μS) ≤ 4 * (∑ i : Fin 4, ∫ x, ‖w i x‖ ^ 2 ∂μ) := by
  intro C μ μS c f w sEnergy jEnergy hf hw hs hj hReadouts
  let s (x : E4) : ℝ := ‖f x‖ ^ 2
  let j (x : E4) : ℝ := ∑ i : Fin 4, ‖w i x‖ ^ 2
  have hSection : Integrable s μ := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf
  have hDirections (i : Fin 4) : Integrable (fun x : E4 => ‖w i x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (hw i).aestronglyMeasurable).1 (hw i)
  have hJet : Integrable j μ := integrable_finsetSum Finset.univ (fun i _ => hDirections i)
  obtain ⟨hSectionWeighted, hSectionBound⟩ :=
    weighted_energy_bound 4 16 (by norm_num) s hSection (fun x => sq_nonneg ‖f x‖)
  obtain ⟨hJetWeighted, hJetBound⟩ :=
    weighted_energy_bound 2 4 (by norm_num) j hJet (fun x =>
      Finset.sum_nonneg fun i _ => sq_nonneg ‖w i x‖)
  have hSectionValue :
      (fun x : E4 => conformalFactor x ^ 4 * sEnergy (sphereMap c x)) =ᵐ[μ]
        fun x : E4 => conformalFactor x ^ 4 * s x := by
    refine hReadouts.mono fun x hx => ?_
    change conformalFactor x ^ 4 * sEnergy (sphereMap c x) = conformalFactor x ^ 4 * s x
    rw [hx.1]
  have hJetValue :
      (fun x : E4 => conformalFactor x ^ 4 * jEnergy (sphereMap c x)) =ᵐ[μ]
        fun x : E4 => conformalFactor x ^ 2 * j x := by
    refine hReadouts.mono fun x hx => ?_
    calc
      _ = conformalFactor x ^ 2 * (conformalFactor x ^ 2 * jEnergy (sphereMap c x)) := by ring
      _ = _ := congrArg (fun t : ℝ => conformalFactor x ^ 2 * t) hx.2
  have hIntS : Integrable sEnergy μS :=
    (round_integrable_iff_weighted c sEnergy hs).2 ((integrable_congr hSectionValue).2 hSectionWeighted)
  have hIntJ : Integrable jEnergy μS :=
    (round_integrable_iff_weighted c jEnergy hj).2 ((integrable_congr hJetValue).2 hJetWeighted)
  have hRound := (S4OutwardRoundVolumeMeasure.roundVolume_stereographic_integral c).2
  have hSectionFormula :
      (∫ q, sEnergy q ∂μS) = ∫ x, conformalFactor x ^ 4 * s x ∂μ :=
    (hRound sEnergy (measurable_in_roundBorel sEnergy hs)).trans (integral_congr_ae hSectionValue)
  have hJetFormula :
      (∫ q, jEnergy q ∂μS) = ∫ x, conformalFactor x ^ 2 * j x ∂μ :=
    (hRound jEnergy (measurable_in_roundBorel jEnergy hj)).trans (integral_congr_ae hJetValue)
  refine ⟨hIntS, hIntJ, hSectionFormula, hJetFormula, ?_, ?_⟩
  · rw [hSectionFormula]
    exact hSectionBound
  · rw [hJetFormula]
    have hSum : (∫ x, j x ∂μ) = ∑ i : Fin 4, ∫ x, ‖w i x‖ ^ 2 ∂μ :=
      integral_finsetSum Finset.univ (fun i _ => hDirections i)
    exact hJetBound.trans_eq (congrArg (fun t : ℝ => 4 * t) hSum)

run_cmd recordBoundary "EXACT_ROUND_INTEGRAL_AND_BOTH_CONSTANTS_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4StereographicSobolevEnergy

