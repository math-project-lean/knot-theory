import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.RoundS4CyclicGeometry
import KnotHolonomy.ProofExecution20261113.S4StereographicTransitionPositive
import KnotHolonomy.ProofExecution20261113.S4NativeProjectedConnection
import KnotHolonomy.ProofExecution20261113.S4RoundVolume
import KnotHolonomy.ProofExecution20261113.S4OutwardRoundVolumeMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4ActualCenteredChartRoundVolumeTransport

open MeasureTheory Set Filter
open KnotHolonomy.ProofExecution20261113 S4StereographicMetric
open scoped MeasureTheory _root_.Topology ENNReal ContDiff

private def recordBoundary (stage : String) : Lean.Elab.Command.CommandElabM Unit := do
  Lean.logInfo m!"B504:{stage}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "ACTUAL_CHART_EMBEDDING_START"

private def originalChart (c : Bool) : OpenPartialHomeomorph S4 E4 :=
  if c then RoundS4CyclicGeometry.chartInfinityOPH else RoundS4CyclicGeometry.chartZeroOPH

private theorem chart_target (c : Bool) : (originalChart c).target = Set.univ := by
  cases c
  · exact RoundS4CyclicGeometry.chartZero_target
  · exact RoundS4CyclicGeometry.chartInfinity_target

private theorem chart_inverse (c : Bool) (x : E4) : (originalChart c).symm x = sphereMap c x := by
  cases c
  · exact (RoundS4CyclicGeometry.chartZeroOPH_inverse_literal x).trans
      (congrFun S4StereographicTransitionPositive.actual_chart_transition.1 x)
  · exact (RoundS4CyclicGeometry.chartInfinityOPH_inverse_literal x).trans
      (congrFun S4StereographicTransitionPositive.actual_chart_transition.2.1 x)

private theorem sphereMap_open_embedding (c : Bool) : Topology.IsOpenEmbedding (sphereMap c) := by
  apply Topology.isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
  refine ⟨(sphereMap_smooth c 0).continuous, ?_, ?_⟩
  · intro x y h
    have hInverse (z : E4) : originalChart c (sphereMap c z) = z := by
      rw [← chart_inverse c z]
      exact (originalChart c).right_inv (by rw [chart_target]; exact Set.mem_univ _)
    rw [← hInverse x, ← hInverse y, h]
  · intro V hV
    have hSymm : (originalChart c).symm = sphereMap c := funext (chart_inverse c)
    rw [← hSymm]
    apply (originalChart c).isOpen_image_symm_of_subset_target hV
    rw [chart_target]
    exact Set.subset_univ _

run_cmd recordBoundary "ACTUAL_CHART_EMBEDDING_END"
run_cmd recordBoundary "HAAR_DENSITY_TRANSLATION_START"

private theorem centered_density_translation (d : E4 → ℝ≥0∞) (hd : Measurable d) (x₀ : E4) :
    MeasurePreserving (fun y : E4 => y + x₀)
      ((volume : Measure E4).withDensity (fun y : E4 => d (y + x₀)))
      ((volume : Measure E4).withDensity d) := by
  let μ : Measure E4 := volume
  have hAdd : MeasurePreserving (fun y : E4 => y + x₀) μ μ :=
    measurePreserving_add_right μ x₀
  refine ⟨hAdd.measurable, ?_⟩
  apply Measure.ext_of_lintegral
  intro q hq
  have hShiftedDensity : Measurable (fun y : E4 => d (y + x₀)) := hd.comp hAdd.measurable
  have hShiftedTest : Measurable (fun y : E4 => q (y + x₀)) := hq.comp hAdd.measurable
  calc
    (∫⁻ x, q x ∂Measure.map (fun y : E4 => y + x₀)
        (μ.withDensity (fun y : E4 => d (y + x₀)))) =
        ∫⁻ y, q (y + x₀) ∂μ.withDensity (fun y : E4 => d (y + x₀)) :=
      lintegral_map hq hAdd.measurable
    _ = ∫⁻ y, d (y + x₀) * q (y + x₀) ∂μ :=
      lintegral_withDensity_eq_lintegral_mul μ hShiftedDensity hShiftedTest
    _ = ∫⁻ x, d x * q x ∂μ := hAdd.lintegral_comp (hd.mul hq)
    _ = ∫⁻ x, q x ∂μ.withDensity d := (lintegral_withDensity_eq_lintegral_mul μ hd hq).symm

private theorem conformalFactor_le_two (x : E4) : conformalFactor x ≤ 2 := by
  unfold conformalFactor
  rw [div_le_iff₀ (denominator_positive x)]
  unfold denominator
  nlinarith [sq_nonneg ‖x‖]

run_cmd recordBoundary "HAAR_DENSITY_TRANSLATION_END"
run_cmd recordBoundary "PUBLIC_CENTERED_MEASURE_TRANSPORT_START"

theorem original_native_round_volume_transports_to_same_centered_stereographic_chart :
  letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace;
    let μ : Measure E4 := volume;
    let μS := S4RoundVolume.roundVolume;
    ∀ (c : Bool) (x₀ : E4),
      let chart := fun y : E4 => sphereMap c (y + x₀);
      let weight := fun y : E4 => conformalFactor (y + x₀) ^ 4;
      let density := fun y : E4 => ENNReal.ofReal (weight y);
      MeasurableEmbedding chart ∧
      MeasurePreserving chart (μ.withDensity density) μS ∧
      (∀ y : E4, 0 < weight y ∧ weight y ≤ 16) ∧
      (∀ P : S4 → Prop, (∀ᵐ p ∂μS, P p) ↔ ∀ᵐ y ∂μ, P (chart y)) ∧
      ∀ f : S4 → ℝ, Measurable f →
        (∫ p : S4, f p ∂μS) = ∫ y : E4, weight y * f (chart y) ∂μ := by
  intro μ μS c x₀ chart weight density
  let : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
  let : BorelSpace S4 := S4RoundVolume.borelSpace
  let d : E4 → ℝ≥0∞ := fun x => ENNReal.ofReal (conformalFactor x ^ 4)
  have hd : Measurable d := S4RoundVolume.density_measurable
  have hAdd : MeasurePreserving (fun y : E4 => y + x₀) μ μ :=
    measurePreserving_add_right μ x₀
  have hAddEmbedding : MeasurableEmbedding (fun y : E4 => y + x₀) :=
    (Homeomorph.addRight x₀).measurableEmbedding
  have hUnshiftedEmbedding : MeasurableEmbedding (sphereMap c) :=
    (sphereMap_open_embedding c).measurableEmbedding
  have hEmbedding : MeasurableEmbedding chart := hUnshiftedEmbedding.comp hAddEmbedding
  have hOriginal := S4OutwardRoundVolumeMeasure.roundVolume_stereographic_integral c
  have hUnshifted : MeasurePreserving (sphereMap c) (μ.withDensity d) μS :=
    ⟨hUnshiftedEmbedding.measurable, hOriginal.1.symm⟩
  have hCentered : MeasurePreserving chart (μ.withDensity density) μS :=
    hUnshifted.comp (centered_density_translation d hd x₀)
  have hWeight (y : E4) : 0 < weight y ∧ weight y ≤ 16 := by
    have hPositive := conformalFactor_positive (y + x₀)
    refine ⟨pow_pos hPositive 4, ?_⟩
    calc
      weight y ≤ (2 : ℝ) ^ 4 := pow_le_pow_left₀ hPositive.le
        (conformalFactor_le_two (y + x₀)) 4
      _ = 16 := by norm_num
  have hDensity : Measurable density := hd.comp hAdd.measurable
  have hDensity_ne_zero (y : E4) : density y ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (hWeight y).1).ne'
  refine ⟨hEmbedding, hCentered, hWeight, ?_, ?_⟩
  · intro P
    have hWeighted :
        (∀ᵐ p ∂μS, P p) ↔ ∀ᵐ y ∂μ.withDensity density, P (chart y) := by
      rw [← hCentered.map_eq]
      exact hEmbedding.ae_map_iff
    refine hWeighted.trans ?_
    rw [ae_withDensity_iff hDensity]
    exact ⟨fun h => h.mono fun y hy => hy (hDensity_ne_zero y),
      fun h => h.mono fun _ hy _ => hy⟩
  · intro f hf
    calc
      (∫ p : S4, f p ∂μS) =
          ∫ x : E4, conformalFactor x ^ 4 * f (sphereMap c x) ∂μ := hOriginal.2 f hf
      _ = ∫ y : E4, weight y * f (chart y) ∂μ :=
        (hAdd.integral_comp hAddEmbedding
          (fun x => conformalFactor x ^ 4 * f (sphereMap c x))).symm

run_cmd recordBoundary "PUBLIC_CENTERED_MEASURE_TRANSPORT_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4ActualCenteredChartRoundVolumeTransport
