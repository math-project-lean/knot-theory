import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourTorusPhysicalChartScalingAndFourier
import KnotHolonomy.ProofExecution20261113.S4ActualCenteredChartRoundVolumeTransport
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4ActualTorusScalarNativeChartTransfer

open MeasureTheory Set Complex Function UnitAddTorus Filter
open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped BigOperators ENNReal _root_.Topology InnerProductSpace

private def recordBoundary (stage : String) : Lean.Elab.Command.CommandElabM Unit := do
  Lean.logInfo m!"B507:{stage}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "ACTUAL_COMPLEX_L2_NORM_START"

private theorem complex_lp_norm_sq_integral {X : Type} [MeasurableSpace X]
    {ν : Measure X} (f : Lp ℂ 2 ν) :
    (∫ t : X, ‖f t‖ ^ 2 ∂ν) = ‖f‖ ^ 2 := by
  symm
  calc
    ‖f‖ ^ 2 = RCLike.re (inner ℂ f f) := norm_sq_eq_re_inner (𝕜 := ℂ) f
    _ = RCLike.re (∫ t : X, inner ℂ (f t) (f t) ∂ν) := by rw [L2.inner_def]
    _ = ∫ t : X, RCLike.re (inner ℂ (f t) (f t)) ∂ν :=
      (integral_re (L2.integrable_inner (𝕜 := ℂ) f f)).symm
    _ = ∫ t : X, ‖f t‖ ^ 2 ∂ν := by simp only [← norm_sq_eq_re_inner (𝕜 := ℂ)]

run_cmd recordBoundary "ACTUAL_COMPLEX_L2_NORM_END"
run_cmd recordBoundary "PUBLIC_NATIVE_SCALAR_TRANSFER_START"

theorem original_actual_torus_scalar_values_transfer_to_native_centered_chart :
  letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩;
    let X := UnitAddTorus (Fin 4);
    let V := Fin 4 → ℝ;
    let a := fun _ : Fin 4 => -(1 / 2 : ℝ);
    let w : ℝ := 2 * Real.pi;
    let c : ℝ := (w ^ 4)⁻¹;
    let C : Set E4 := {x | ∀ j, WithLp.ofLp x j ∈ Set.Ioc (-Real.pi) Real.pi};
    let ν : Measure X := volume;
    let μ : Measure E4 := volume;
    let q : X → V := fun z => (UnitAddTorus.measurableEquivPiIoc a z).1;
    let xMap : X → E4 := fun z => WithLp.toLp 2 (w • q z);
    let zMap : E4 → X := fun x j => ((WithLp.ofLp x j / w : ℝ) : UnitAddCircle);
    letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace;
    let μS := S4RoundVolume.roundVolume;
    let H := Lp ℂ 2 ν;
    ∀ (side : Bool) (x₀ : E4) (K : Set E4), IsCompact K → K ⊆ C →
      let chart := fun y : E4 => sphereMap side (y + x₀);
      let h := fun (f : H) =>
        Function.extend chart (K.indicator (fun y : E4 => f (zMap y))) (fun _ => (0 : ℂ));
      (∀ (f : H) (y : E4), h f (chart y) = K.indicator (fun z : E4 => f (zMap z)) y) ∧
      (∀ (f : H) (p : S4), p ∉ chart '' K → h f p = 0) ∧
      (∀ f : H, MemLp (h f) 2 μS ∧
        (∫ p : S4, ‖h f p‖ ^ 2 ∂μS) ≤ 16 * w ^ 4 * ‖f‖ ^ 2) ∧
      (∀ f g : H, h (f + g) =ᵐ[μS] (fun p : S4 => h f p + h g p)) ∧
      (∀ (a : ℂ) (f : H), h (a • f) =ᵐ[μS] (fun p : S4 => a • h f p)) := by
  classical
  intro X V a w c C ν μ q xMap zMap μS H side x₀ K hK hKC chart h
  let : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  let : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace
  let density : E4 → ℝ≥0∞ := fun y => ENNReal.ofReal (conformalFactor (y + x₀) ^ 4)
  let boxMeasure : Measure E4 := μ.restrict C
  have hw : 0 < w := mul_pos (by norm_num) Real.pi_pos
  have hc : 0 < c := inv_pos.mpr (pow_pos hw 4)
  have hKMeas : MeasurableSet K := hK.isClosed.measurableSet
  have hRestrict : μ.restrict K ≤ boxMeasure := Measure.restrict_mono_set μ hKC
  have hB := FourTorusPhysicalChartScalingAndFourier.original_four_torus_physical_box_scaled_fourier_measure
  have hXEmbed : MeasurableEmbedding xMap := hB.1
  have hXPreserve : MeasurePreserving xMap ν (ENNReal.ofReal c • boxMeasure) := hB.2.1
  have hInverse (t : X) : zMap (xMap t) = t := (hB.2.2.1 t).2
  have hBoxLp (f : H) : MemLp (fun y : E4 => f (zMap y)) 2 boxMeasure := by
    refine (hB.2.2.2.2.1 (fun y : E4 => f (zMap y))).1 ?_
    have hComp : (fun y : E4 => f (zMap y)) ∘ xMap = (f : X → ℂ) :=
      funext fun t => congrArg (f : X → ℂ) (hInverse t)
    rw [hComp]
    exact Lp.memLp (f : Lp ℂ 2 ν)
  have hS :=
    S4ActualCenteredChartRoundVolumeTransport.original_native_round_volume_transports_to_same_centered_stereographic_chart
      side x₀
  have hEmbedding : MeasurableEmbedding chart := hS.1
  have hPreserve : MeasurePreserving chart (μ.withDensity density) μS := hS.2.1
  have hSphereAe (P : S4 → Prop) :
      (∀ᵐ p ∂μS, P p) ↔ ∀ᵐ y ∂μ, P (chart y) := hS.2.2.2.1 P
  have hDensityDom : μ.withDensity density ≤ (16 : ℝ≥0∞) • μ := by
    rw [← withDensity_const]
    refine withDensity_mono (ae_of_all μ fun y => ?_)
    have hy : conformalFactor (y + x₀) ^ 4 ≤ 16 := (hS.2.2.1 y).2
    change ENNReal.ofReal (conformalFactor (y + x₀) ^ 4) ≤ 16
    simpa using ENNReal.ofReal_le_ofReal hy
  have hValue (f : H) (y : E4) :
      h f (chart y) = K.indicator (fun z : E4 => f (zMap z)) y :=
    hEmbedding.injective.extend_apply _ _ y
  have hOff (f : H) (p : S4) (hp : p ∉ chart '' K) : h f p = 0 := by
    by_cases hpRange : p ∈ Set.range chart
    · obtain ⟨y, rfl⟩ := hpRange
      have hy : y ∉ K := fun hy => hp ⟨y, hy, rfl⟩
      rw [hValue, Set.indicator_of_notMem hy]
    · exact Function.extend_apply' _ _ _ hpRange
  have hBoxAe (P : X → Prop) (hP : ∀ᵐ t ∂ν, P t) :
      ∀ᵐ y ∂μ, y ∈ K → P (zMap y) := by
    have hOnX : ∀ᵐ t ∂ν, P (zMap (xMap t)) :=
      hP.mono fun t ht => by simpa only [hInverse t] using ht
    have hWeighted : ∀ᵐ y ∂(ENNReal.ofReal c • boxMeasure), P (zMap y) := by
      rw [← hXPreserve.map_eq]
      exact hXEmbed.ae_map_iff.mpr hOnX
    have hOnBox : ∀ᵐ y ∂boxMeasure, P (zMap y) :=
      (Measure.ae_ennreal_smul_measure_iff (ENNReal.ofReal_pos.mpr hc).ne').mp hWeighted
    exact (ae_restrict_iff' hKMeas).mp (ae_mono hRestrict hOnBox)
  refine ⟨hValue, hOff, ?_, ?_, ?_⟩
  · intro f
    let v : E4 → ℂ := fun y => f (zMap y)
    let U : E4 → ℂ := K.indicator v
    have hComp : h f ∘ chart = U := funext (hValue f)
    have hVLp : MemLp v 2 boxMeasure := hBoxLp f
    have hULp : MemLp U 2 μ :=
      (memLp_indicator_iff_restrict hKMeas).mpr (hVLp.mono_measure hRestrict)
    have hUScaled : MemLp U 2 ((16 : ℝ≥0∞) • μ) := hULp.smul_measure (by norm_num)
    have hUWeighted : MemLp U 2 (μ.withDensity density) := hUScaled.mono_measure hDensityDom
    have hHLp : MemLp (h f) 2 μS := by
      rw [← hPreserve.map_eq, hEmbedding.memLp_map_measure_iff, hComp]
      exact hUWeighted
    refine ⟨hHLp, ?_⟩
    have hVIntegrable : Integrable (fun y => ‖v y‖ ^ 2) boxMeasure :=
      hVLp.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
    have hUScaledIntegrable : Integrable (fun y => ‖U y‖ ^ 2) ((16 : ℝ≥0∞) • μ) :=
      hUScaled.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
    have hUBoxBound :
        (∫ y : E4, ‖U y‖ ^ 2 ∂μ) ≤ ∫ y : E4, ‖v y‖ ^ 2 ∂boxMeasure := by
      have hNormIndicator :
          (fun y : E4 => ‖U y‖ ^ 2) = K.indicator (fun y : E4 => ‖v y‖ ^ 2) := by
        funext y
        by_cases hy : y ∈ K <;> simp [U, hy]
      rw [hNormIndicator, integral_indicator hKMeas]
      exact integral_mono_measure hRestrict (ae_of_all _ fun y => sq_nonneg ‖v y‖) hVIntegrable
    have hScaledBox :
        ‖f‖ ^ 2 = c * (∫ y : E4, ‖v y‖ ^ 2 ∂boxMeasure) := by
      calc
        ‖f‖ ^ 2 = ∫ t : X, ‖f t‖ ^ 2 ∂ν := (complex_lp_norm_sq_integral f).symm
        _ = ∫ t : X, ‖v (xMap t)‖ ^ 2 ∂ν := by simp only [v, hInverse]
        _ = ∫ y : E4, ‖v y‖ ^ 2 ∂(ENNReal.ofReal c • boxMeasure) :=
          hXPreserve.integral_comp hXEmbed (fun y => ‖v y‖ ^ 2)
        _ = _ := by rw [integral_smul_measure, ENNReal.toReal_ofReal hc.le, smul_eq_mul]
    have hBoxValue :
        (∫ y : E4, ‖v y‖ ^ 2 ∂boxMeasure) = w ^ 4 * ‖f‖ ^ 2 := by
      rw [hScaledBox]
      dsimp only [c]
      rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 4 hw.ne'), one_mul]
    calc
      (∫ p : S4, ‖h f p‖ ^ 2 ∂μS) = ∫ y : E4, ‖U y‖ ^ 2 ∂μ.withDensity density := by
        rw [← hComp]
        exact (hPreserve.integral_comp hEmbedding (fun p : S4 => ‖h f p‖ ^ 2)).symm
      _ ≤ ∫ y : E4, ‖U y‖ ^ 2 ∂((16 : ℝ≥0∞) • μ) :=
        integral_mono_measure hDensityDom (ae_of_all _ fun y => sq_nonneg ‖U y‖) hUScaledIntegrable
      _ = 16 * (∫ y : E4, ‖U y‖ ^ 2 ∂μ) := by simp [integral_smul_measure, smul_eq_mul]
      _ ≤ 16 * (∫ y : E4, ‖v y‖ ^ 2 ∂boxMeasure) := mul_le_mul_of_nonneg_left hUBoxBound (by norm_num)
      _ = 16 * w ^ 4 * ‖f‖ ^ 2 := by rw [hBoxValue, ← mul_assoc]
  · intro f g
    change ∀ᵐ p ∂μS, h (f + g) p = h f p + h g p
    apply (hSphereAe _).mpr
    have hAdd : ∀ᵐ y ∂μ, y ∈ K →
        (f + g) (zMap y) = f (zMap y) + g (zMap y) :=
      hBoxAe (fun t => (f + g) t = f t + g t) (Lp.coeFn_add f g)
    refine hAdd.mono fun y hy => ?_
    by_cases hyK : y ∈ K
    · simpa only [hValue, Set.indicator_of_mem hyK] using hy hyK
    · simp only [hValue, Set.indicator_of_notMem hyK, add_zero]
  · intro α f
    change ∀ᵐ p ∂μS, h (α • f) p = α • h f p
    apply (hSphereAe _).mpr
    have hSmul : ∀ᵐ y ∂μ, y ∈ K →
        (α • f) (zMap y) = α • f (zMap y) :=
      hBoxAe (fun t => (α • f) t = α • f t) (Lp.coeFn_smul α f)
    refine hSmul.mono fun y hy => ?_
    by_cases hyK : y ∈ K
    · simpa only [hValue, Set.indicator_of_mem hyK] using hy hyK
    · simp only [hValue, Set.indicator_of_notMem hyK, smul_zero]

run_cmd recordBoundary "PUBLIC_NATIVE_SCALAR_TRANSFER_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4ActualTorusScalarNativeChartTransfer
