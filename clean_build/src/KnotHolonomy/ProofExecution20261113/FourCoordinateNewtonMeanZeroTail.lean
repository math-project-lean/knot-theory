import KnotHolonomy.ProofExecution20261113.S4StereographicMetric
import KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonKernelDifferenceTail
import KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonCompactL2OffSupport
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

noncomputable section

namespace KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonMeanZeroTail

open KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open MeasureTheory
open Set
open scoped ContDiff
open scoped MeasureTheory
open scoped Topology
open Filter

set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false

private abbrev volume4 : Measure E4 := volume
local notation "L2Real" => Lp ℝ 2 volume4

private def recordBoundary (label : String) : Lean.Elab.Command.CommandElabM Unit := do
  Lean.logInfo m!"B326:{label}:NOT_PASS {← IO.monoMsNow}"

run_cmd recordBoundary "BEGIN"

private abbrev kernel (i j : Fin 4) (x : E4) : ℝ :=
  (if i = j then 1 else 0) / (2 * Real.pi ^ 2 * (‖x‖ ^ 2) ^ 2) -
    (4 * x i * x j) / (2 * Real.pi ^ 2 * (‖x‖ ^ 2) ^ 3)

private abbrev tailBound : ℝ :=
  ((36 / (2 * Real.pi ^ 2)) * (32 : ℝ)) * (2 * volume4.real (Metric.ball (0 : E4) 1))

private theorem kernel_measurable (i j : Fin 4) : Measurable (kernel i j) := by
  have hCoord (k : Fin 4) : Measurable (fun x : E4 => x k) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℝ) k).continuous.measurable
  have hNormSq : Measurable (fun x : E4 => ‖x‖ ^ 2) := measurable_norm.pow_const 2
  have hDen (p : ℕ) : Measurable (fun x : E4 => 2 * Real.pi ^ 2 * (‖x‖ ^ 2) ^ p) :=
    measurable_const.mul (hNormSq.pow_const p)
  have hNum : Measurable (fun x : E4 => (4 : ℝ) * x i * x j) :=
    (measurable_const.mul (hCoord i)).mul (hCoord j)
  exact (measurable_const.div (hDen 2)).sub (hNum.div (hDen 3))

private theorem translated_kernel_tail (i j : Fin 4) (c : E4) {r : ℝ} {z : E4}
    (hz : z ∈ Metric.closedBall c r) :
    let V := (Metric.closedBall c (2 * r))ᶜ
    IntegrableOn (fun x : E4 => |kernel i j (x - z) - kernel i j (x - c)|) V volume4 ∧
    (∫ x in V, |kernel i j (x - z) - kernel i j (x - c)| ∂volume4) ≤ tailBound := by
  dsimp only
  let W : Set E4 := {y | 2 * r < ‖y‖}
  let D : Set E4 := {y | 2 * ‖z - c‖ < ‖y‖}
  let G := fun y : E4 => |kernel i j (y - (z - c)) - kernel i j y|
  have hzNorm : ‖z - c‖ ≤ r := by
    simpa only [Metric.mem_closedBall, dist_eq_norm] using hz
  have hWD : W ⊆ D := by
    intro y hy
    change 2 * r < ‖y‖ at hy
    change 2 * ‖z - c‖ < ‖y‖
    linarith
  have hActual : IntegrableOn G D volume4 ∧ (∫ y in D, G y ∂volume4) ≤ tailBound :=
    (FourCoordinateNewtonKernelDifferenceTail.original_newton_hessian_kernel_uniform_difference_tail
      (z - c) i j).2
  have hGW : IntegrableOn G W volume4 := hActual.1.mono_set hWD
  have hGWBound : (∫ y in W, G y ∂volume4) ≤ tailBound := by
    refine (setIntegral_mono_set hActual.1 (ae_of_all _ fun y => abs_nonneg _) ?_).trans hActual.2
    exact ae_of_all volume4 fun y (hy : y ∈ W) => hWD hy
  have hTranslate : MeasurePreserving (fun x : E4 => x - c) volume4 volume4 :=
    measurePreserving_sub_right volume4 c
  have hEmbed : MeasurableEmbedding (fun x : E4 => x - c) := by
    have hAdd : MeasurableEmbedding (fun x : E4 => x + -c) :=
      (Homeomorph.addRight (-c)).toMeasurableEquiv.measurableEmbedding
    simpa only [sub_eq_add_neg] using hAdd
  have hPreimage : (fun x : E4 => x - c) ⁻¹' W = (Metric.closedBall c (2 * r))ᶜ := by
    ext x
    change (2 * r < ‖x - c‖) ↔ ¬ x ∈ Metric.closedBall c (2 * r)
    rw [Metric.mem_closedBall, dist_eq_norm, not_le]
  have hDiff (x : E4) : G (x - c) = |kernel i j (x - z) - kernel i j (x - c)| := by
    dsimp only [G]
    rw [show x - c - (z - c) = x - z by abel]
  have hInt :=
    (hTranslate.integrableOn_comp_preimage hEmbed (f := G) (s := W)).2 hGW
  have hEq := hTranslate.setIntegral_preimage_emb hEmbed G W
  rw [hPreimage] at hInt hEq
  refine ⟨?_, ?_⟩
  · change IntegrableOn (fun x => G (x - c)) (Metric.closedBall c (2 * r))ᶜ volume4 at hInt
    simp only [hDiff] at hInt
    exact hInt
  · calc
      _ = ∫ y in W, G y ∂volume4 := by simpa only [hDiff] using hEq
      _ ≤ tailBound := hGWBound

run_cmd recordBoundary "ACTUAL_B321_HAAR_TRANSLATED_TAIL_END"

private def absoluteDifference (i j : Fin 4) (c : E4) (f : E4 → ℝ)
    (p : E4 × E4) : ℝ :=
  |kernel i j (p.1 - p.2) - kernel i j (p.1 - c)| * |f p.2|

private theorem absolute_difference_product (i j : Fin 4) (c : E4) (r : ℝ)
    {f : E4 → ℝ} (hf : Integrable f volume4)
    (hSupport : f =ᵐ[volume4.restrict (Metric.closedBall c r)ᶜ] (0 : E4 → ℝ)) :
    let ν := volume4.restrict (Metric.closedBall c (2 * r))ᶜ
    Integrable (absoluteDifference i j c f) (ν.prod volume4) ∧
      (∫ z : E4, ∫ x : E4, absoluteDifference i j c f (x, z) ∂ν ∂volume4) ≤
        tailBound * ∫ z : E4, |f z| ∂volume4 := by
  intro ν
  let F := absoluteDifference i j c f
  have hN (p : E4 × E4) : 0 ≤ F p := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hAbs : Integrable (fun z : E4 => |f z|) volume4 := by
    simpa only [Real.norm_eq_abs] using hf.norm
  have hBound : Integrable (fun z : E4 => tailBound * |f z|) volume4 := hAbs.const_mul _
  have hFMeas : AEStronglyMeasurable F (ν.prod volume4) := by
    have hFirst : Measurable (fun p : E4 × E4 => kernel i j (p.1 - p.2)) :=
      (kernel_measurable i j).comp (measurable_fst.sub measurable_snd)
    have hSecond : Measurable (fun p : E4 × E4 => kernel i j (p.1 - c)) :=
      (kernel_measurable i j).comp (measurable_fst.sub measurable_const)
    have hDiff : Measurable (fun p : E4 × E4 =>
        |kernel i j (p.1 - p.2) - kernel i j (p.1 - c)|) :=
      continuous_abs.measurable.comp (hFirst.sub hSecond)
    exact hDiff.aestronglyMeasurable.mul hAbs.aestronglyMeasurable.comp_snd
  have hOutside : ∀ᵐ z ∂volume4, z ∉ Metric.closedBall c r → f z = 0 :=
    (ae_restrict_iff' Metric.isClosed_closedBall.measurableSet.compl).1 hSupport
  have hSlices : ∀ᵐ z ∂volume4, Integrable (fun x => F (x, z)) ν ∧
      (∫ x, F (x, z) ∂ν) ≤ tailBound * |f z| := by
    filter_upwards [hOutside] with z hOut
    by_cases hz : z ∈ Metric.closedBall c r
    · obtain ⟨hSlice, hEst⟩ := translated_kernel_tail i j c hz
      refine ⟨?_, ?_⟩
      · change Integrable (fun x => |kernel i j (x - z) - kernel i j (x - c)| * |f z|)
          (volume4.restrict (Metric.closedBall c (2 * r))ᶜ)
        exact hSlice.mul_const (|f z|)
      · change (∫ x : E4, |kernel i j (x - z) - kernel i j (x - c)| * |f z| ∂ν) ≤
          tailBound * |f z|
        rw [integral_mul_const]
        exact mul_le_mul_of_nonneg_right hEst (abs_nonneg _)
    · simp [F, absoluteDifference, hOut hz]
  have hInnerMeas : AEStronglyMeasurable (fun z => ∫ x, F (x, z) ∂ν) volume4 :=
    hFMeas.prod_swap.integral_prod_right'
  have hInner : Integrable (fun z => ∫ x, F (x, z) ∂ν) volume4 :=
    hBound.mono_nonneg hInnerMeas
      (ae_of_all _ fun z => integral_nonneg (fun x => hN (x, z))) (hSlices.mono fun _ hz => hz.2)
  have hF : Integrable F (ν.prod volume4) := by
    refine (integrable_prod_iff' hFMeas).2 ⟨hSlices.mono (fun _ hz => hz.1), ?_⟩
    simpa only [show ∀ p, ‖F p‖ = F p from fun p => Real.norm_of_nonneg (hN p)] using hInner
  refine ⟨hF, ?_⟩
  calc
    (∫ z : E4, ∫ x : E4, F (x, z) ∂ν ∂volume4) ≤
        ∫ z : E4, tailBound * |f z| ∂volume4 :=
      integral_mono_ae hInner hBound (hSlices.mono fun _ hz => hz.2)
    _ = tailBound * ∫ z : E4, |f z| ∂volume4 := integral_const_mul _ _

run_cmd recordBoundary "ACTUAL_PRODUCT_INTEGRABILITY_AND_ITERATED_TAIL_ESTIMATE_END"

theorem original_newton_hessian_mean_zero_input_tail :
    let μ : Measure E4 := volume;
      let H := Lp ℝ 2 μ;
      let A := (36 / (2 * Real.pi ^ 2)) * (32 : ℝ);
      let C := A * (2 * μ.real (Metric.ball (0 : E4) 1));
      ∀ i j : Fin 4, ∃ T : H →L[ℝ] H, ‖T‖ ≤ 1 ∧
        (∀ f : E4 → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f → ∀ hf : MemLp f 2 μ,
          let Φ := fun x : E4 => -(1 / (4 * Real.pi ^ 2)) * (‖x‖ ^ 2)⁻¹;
          let D := fun (w : E4 → ℝ) (l : Fin 4) (x : E4) => fderiv ℝ w x (basis l);
          let u := fun x : E4 => ∫ y : E4, Φ y * f (x - y) ∂μ;
          (fun x : E4 => (T (hf.toLp f)) x) =ᵐ[μ] D (D u i) j) ∧
        ∀ (c : E4) (r : ℝ), 0 < r → ∀ f : H,
          Integrable (fun z : E4 => f z) μ → (∫ z : E4, f z ∂μ) = 0 →
          ((fun z : E4 => f z) =ᵐ[μ.restrict (Metric.closedBall c r)ᶜ] (0 : E4 → ℝ)) →
          let V := (Metric.closedBall c (2 * r))ᶜ;
          IntegrableOn (fun x : E4 => |(T f) x|) V μ ∧
          (∫ x in V, |(T f) x| ∂μ) ≤ C * ∫ z : E4, |f z| ∂μ := by
  intro μ H A C i j
  obtain ⟨T, hTNorm, hCore, hCompact⟩ :=
    FourCoordinateNewtonCompactL2OffSupport.original_newton_l2_operator_compact_off_support_kernel i j
  refine ⟨T, hTNorm, hCore, ?_⟩
  intro c r hr f hf hMean hSupport V
  let ν := volume4.restrict V
  let F := absoluteDifference i j c (fun z => f z)
  have hSmallLarge : Metric.closedBall c r ⊆ Metric.closedBall c (2 * r) :=
    Metric.closedBall_subset_closedBall (by linarith)
  obtain ⟨hKInt, hKAE⟩ :=
    hCompact (Metric.closedBall c r) (isCompact_closedBall c r) f hSupport
  have hOff : (fun x : E4 => (T f) x) =ᵐ[ν]
      (fun x : E4 => ∫ z : E4, kernel i j (x - z) * f z ∂volume4) :=
    hKAE.filter_mono (ae_mono (Measure.restrict_mono
      (compl_subset_compl.mpr hSmallLarge) le_rfl))
  have hVolV : MeasurableSet V := Metric.isClosed_closedBall.measurableSet.compl
  have hPoint : ∀ᵐ x ∂ν, ‖(T f) x‖ ≤ ∫ z : E4, F (x, z) ∂volume4 := by
    filter_upwards [hOff, ae_restrict_mem (μ := volume4) hVolV] with x hx hxV
    have hxSmall : x ∉ Metric.closedBall c r := fun hz => hxV (hSmallLarge hz)
    have hCancel : (∫ z : E4, kernel i j (x - z) * f z ∂volume4) =
        ∫ z : E4, (kernel i j (x - z) - kernel i j (x - c)) * f z ∂volume4 := by
      let a := fun z : E4 => kernel i j (x - z) * f z
      let b := fun z : E4 => kernel i j (x - c) * f z
      have ha : Integrable a volume4 := hKInt x hxSmall
      have hb : Integrable b volume4 := hf.const_mul (kernel i j (x - c))
      have hMean4 : (∫ z : E4, f z ∂volume4) = 0 := hMean
      have hbZero : (∫ z : E4, b z ∂volume4) = 0 := by
        change (∫ z : E4, kernel i j (x - c) * f z ∂volume4) = 0
        rw [integral_const_mul, hMean4, mul_zero]
      symm
      calc
        _ = ∫ z : E4, (a z - b z) ∂volume4 :=
          integral_congr_ae (ae_of_all _ fun z => sub_mul _ _ _)
        _ = (∫ z : E4, a z ∂volume4) - ∫ z : E4, b z ∂volume4 := integral_sub ha hb
        _ = _ := by rw [hbZero, sub_zero]
    change (T f) x = ∫ z : E4, kernel i j (x - z) * f z ∂volume4 at hx
    calc
      ‖(T f) x‖ = ‖∫ z : E4, (kernel i j (x - z) - kernel i j (x - c)) * f z ∂volume4‖ := by
        rw [hx, hCancel]
      _ ≤ ∫ z : E4, ‖(kernel i j (x - z) - kernel i j (x - c)) * f z‖ ∂volume4 :=
        norm_integral_le_integral_norm _
      _ = ∫ z : E4, F (x, z) ∂volume4 := by
        simp only [F, absoluteDifference, Real.norm_eq_abs, abs_mul]
  obtain ⟨hProduct, hFBound⟩ := absolute_difference_product i j c r hf hSupport
  have hIntT : Integrable (fun x : E4 => (T f) x) ν :=
    hProduct.integral_prod_left.mono'
      ((Lp.aestronglyMeasurable (T f)).mono_measure Measure.restrict_le_self) hPoint
  have hIntAbs : Integrable (fun x : E4 => |(T f) x|) ν := by
    simpa only [Real.norm_eq_abs] using hIntT.norm
  have hCompare : (∫ x : E4, |(T f) x| ∂ν) ≤
      ∫ x : E4, ∫ z : E4, F (x, z) ∂volume4 ∂ν :=
    integral_mono_ae hIntAbs hProduct.integral_prod_left
      (by
        filter_upwards [hPoint] with x hx
        change |(T f) x| ≤ ∫ z : E4, F (x, z) ∂volume4
        simpa only [Real.norm_eq_abs] using hx)
  have hSwap : (∫ x : E4, ∫ z : E4, F (x, z) ∂volume4 ∂ν) =
      ∫ z : E4, ∫ x : E4, F (x, z) ∂ν ∂volume4 :=
    integral_integral_swap (f := fun x z => F (x, z)) hProduct
  exact ⟨hIntAbs, hCompare.trans (hSwap.le.trans hFBound)⟩

run_cmd recordBoundary "ACTUAL_B324_OPERATOR_AND_ZERO_MEAN_OFF_BALL_BOUND_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.FourCoordinateNewtonMeanZeroTail
