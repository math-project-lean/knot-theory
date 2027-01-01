import PacketInitial
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

noncomputable section

open Set Filter MeasureTheory
open scoped BigOperators Topology ContDiff

namespace Knot036.Gaussian

set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1200000

variable {α : Type*} [MeasurableSpace α]

def normalRemainder (f : ℝ → α → ℝ) (A B C : α → ℝ) (h : ℝ) (p : α) : ℝ :=
  (f h p - A p - h * B p - h ^ 2 * C p) / h ^ 2

theorem normal_remainder_integrable (μ : Measure α) (f : ℝ → α → ℝ)
    (A B C : α → ℝ) (h : ℝ) (hf : Integrable (f h) μ) (hA : Integrable A μ)
    (hB : Integrable B μ) (hC : Integrable C μ) :
    Integrable (normalRemainder f A B C h) μ :=
  (((hf.sub hA).sub (hB.const_mul h)).sub (hC.const_mul (h ^ 2))).div_const (h ^ 2)

theorem integral_normal_remainder (μ : Measure α) (f : ℝ → α → ℝ)
    (A B C : α → ℝ) (h : ℝ) (hh : h ≠ 0) (hf : Integrable (f h) μ)
    (hA : Integrable A μ) (hB : Integrable B μ) (hC : Integrable C μ) :
    (∫ p, normalRemainder f A B C h p ∂μ) =
      (∫ p, f h p ∂μ) / h ^ 2 -
        ((∫ p, A p ∂μ) / h ^ 2 + (∫ p, B p ∂μ) / h + (∫ p, C p ∂μ)) := by
  simp only [normalRemainder]
  have hf₁ : Integrable (fun p => f h p - A p) μ := hf.sub hA
  have hf₂ : Integrable (fun p => f h p - A p - h * B p) μ := hf₁.sub (hB.const_mul h)
  rw [integral_div, integral_sub hf₂ (hC.const_mul (h ^ 2)),
    integral_sub hf₁ (hB.const_mul h), integral_sub hf hA]
  simp only [integral_const_mul]
  field_simp [hh] <;> ring

private theorem eventually_small_positive {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h ∧ h < δ :=
  (show ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h from self_mem_nhdsWithin).and
    (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ))

theorem tendsto_normal_integral (μ : Measure α) (f : ℝ → α → ℝ) (A B C G : α → ℝ)
    (δ : ℝ) (hδ : 0 < δ) (hf : ∀ h, 0 < h → h < δ → Integrable (f h) μ)
    (hA : Integrable A μ) (hB : Integrable B μ) (hC : Integrable C μ) (hG : Integrable G μ)
    (hPoint : ∀ᵐ p ∂μ, Tendsto (fun h => normalRemainder f A B C h p)
      (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hBound : ∀ h, 0 < h → h < δ → ∀ᵐ p ∂μ, |normalRemainder f A B C h p| ≤ G p) :
    Tendsto (fun h => (∫ p, f h p ∂μ) / h ^ 2 -
      ((∫ p, A p ∂μ) / h ^ 2 + (∫ p, B p ∂μ) / h + (∫ p, C p ∂μ)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hSmall := eventually_small_positive hδ
  have hMeas : ∀ᶠ h in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (normalRemainder f A B C h) μ :=
    hSmall.mono (fun h hh =>
      (normal_remainder_integrable μ f A B C h (hf h hh.1 hh.2) hA hB hC).aestronglyMeasurable)
  have hDom : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᵐ p ∂μ, ‖normalRemainder f A B C h p‖ ≤ G p := by
    simpa only [Real.norm_eq_abs] using hSmall.mono (fun h hh => hBound h hh.1 hh.2)
  have hDCT : Tendsto (fun h => ∫ p, normalRemainder f A B C h p ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ _ : α, (0 : ℝ) ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence G hMeas hDom hG hPoint
  rw [integral_zero] at hDCT
  exact hDCT.congr' (hSmall.mono (fun h hh =>
    integral_normal_remainder μ f A B C h hh.1.ne' (hf h hh.1 hh.2) hA hB hC))

private theorem scalar_iterated (f : ℝ → ℝ) (k : ℕ) (z h : ℝ) :
    iteratedFDeriv ℝ k f z (fun _ => h) = h ^ k * iteratedDeriv k f z := by
  rw [iteratedDeriv_eq_iteratedFDeriv]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] using
    (iteratedFDeriv ℝ k f z).map_smul_univ (fun _ => h) (fun _ => 1)

private theorem scalar_cubic (f : ℝ → ℝ) (δ G h : ℝ) (hh : 0 < h) (hhδ : h < δ)
    (hf : ContDiffOn ℝ 3 f (Ioo (-δ) δ))
    (hG : ∀ t ∈ Ioo (-δ) δ, |iteratedDeriv 3 f t| ≤ G) :
    |(f h - f 0 - h * deriv f 0 - h ^ 2 * (iteratedDeriv 2 f 0 / 2)) / h ^ 2| ≤ |G| * h := by
  let r (t : ℝ) := (1 - t) ^ 2 * (h ^ 3 * iteratedDeriv 3 f (t * h))
  have hSegment (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : t * h ∈ Ioo (-δ) δ :=
    ⟨(show -δ < 0 by linarith only [hh, hhδ]).trans_le (mul_nonneg ht.1 hh.le),
      ((mul_le_mul_of_nonneg_right ht.2 hh.le).trans_eq (one_mul h)).trans_lt hhδ⟩
  have hLine (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ (2 + 1) f (0 + t • h) := by
    rw [zero_add, smul_eq_mul]
    apply (hf.contDiffAt (isOpen_Ioo.mem_nhds (hSegment t ht))).of_le
    norm_num
  have hTaylor0 : f h = (∑ k ∈ Finset.range (2 + 1),
      (k.factorial : ℝ)⁻¹ * (h ^ k * iteratedDeriv k f 0)) +
        (Nat.factorial 2 : ℝ)⁻¹ * (∫ t in (0 : ℝ)..1, r t) := by
    simpa only [zero_add, smul_eq_mul, scalar_iterated, r] using
      map_add_eq_sum_add_integral_iteratedFDeriv (f := f) (x := 0) (y := h) (n := 2) hLine
  have hTaylor : f h = f 0 + h * deriv f 0 + h ^ 2 * (iteratedDeriv 2 f 0 / 2) +
      (2 : ℝ)⁻¹ * (∫ t in (0 : ℝ)..1, r t) := by
    calc
      _ = _ := hTaylor0
      _ = _ := by
        norm_num [Finset.sum_range_succ, Nat.factorial, iteratedDeriv_zero, iteratedDeriv_one] <;> ring
  have hIntegrand (t : ℝ) (ht : t ∈ uIoc (0 : ℝ) 1) : ‖r t‖ ≤ h ^ 3 * |G| := by
    rw [uIoc_of_le zero_le_one] at ht
    have hWt : |(1 - t) ^ 2| ≤ 1 := by
      rw [abs_of_nonneg (sq_nonneg _)]
      exact (pow_le_pow_left₀ (sub_nonneg.mpr ht.2) (sub_le_self 1 ht.1.le) 2).trans_eq (one_pow 2)
    change ‖(1 - t) ^ 2 * (h ^ 3 * iteratedDeriv 3 f (t * h))‖ ≤ h ^ 3 * |G|
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hh.le 3)]
    exact (mul_le_mul_of_nonneg_right hWt (mul_nonneg (pow_nonneg hh.le _) (abs_nonneg _))).trans
      (by simpa only [one_mul] using (mul_le_mul_of_nonneg_left ((hG _ (hSegment t ⟨ht.1.le, ht.2⟩)).trans (le_abs_self G)) (pow_nonneg hh.le 3)))
  have hInt : |∫ t in (0 : ℝ)..1, r t| ≤ h ^ 3 * |G| := by
    simpa only [Real.norm_eq_abs, sub_zero, abs_one, mul_one] using
      intervalIntegral.norm_integral_le_of_norm_le_const (f := r) hIntegrand
  have hGap : f h - f 0 - h * deriv f 0 - h ^ 2 * (iteratedDeriv 2 f 0 / 2) =
      (2 : ℝ)⁻¹ * (∫ t in (0 : ℝ)..1, r t) := by
    linarith only [hTaylor]
  rw [hGap, abs_div, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)⁻¹),
    abs_of_nonneg (sq_nonneg h)]
  apply (div_le_iff₀ (pow_pos hh 2)).2
  calc
    _ ≤ 1 * |∫ t in (0 : ℝ)..1, r t| :=
      mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
    _ ≤ h ^ 3 * |G| := by simpa only [one_mul] using hInt
    _ = _ := by ring

theorem tendsto_normal_integral_of_contDiffOn (μ : Measure α) (f : ℝ → α → ℝ)
    (G : α → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hf : ∀ h, 0 < h → h < δ → Integrable (f h) μ)
    (hA : Integrable (f 0) μ)
    (hB : Integrable (fun p => deriv (fun h => f h p) 0) μ)
    (hC : Integrable (fun p => iteratedDeriv 2 (fun h => f h p) 0 / 2) μ)
    (hG : Integrable G μ)
    (hSmooth : ∀ᵐ p ∂μ, ContDiffOn ℝ 3 (fun h => f h p) (Ioo (-δ) δ))
    (hThird : ∀ᵐ p ∂μ, ∀ h ∈ Ioo (-δ) δ, |iteratedDeriv 3 (fun t => f t p) h| ≤ G p) :
    Tendsto (fun h => (∫ p, f h p ∂μ) / h ^ 2 -
      ((∫ p, f 0 p ∂μ) / h ^ 2 + (∫ p, deriv (fun t => f t p) 0 ∂μ) / h +
        (∫ p, iteratedDeriv 2 (fun t => f t p) 0 / 2 ∂μ)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let B (p : α) := deriv (fun h => f h p) 0
  let C (p : α) := iteratedDeriv 2 (fun h => f h p) 0 / 2
  have hEst : ∀ᵐ p ∂μ, ∀ h, 0 < h → h < δ →
      |normalRemainder f (f 0) B C h p| ≤ |G p| * h := by
    filter_upwards [hSmooth, hThird] with p hp hp'
    intro h hh hhδ
    exact scalar_cubic (fun t => f t p) δ (G p) h hh hhδ hp hp'
  have hLimit : ∀ᵐ p ∂μ, Tendsto (fun h => normalRemainder f (f 0) B C h p)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    filter_upwards [hEst] with p hp
    have hId : Tendsto (fun h : ℝ => h) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hUp : Tendsto (fun h : ℝ => |G p| * h) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hConst : Tendsto (fun _ : ℝ => |G p|) (𝓝[>] (0 : ℝ)) (𝓝 |G p|) :=
        tendsto_const_nhds
      simpa only [mul_zero] using hConst.mul hId
    have hDown : Tendsto (fun h : ℝ => -(|G p| * h)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [neg_zero] using hUp.neg
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hDown hUp
      ((eventually_small_positive hδ).mono (fun h hh => (abs_le.mp (hp h hh.1 hh.2)).1))
      ((eventually_small_positive hδ).mono (fun h hh => (abs_le.mp (hp h hh.1 hh.2)).2))
  exact tendsto_normal_integral μ f (f 0) B C (fun p => |G p| * δ) δ hδ hf
    hA hB hC (hG.abs.mul_const δ) hLimit
    (fun h hh hhδ => hEst.mono (fun p hp =>
      (hp h hh hhδ).trans (mul_le_mul_of_nonneg_left hhδ.le (abs_nonneg _))))

#print axioms normalRemainder
#print axioms normal_remainder_integrable
#print axioms integral_normal_remainder
#print axioms tendsto_normal_integral
#print axioms tendsto_normal_integral_of_contDiffOn

end Knot036.Gaussian
end
