import ColumnMap
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section

open MeasureTheory
open scoped RealInnerProductSpace InnerProductSpace

namespace Knot036.ShortIndex

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1400000

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]

private theorem weighted_rows (k : α → β → ℝ)
    (hk : Measurable (fun p : α × β => k p.1 p.2)) (M : ℝ)
    (hrow : ∀ᵐ a ∂μ, Integrable (k a) ν ∧ (∫ b, |k a b| ∂ν) ≤ M)
    (w : α → ℝ) (hw : Integrable w μ) (hw0 : ∀ a, 0 ≤ w a) :
    Integrable (fun p : α × β => |k p.1 p.2| * w p.1) (μ.prod ν) ∧
      (∫ p : α × β, |k p.1 p.2| * w p.1 ∂(μ.prod ν)) ≤ M * ∫ a, w a ∂μ := by
  let U : α × β → ℝ := fun p => |k p.1 p.2| * w p.1
  have hwm : AEStronglyMeasurable (fun p : α × β => w p.1) (μ.prod ν) :=
    hw.aestronglyMeasurable.comp_fst
  have hkm : AEStronglyMeasurable (fun p : α × β => |k p.1 p.2|) (μ.prod ν) :=
    by simpa only [Real.norm_eq_abs] using hk.norm.aestronglyMeasurable (μ := μ.prod ν)
  have hUm : AEStronglyMeasurable U (μ.prod ν) := hkm.mul hwm
  have hU0 (p : α × β) : 0 ≤ U p := mul_nonneg (abs_nonneg _) (hw0 p.1)
  have hslice : ∀ᵐ a ∂μ, Integrable (fun b => U (a, b)) ν := by
    filter_upwards [hrow] with a ha
    simpa only [U, Real.norm_eq_abs] using ha.1.norm.mul_const (w a)
  have hlim : ∀ᵐ a ∂μ, (∫ b, U (a, b) ∂ν) ≤ M * w a := by
    filter_upwards [hrow] with a ha
    change (∫ b, |k a b| * w a ∂ν) ≤ M * w a
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right ha.2 (hw0 a)
  have hIter : Integrable (fun a => ∫ b, U (a, b) ∂ν) μ := by
    refine (hw.const_mul M).mono' hUm.integral_prod_right' ?_
    filter_upwards [hlim] with a ha
    rw [Real.norm_of_nonneg (integral_nonneg (fun b => hU0 (a, b)))]
    exact ha
  have hU : Integrable U (μ.prod ν) := by
    refine (integrable_prod_iff hUm).mpr ⟨hslice, ?_⟩
    have heq : (fun a => ∫ b, ‖U (a, b)‖ ∂ν) = (fun a => ∫ b, U (a, b) ∂ν) := by
      funext a
      exact integral_congr_ae (ae_of_all ν (fun b => Real.norm_of_nonneg (hU0 (a, b))))
    rw [heq]
    exact hIter
  refine ⟨hU, ?_⟩
  change (∫ p, U p ∂(μ.prod ν)) ≤ M * ∫ a, w a ∂μ
  rw [integral_prod U hU, ← integral_const_mul]
  exact integral_mono_ae hIter (hw.const_mul M) hlim

private theorem weighted_pair (k : α → β → ℝ)
    (hk : Measurable (fun p : α × β => k p.1 p.2)) (M : ℝ)
    (hrow : ∀ᵐ a ∂μ, Integrable (k a) ν ∧ (∫ b, |k a b| ∂ν) ≤ M)
    (hcol : ∀ᵐ b ∂ν, Integrable (fun a => k a b) μ ∧ (∫ a, |k a b| ∂μ) ≤ M)
    {f : α → ℝ} {g : β → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 ν) :
    Integrable (fun p : α × β => f p.1 * k p.1 p.2 * g p.2) (μ.prod ν) ∧
      (∫ p : α × β, f p.1 * k p.1 p.2 * g p.2 ∂(μ.prod ν)) ≤
        M * ((∫ a, f a ^ 2 ∂μ) + ∫ b, g b ^ 2 ∂ν) / 2 := by
  let U : α × β → ℝ := fun p => |k p.1 p.2| * f p.1 ^ 2
  let V : α × β → ℝ := fun p => |k p.1 p.2| * g p.2 ^ 2
  let W : α × β → ℝ := fun p => f p.1 * k p.1 p.2 * g p.2
  obtain ⟨hU, hUI⟩ := weighted_rows k hk M hrow (fun a => f a ^ 2) hf.integrable_sq (fun a => sq_nonneg _)
  have hkswap : Measurable (fun p : β × α => k p.2 p.1) := hk.comp measurable_swap
  obtain ⟨hVswap, hVIswap⟩ := weighted_rows (μ := ν) (ν := μ)
    (fun b a => k a b) hkswap M hcol (fun b => g b ^ 2) hg.integrable_sq (fun b => sq_nonneg _)
  have hV : Integrable V (μ.prod ν) := hVswap.swap
  have hVI : (∫ p, V p ∂(μ.prod ν)) ≤ M * ∫ b, g b ^ 2 ∂ν := by
    rw [← integral_prod_swap V]
    exact hVIswap
  have hfm : AEStronglyMeasurable (fun p : α × β => f p.1) (μ.prod ν) :=
    hf.aestronglyMeasurable.comp_fst
  have hgm : AEStronglyMeasurable (fun p : α × β => g p.2) (μ.prod ν) :=
    hg.aestronglyMeasurable.comp_snd
  have hWm : AEStronglyMeasurable W (μ.prod ν) := (hfm.mul hk.aestronglyMeasurable).mul hgm
  have hbound (p : α × β) : ‖W p‖ ≤ (U p + V p) / 2 := by
    have hab : |f p.1| * |g p.2| ≤ (f p.1 ^ 2 + g p.2 ^ 2) / 2 := by
      nlinarith only [sq_nonneg (|f p.1| - |g p.2|), sq_abs (f p.1), sq_abs (g p.2)]
    calc
      _ = |k p.1 p.2| * (|f p.1| * |g p.2|) := by
        simp only [W, Real.norm_eq_abs, abs_mul]
        ring
      _ ≤ |k p.1 p.2| * ((f p.1 ^ 2 + g p.2 ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left hab (abs_nonneg _)
      _ = _ := by simp only [U, V]; ring
  have hdom : Integrable (fun p => (U p + V p) / 2) (μ.prod ν) := (hU.add hV).div_const 2
  have hW : Integrable W (μ.prod ν) := hdom.mono' hWm (ae_of_all _ hbound)
  refine ⟨hW, ?_⟩
  change (∫ p, W p ∂(μ.prod ν)) ≤ M * ((∫ a, f a ^ 2 ∂μ) + ∫ b, g b ^ 2 ∂ν) / 2
  calc
    _ ≤ ∫ p, (U p + V p) / 2 ∂(μ.prod ν) :=
      integral_mono hW hdom (fun p => (le_abs_self (W p)).trans
        (by simpa only [Real.norm_eq_abs] using hbound p))
    _ = ((∫ p, U p ∂(μ.prod ν)) + ∫ p, V p ∂(μ.prod ν)) / 2 := by
      rw [integral_div, integral_add hU hV]
    _ ≤ (M * (∫ a, f a ^ 2 ∂μ) + M * (∫ b, g b ^ 2 ∂ν)) / 2 :=
      div_le_div_of_nonneg_right (add_le_add hUI hVI) (by norm_num)
    _ = _ := by ring

private theorem isometry_sq_integral {γ E : Type*} [MeasurableSpace γ] {η : Measure γ}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (u : E →ₗᵢ[ℝ] Lp ℝ 2 η) (x : E) :
    (∫ a, (u x) a ^ 2 ∂η) = ‖x‖ ^ 2 := by
  calc
    _ = ∫ a, ⟪(u x) a, (u x) a⟫_ℝ ∂η := by simp only [Real.inner_apply, pow_two]
    _ = ⟪u x, u x⟫_ℝ := (L2.inner_def (u x) (u x)).symm
    _ = _ := by rw [u.inner_map_map, real_inner_self_eq_norm_sq]

theorem columnMap_schur {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    (h : H →ₗᵢ[ℝ] Lp ℝ 2 μ) (r : K →ₗᵢ[ℝ] Lp ℝ 2 ν)
    (v : α → K) (hv : MemLp v 2 μ) (k : α → β → ℝ)
    (hk : Measurable (fun p : α × β => k p.1 p.2))
    (hkernel : ∀ᵐ a ∂μ, (fun b => (r (v a)) b) =ᵐ[ν] k a)
    (M : ℝ) (hM : 0 ≤ M)
    (hrow : ∀ᵐ a ∂μ, Integrable (k a) ν ∧ (∫ b, |k a b| ∂ν) ≤ M)
    (hcol : ∀ᵐ b ∂ν, Integrable (fun a => k a b) μ ∧ (∫ a, |k a b| ∂μ) ≤ M) :
    ‖columnMap h v hv‖ ≤ M := by
  let T := columnMap h v hv
  have hpair (x : H) (y : K) : ⟪T x, y⟫_ℝ ≤ M * (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 := by
    let f : α → ℝ := h x
    let g : β → ℝ := r y
    have hf : MemLp f 2 μ := Lp.memLp (h x)
    have hg : MemLp g 2 ν := Lp.memLp (r y)
    obtain ⟨hW, hWB⟩ := weighted_pair k hk M hrow hcol hf hg
    have hrepr : ⟪T x, y⟫_ℝ =
        ∫ p : α × β, f p.1 * k p.1 p.2 * g p.2 ∂(μ.prod ν) := by
      change ⟪columnMap h v hv x, y⟫_ℝ = _
      rw [columnMap_inner, integral_prod _ hW]
      apply integral_congr_ae
      filter_upwards [hkernel] with a ha
      have hka : ⟪v a, y⟫_ℝ = ∫ b, k a b * g b ∂ν := by
        calc
          _ = ⟪r (v a), r y⟫_ℝ := (r.inner_map_map _ _).symm
          _ = ∫ b, ⟪(r (v a)) b, g b⟫_ℝ ∂ν := L2.inner_def (r (v a)) (r y)
          _ = _ := by
            apply integral_congr_ae
            filter_upwards [ha] with b hb
            rw [Real.inner_apply, hb]
      change f a * ⟪v a, y⟫_ℝ = ∫ b, f a * k a b * g b ∂ν
      rw [hka, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all ν (fun b => (mul_assoc _ _ _).symm))
    have hfx : (∫ a, f a ^ 2 ∂μ) = ‖x‖ ^ 2 := isometry_sq_integral h x
    have hgy : (∫ b, g b ^ 2 ∂ν) = ‖y‖ ^ 2 := isometry_sq_integral r y
    rw [hrepr, ← hfx, ← hgy]
    exact hWB
  refine T.opNorm_le_bound hM (fun x => ?_)
  by_cases hx : x = 0
  · simp [hx]
  by_cases hTx : T x = 0
  · rw [hTx, norm_zero]
    exact mul_nonneg hM (norm_nonneg x)
  have hz : ‖T x‖ ≠ 0 := norm_ne_zero_iff.mpr hTx
  let y := (‖x‖ / ‖T x‖) • T x
  have hy : ‖y‖ = ‖x‖ := by
    change ‖(‖x‖ / ‖T x‖) • T x‖ = ‖x‖
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)),
      div_mul_cancel₀ _ hz]
  have hi : ⟪T x, y⟫_ℝ = ‖x‖ * ‖T x‖ := by
    change ⟪T x, (‖x‖ / ‖T x‖) • T x⟫_ℝ = _
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, pow_two, ← mul_assoc, div_mul_cancel₀ _ hz]
  have hb := hpair x y
  rw [hi, hy] at hb
  apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hx)).mp
  calc
    ‖T x‖ * ‖x‖ = ‖x‖ * ‖T x‖ := mul_comm _ _
    _ ≤ M * (‖x‖ ^ 2 + ‖x‖ ^ 2) / 2 := hb
    _ = _ := by ring

#print axioms columnMap_schur

end Knot036.ShortIndex
end
