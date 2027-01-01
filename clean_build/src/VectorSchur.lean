import SchurColumns
import WholeColumns

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1650000
set_option maxRecDepth 8800

open MeasureTheory
open scoped RealInnerProductSpace InnerProductSpace

namespace Knot036.ShortIndex

open private weighted_pair from SchurColumns
open private l2_norm_sq_integral from ColumnMap

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
  (μ : Measure α) (ν : Measure β) [SigmaFinite μ] [SigmaFinite ν]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  (v : α → Lp V 2 ν) (hv : MemLp v 2 μ) (k : α → β → ℝ)
  (hk : Measurable (fun p : α × β => k p.1 p.2))
  (hkernel : ∀ᵐ a ∂μ, ∀ᵐ b ∂ν, ‖v a b‖ ≤ |k a b|)
  (M : ℝ) (hM : 0 ≤ M)
  (hrow : ∀ᵐ a ∂μ, Integrable (k a) ν ∧ (∫ b, |k a b| ∂ν) ≤ M)
  (hcol : ∀ᵐ b ∂ν, Integrable (fun a => k a b) μ ∧ (∫ a, |k a b| ∂μ) ≤ M)

include hk hkernel hM hrow hcol in
theorem vector_schur : ‖whole μ v hv‖ ≤ M := by
  let T := whole μ v hv
  have hkAbs : Measurable (fun p : α × β => |k p.1 p.2|) := by
    simpa only [Real.norm_eq_abs] using hk.norm
  have hrowAbs : ∀ᵐ a ∂μ, Integrable (fun b => |k a b|) ν ∧ (∫ b, abs (|k a b|) ∂ν) ≤ M := by
    filter_upwards [hrow] with a ha
    simpa only [Real.norm_eq_abs, abs_abs] using And.intro ha.1.norm ha.2
  have hcolAbs : ∀ᵐ b ∂ν, Integrable (fun a => |k a b|) μ ∧ (∫ a, abs (|k a b|) ∂μ) ≤ M := by
    filter_upwards [hcol] with b hb
    simpa only [Real.norm_eq_abs, abs_abs] using And.intro hb.1.norm hb.2
  have hPair (x : Lp ℝ 2 μ) (y : Lp V 2 ν) :
      ⟪T x, y⟫_ℝ ≤ M * (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 := by
    let w : α × β → ℝ := fun p => ‖x p.1‖ * |k p.1 p.2| * ‖y p.2‖
    obtain ⟨hw, hBound⟩ := weighted_pair (μ := μ) (ν := ν) (fun a b => |k a b|) hkAbs M
      hrowAbs hcolAbs (Lp.memLp x).norm (Lp.memLp y).norm
    have hwInt : Integrable w (μ.prod ν) := hw
    have hLeft : Integrable (fun a => x a * ⟪v a, y⟫_ℝ) μ := by
      have hVec := columnMap_integrable (LinearIsometry.id : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ) hv x
      have hInner := (innerSL ℝ y).integrable_comp hVec
      simpa only [LinearIsometry.id_apply, innerSL_apply_apply, real_inner_smul_right, real_inner_comm y] using hInner
    have hSlice : ∀ᵐ a ∂μ, x a * ⟪v a, y⟫_ℝ ≤ ∫ b, w (a, b) ∂ν := by
      filter_upwards [hkernel, hwInt.prod_right_ae] with a ha hwA
      rw [L2.inner_def, ← integral_const_mul]
      refine integral_mono_ae ((L2.integrable_inner (v a) y).const_mul (x a)) hwA ?_
      filter_upwards [ha] with b h
      change x a * ⟪v a b, y b⟫_ℝ ≤ ‖x a‖ * |k a b| * ‖y b‖
      calc
        _ ≤ |x a * ⟪v a b, y b⟫_ℝ| := le_abs_self _
        _ = ‖x a‖ * |⟪v a b, y b⟫_ℝ| := by rw [abs_mul, Real.norm_eq_abs]
        _ ≤ ‖x a‖ * (‖v a b‖ * ‖y b‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (norm_nonneg _)
        _ ≤ ‖x a‖ * (|k a b| * ‖y b‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h (norm_nonneg _)) (norm_nonneg _)
        _ = _ := (mul_assoc _ _ _).symm
    calc
      ⟪T x, y⟫_ℝ = ∫ a, x a * ⟪v a, y⟫_ℝ ∂μ :=
        columnMap_inner (LinearIsometry.id : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ) v hv x y
      _ ≤ ∫ a, ∫ b, w (a, b) ∂ν ∂μ := integral_mono_ae hLeft hwInt.integral_prod_left hSlice
      _ = ∫ p, w p ∂(μ.prod ν) := (integral_prod w hwInt).symm
      _ ≤ M * (‖x‖ ^ 2 + ‖y‖ ^ 2) / 2 := by
        rw [l2_norm_sq_integral x, l2_norm_sq_integral y]
        exact hBound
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
  have hb := hPair x y
  rw [hi, hy] at hb
  apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hx)).mp
  calc
    ‖T x‖ * ‖x‖ = ‖x‖ * ‖T x‖ := mul_comm _ _
    _ ≤ M * (‖x‖ ^ 2 + ‖x‖ ^ 2) / 2 := hb
    _ = M * ‖x‖ * ‖x‖ := by ring

include hk hkernel hM hrow hcol in
theorem vector_schur_comp {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (S : Lp V 2 ν →L[ℝ] H) (hS : ‖S‖ ≤ 1) :
    ‖whole μ (fun a => S (v a)) (hv.continuousLinearMap_comp S)‖ ≤ M := by
  have hEq : S.comp (whole μ v hv) =
      whole μ (fun a => S (v a)) (hv.continuousLinearMap_comp S) :=
    columnMap_comp (LinearIsometry.id : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ) v hv S
  have hT := vector_schur μ ν v hv k hk hkernel M hM hrow hcol
  rw [← hEq]
  calc
    _ ≤ ‖S‖ * ‖whole μ v hv‖ := S.opNorm_comp_le _
    _ ≤ 1 * ‖whole μ v hv‖ := mul_le_mul_of_nonneg_right hS (norm_nonneg _)
    _ ≤ M := (one_mul _).trans_le hT

#print axioms vector_schur
#print axioms vector_schur_comp

end Knot036.ShortIndex
end
