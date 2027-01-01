import CylinderGauge
import Mathlib.MeasureTheory.Integral.Bochner.Basic

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false

open Filter MeasureTheory

namespace Knot036.Cylinder

variable {M : Type*} [MeasurableSpace M] {E : Type*}

theorem moving_mass_le (μ : Measure M) (time : M → ℝ) (W : ℝ → E → E)
    (h : ℝ → M → M) (F : E → E → M → ℝ) (c γ δ a : ℝ) (x : E)
    (hc : 0 ≤ c) (hPres : MeasurePreserving (h a) μ μ)
    (hInt : ∀ z, Integrable (F z z) μ) (hPos : ∀ z p, 0 ≤ F z z p)
    (hRead : ∀ p, F (W a x) (W a x) p = shift γ δ a (time p) ^ 2 * F x x (h a p)) :
    c * (∫ p, F (W a x) (W a x) p ∂μ) ≤
      Real.exp (2 * |δ|) ^ 2 * (c * (∫ p, F x x p ∂μ)) := by
  let D := Real.exp (2 * |δ|) ^ 2
  have hComp : Integrable (fun p => F x x (h a p)) μ :=
    hPres.integrable_comp_of_integrable (hInt x)
  have hMeas : AEStronglyMeasurable (F x x) (Measure.map (h a) μ) := by
    rw [hPres.map_eq]
    exact (hInt x).aestronglyMeasurable
  have hIntegral : (∫ p, F x x (h a p) ∂μ) = ∫ p, F x x p ∂μ := by
    calc
      (∫ p, F x x (h a p) ∂μ) = ∫ p, F x x p ∂(Measure.map (h a) μ) :=
        (integral_map hPres.measurable.aemeasurable hMeas).symm
      _ = ∫ p, F x x p ∂μ := by rw [hPres.map_eq]
  have hPoint (p : M) : F (W a x) (W a x) p ≤ D * F x x (h a p) := by
    rw [hRead p]
    obtain ⟨hShiftPos, hShiftLe⟩ := shift_bound γ δ a (time p)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hShiftPos.le hShiftLe 2)
      (hPos x (h a p))
  calc
    c * (∫ p, F (W a x) (W a x) p ∂μ) ≤ c * (∫ p, D * F x x (h a p) ∂μ) :=
      mul_le_mul_of_nonneg_left
        (integral_mono (hInt (W a x)) (hComp.const_mul D) hPoint) hc
    _ = Real.exp (2 * |δ|) ^ 2 * (c * (∫ p, F x x p ∂μ)) := by
      rw [integral_const_mul, hIntegral]
      change c * (D * (∫ p, F x x p ∂μ)) = D * (c * (∫ p, F x x p ∂μ))
      exact mul_left_comm c D _

theorem moving_overlap_uniform_eventually_zero
    (μ : Measure M) (time : M → ℝ) (W : ℝ → E → E)
    (h : ℝ → M → M) (F : E → E → M → ℝ) (P : E → M → Prop) (c : ℝ)
    (hLeft : ∀ x y p, ¬ P x p → F x y p = 0)
    (hRight : ∀ x y p, ¬ P y p → F x y p = 0)
    (hBound : ∀ x, ∃ r : ℝ, ∀ p, P x p → |time p| ≤ r)
    (hPull : ∀ a x p, P (W a x) p → P x (h a p))
    (hTime : ∀ a p, time (h a p) = time p + a)
    (y : E) (B : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ x, (∀ p, P x p → time p ≤ B) →
      c * (∫ p, F (W (n : ℝ) x) y p ∂μ) = 0 := by
  obtain ⟨r, hr⟩ := hBound y
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (B + r))] with n hn
  intro x hx
  have hZero (p : M) : F (W (n : ℝ) x) y p = 0 := by
    by_cases hy : P y p
    · apply hLeft
      intro hMoved
      have hUpper := hx (h (n : ℝ) p) (hPull (n : ℝ) x p hMoved)
      rw [hTime (n : ℝ) p] at hUpper
      have hLower := (neg_le_abs (time p)).trans (hr p hy)
      linarith only [hn, hUpper, hLower]
    · exact hRight _ _ _ hy
  have hIntegral : (∫ p, F (W (n : ℝ) x) y p ∂μ) = ∫ _ : M, (0 : ℝ) ∂μ :=
    integral_congr_ae (Filter.Eventually.of_forall hZero)
  simp only [hIntegral, integral_zero, mul_zero]

theorem moving_overlap_eventually_zero
    (μ : Measure M) (time : M → ℝ) (W : ℝ → E → E)
    (h : ℝ → M → M) (F : E → E → M → ℝ) (P : E → M → Prop) (c : ℝ)
    (hLeft : ∀ x y p, ¬ P x p → F x y p = 0)
    (hRight : ∀ x y p, ¬ P y p → F x y p = 0)
    (hBound : ∀ x, ∃ r : ℝ, ∀ p, P x p → |time p| ≤ r)
    (hPull : ∀ a x p, P (W a x) p → P x (h a p))
    (hTime : ∀ a p, time (h a p) = time p + a)
    (x y : E) :
    ∀ᶠ n : ℕ in atTop, c * (∫ p, F (W (n : ℝ) x) y p ∂μ) = 0 := by
  obtain ⟨B, hB⟩ := hBound x
  filter_upwards [moving_overlap_uniform_eventually_zero
    μ time W h F P c hLeft hRight hBound hPull hTime y B] with n hn
  exact hn x (fun p hp => (le_abs_self (time p)).trans (hB p hp))

#print axioms moving_mass_le
#print axioms moving_overlap_uniform_eventually_zero
#print axioms moving_overlap_eventually_zero

end Knot036.Cylinder
end
