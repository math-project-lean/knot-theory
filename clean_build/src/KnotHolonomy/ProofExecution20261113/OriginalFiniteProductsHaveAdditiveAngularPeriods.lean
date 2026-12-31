import KnotHolonomy.ProofExecution20261113.OriginalDiskInverseDirectionsHaveTheirActualAngularPeriod
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Operations

noncomputable section
open MeasureTheory
open scoped ContDiff
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
open KnotHolonomy.ProofExecution20261113.OriginalActualInverseNormalHasItsSignedRealAngularPeriod (angularRate)

namespace KnotHolonomy.ProofExecution20261113.OriginalFiniteProductsHaveAdditiveAngularPeriods

universe u

private theorem rate_log (f : ℝ → ℂ) (x : ℝ) :
    angularRate f x = (logDeriv f x).im := by
  simp only [angularRate, logDeriv_apply, div_eq_mul_inv, mul_comm]

private theorem rate_int {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (hn : ∀ t, f t ≠ 0) :
    IntervalIntegrable (angularRate f) volume 0 (2 * Real.pi) := by
  have hc : Continuous (angularRate f) :=
    Complex.continuous_im.comp ((hf.continuous.inv₀ hn).mul (hf.continuous_deriv (by simp)))
  exact hc.intervalIntegrable _ _

theorem finite_products_have_additive_angular_periods :
  ∀ {ι : Type u} (s : Finset ι) (f : ι → ℝ → ℂ),
    (∀ i ∈ s, ContDiff ℝ ∞ (f i)) → (∀ i ∈ s, ∀ t, f i t ≠ 0) →
    let U := fun t => ∏ i ∈ s, f i t
    ContDiff ℝ ∞ U ∧ (∀ t, U t ≠ 0) ∧
    (∀ t, angularRate U t = ∑ i ∈ s, angularRate (f i) t) ∧
    IntervalIntegrable (angularRate U) volume 0 (2 * Real.pi) ∧
    (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate U t) =
      ∑ i ∈ s, (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate (f i) t) ∧
    ∀ w : ℝ → ℂ, ContDiff ℝ ∞ w → (∀ t, w t ≠ 0) →
      let W := fun t => w t * U t
      ContDiff ℝ ∞ W ∧ (∀ t, W t ≠ 0) ∧
      (∀ t, angularRate W t = angularRate w t + angularRate U t) ∧
      IntervalIntegrable (angularRate w) volume 0 (2 * Real.pi) ∧
      IntervalIntegrable (angularRate W) volume 0 (2 * Real.pi) ∧
      (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate W t) =
        (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate w t) +
        (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate U t) := by
  intro ι s f hf hn U
  have hu : ContDiff ℝ ∞ U := contDiff_prod hf
  have hz : ∀ t, U t ≠ 0 := fun t => Finset.prod_ne_zero_iff.mpr fun i hi => hn i hi t
  have hr : ∀ t, angularRate U t = ∑ i ∈ s, angularRate (f i) t := by
    intro t
    simp only [rate_log]
    unfold U
    rw [logDeriv_fun_prod (f := f) (s := s) (x := t) (fun i hi => hn i hi t)
      (fun i hi => (hf i hi).differentiable (by simp) t), Complex.im_sum]
  have hi := rate_int hu hz
  refine ⟨hu, hz, hr, hi, ?_, ?_⟩
  · rw [show angularRate U = fun t => ∑ i ∈ s, angularRate (f i) t from funext hr]
    exact intervalIntegral.integral_finsetSum (f := fun i => angularRate (f i))
      (fun i h => rate_int (hf i h) (hn i h))
  intro w hw hwz W
  have hW : ContDiff ℝ ∞ W := hw.mul hu
  have hWz : ∀ t, W t ≠ 0 := fun t => mul_ne_zero (hwz t) (hz t)
  have hWr : ∀ t, angularRate W t = angularRate w t + angularRate U t := by
    intro t
    simp only [rate_log]
    unfold W
    rw [logDeriv_fun_mul t (hwz t) (hz t) (hw.differentiable (by simp) t)
      (hu.differentiable (by simp) t), Complex.add_im]
  have hwi := rate_int hw hwz
  refine ⟨hW, hWz, hWr, hwi, rate_int hW hWz, ?_⟩
  rw [show angularRate W = fun t => angularRate w t + angularRate U t from funext hWr]
  exact intervalIntegral.integral_add hwi hi

private theorem checkedExpected :
  ∀ {ι : Type u} (s : Finset ι) (f : ι → ℝ → ℂ),
    (∀ i ∈ s, ContDiff ℝ ∞ (f i)) → (∀ i ∈ s, ∀ t, f i t ≠ 0) →
    let U := fun t => ∏ i ∈ s, f i t
    ContDiff ℝ ∞ U ∧ (∀ t, U t ≠ 0) ∧
    (∀ t, angularRate U t = ∑ i ∈ s, angularRate (f i) t) ∧
    IntervalIntegrable (angularRate U) volume 0 (2 * Real.pi) ∧
    (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate U t) =
      ∑ i ∈ s, (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate (f i) t) ∧
    ∀ w : ℝ → ℂ, ContDiff ℝ ∞ w → (∀ t, w t ≠ 0) →
      let W := fun t => w t * U t
      ContDiff ℝ ∞ W ∧ (∀ t, W t ≠ 0) ∧
      (∀ t, angularRate W t = angularRate w t + angularRate U t) ∧
      IntervalIntegrable (angularRate w) volume 0 (2 * Real.pi) ∧
      IntervalIntegrable (angularRate W) volume 0 (2 * Real.pi) ∧
      (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate W t) =
        (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate w t) +
        (∫ t in (0 : ℝ)..(2 * Real.pi), angularRate U t) := finite_products_have_additive_angular_periods.{u}

end KnotHolonomy.ProofExecution20261113.OriginalFiniteProductsHaveAdditiveAngularPeriods
