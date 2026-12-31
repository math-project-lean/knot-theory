import KnotHolonomy.Dots.Development.ImmersedCobordism.BlowupChartTransition
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Complex
import Mathlib.LinearAlgebra.Basis.Fin

/-! # Actual real Jacobian sign of the complex blow-up chart transition -/
noncomputable section
open Set Function Filter Manifold
open scoped Topology ContDiff Manifold NNReal ComplexConjugate
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism

/-- Determinant in the literal ordered complex coordinate basis. -/
theorem complexPairLinearMap_det (L : (ℂ × ℂ) →ₗ[ℂ] (ℂ × ℂ)) :
    LinearMap.det L = (L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2 := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℂ), Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

/-- An actual complex derivative has real determinant equal to the norm square
of its complex determinant. The real basis order is fixed by complexFour_standard_basis. -/
theorem real_jacobian_of_complex_derivative {f : (ℂ × ℂ) → (ℂ × ℂ)} {v : ℂ × ℂ}
    {L : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ)} (h : HasFDerivAt f L v) :
    LinearMap.det (fderiv ℝ f v).toLinearMap = Complex.normSq (LinearMap.det L.toLinearMap) := by
  rw [(h.restrictScalars ℝ).fderiv]
  change LinearMap.det (L.toLinearMap.restrictScalars ℝ) = _
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_eq]
  rfl

def blowupSwitchDifferential (v : ℂ × ℂ) : (ℂ × ℂ) →L[ℂ] (ℂ × ℂ) :=
  ((-(v.1 ^ 2)⁻¹) • ContinuousLinearMap.fst ℂ ℂ ℂ).prod
    (v.1 • ContinuousLinearMap.snd ℂ ℂ ℂ + v.2 • ContinuousLinearMap.fst ℂ ℂ ℂ)

theorem blowupChartSwitch_hasFDerivAt (v : ℂ × ℂ) (hv : v.1 ≠ 0) :
    HasFDerivAt blowupChartSwitch (blowupSwitchDifferential v) v := by
  have hf : HasFDerivAt (fun w : ℂ × ℂ => w.1⁻¹)
      ((-(v.1 ^ 2)⁻¹) • ContinuousLinearMap.fst ℂ ℂ ℂ) v := by
    have hi : HasFDerivAt (fun w : ℂ × ℂ => w.1⁻¹)
        ((ContinuousLinearMap.toSpanSingleton ℂ (-(v.1 ^ 2)⁻¹)).comp
          (ContinuousLinearMap.fst ℂ ℂ ℂ)) v := by
      simpa only [Function.comp_def] using! (hasDerivAt_inv hv).hasFDerivAt.comp v
        (hasFDerivAt_fst (𝕜 := ℂ))
    have hL : (ContinuousLinearMap.toSpanSingleton ℂ (-(v.1 ^ 2)⁻¹)).comp
        (ContinuousLinearMap.fst ℂ ℂ ℂ) =
          (-(v.1 ^ 2)⁻¹) • ContinuousLinearMap.fst ℂ ℂ ℂ := by
      apply ContinuousLinearMap.ext
      intro w
      change w.1 * (-(v.1 ^ 2)⁻¹) = (-(v.1 ^ 2)⁻¹) * w.1
      ring
    rwa [hL] at hi

  exact hf.prodMk ((hasFDerivAt_fst (𝕜 := ℂ)).mul (hasFDerivAt_snd (𝕜 := ℂ)))

/-- The actual complex determinant of the base-first/fiber-second switch is -1/lambda. -/
theorem blowupSwitchDifferential_det (v : ℂ × ℂ) (hv : v.1 ≠ 0) :
    LinearMap.det (blowupSwitchDifferential v).toLinearMap = -v.1⁻¹ := by
  rw [complexPairLinearMap_det]
  simp [blowupSwitchDifferential]
  field_simp

/-- Real chart compatibility preserves the standard complex orientation. -/
theorem blowupChartSwitch_real_jacobian (v : ℂ × ℂ) (hv : v.1 ≠ 0) :
    LinearMap.det (fderiv ℝ blowupChartSwitch v).toLinearMap = Complex.normSq v.1⁻¹ := by
  rw [real_jacobian_of_complex_derivative (blowupChartSwitch_hasFDerivAt v hv),
    blowupSwitchDifferential_det v hv, Complex.normSq_neg]

theorem blowupChartSwitch_real_jacobian_pos (v : ℂ × ℂ) (hv : v.1 ≠ 0) :
    0 < LinearMap.det (fderiv ℝ blowupChartSwitch v).toLinearMap := by
  rw [blowupChartSwitch_real_jacobian v hv]
  exact Complex.normSq_pos.mpr (inv_ne_zero hv)

end KnotHolonomy.Dots.Development.ImmersedCobordism
