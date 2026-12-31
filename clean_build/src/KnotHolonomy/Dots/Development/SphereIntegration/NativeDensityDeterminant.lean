import KnotHolonomy.Dots.Development.SphereIntegration.NativeDeterminantDerivative
import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeDivergenceFrame

/-! The genuine derivative of the actual density/frame determinant identity. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Manifold Filter Topology
open scoped Manifold ContDiff Matrix
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement

/-- Differentiate a genuine local density-times-determinant equality; no logarithmic derivative is postulated. -/
theorem native_density_det_derivative (K : Representative) (D : Complement K → ℝ)
    (C : Complement K → Fin 3 → Fin 3 → ℝ) (p : Complement K)
    (hD : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) D p)
    (hC : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Fin 3 → Fin 3 → ℝ) C p)
    (hDC : ∀ᶠ q in 𝓝 p, D q * Matrix.det (C q) = 1)
    (P : Matrix (Fin 3) (Fin 3) ℝ) (hPC : P * Matrix.of (C p) = 1) (u : TangentSpace (𝓡 3) p) :
    mvfderiv (𝓡 3) D p u = -D p * Matrix.trace (P * Matrix.of (mvfderiv (𝓡 3) C p u)) := by
  have hdet : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun q => Matrix.det (C q)) p := by
    change MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (detThreeMultilinear ∘ C) p
    exact (detThreeMultilinear.hasFDerivAt (C p)).differentiableAt.mdifferentiableAt.comp p hC
  have hz : mvfderiv (𝓡 3) (fun q => D q * Matrix.det (C q)) p u = 0 := by
    have he : (fun q => D q * Matrix.det (C q)) =ᶠ[𝓝 p] (fun _ => (1 : ℝ)) := hDC
    unfold mvfderiv
    rw [he.mfderiv_eq, mfderiv_const]
    simp
  rw [mvfderiv_fun_mul hD hdet] at hz
  simp only [add_apply, smul_apply, smul_eq_mul] at hz
  rw [native_mvfderiv_det_three K C p hC u,
    det_row_sum_right_inverse (C p) P (mvfderiv (𝓡 3) C p u) hPC] at hz
  change D p * (Matrix.det (C p) * Matrix.trace (P * Matrix.of (mvfderiv (𝓡 3) C p u))) +
    Matrix.det (C p) * mvfderiv (𝓡 3) D p u = 0 at hz
  have hdet0 : Matrix.det (C p) ≠ 0 := by
    intro he
    have hv := hDC.self_of_nhds
    rw [he, mul_zero] at hv
    exact zero_ne_one hv
  have hm : (mvfderiv (𝓡 3) D p u + D p * Matrix.trace (P * Matrix.of (mvfderiv (𝓡 3) C p u))) *
      Matrix.det (C p) = 0 := by nlinarith [hz]
  have hs := (mul_eq_zero.mp hm).resolve_right hdet0
  linarith

end KnotHolonomy.Dots.Development.SphereIntegration
