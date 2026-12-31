import KnotHolonomy.Dots.Development.SphereIntegration.ConeDivergenceGeometry
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! Genuine native derivative of the finite coordinate determinant and its inverse-matrix trace formula. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Module Manifold
open scoped Manifold ContDiff Matrix
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement

/-- The ordinary determinant is genuinely continuous and multilinear in its three real rows. -/
def detThreeMultilinear : ContinuousMultilinearMap ℝ (fun _ : Fin 3 => Fin 3 → ℝ) ℝ :=
  { (Matrix.detRowAlternating : (Fin 3 → ℝ) [⋀^Fin 3]→ₗ[ℝ] ℝ).toMultilinearMap with
    cont := by exact continuous_id.matrix_det }

@[simp] theorem detThreeMultilinear_apply (C : Fin 3 → Fin 3 → ℝ) :
    detThreeMultilinear C = Matrix.det C := rfl

/-- Actual manifold differentiation of the determinant, as the sum of differentiated rows. -/
theorem native_mvfderiv_det_three (K : Representative) (C : Complement K → Fin 3 → Fin 3 → ℝ)
    (p : Complement K) (hC : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Fin 3 → Fin 3 → ℝ) C p)
    (u : TangentSpace (𝓡 3) p) :
    mvfderiv (𝓡 3) (fun q => Matrix.det (C q)) p u =
      ∑ j : Fin 3, Matrix.det (Matrix.updateRow (C p) j (mvfderiv (𝓡 3) C p u j)) := by
  have hd := detThreeMultilinear.hasFDerivAt (C p)
  change mvfderiv (𝓡 3) (detThreeMultilinear ∘ C) p u = _
  rw [mvfderiv_comp p hd.differentiableAt.mdifferentiableAt hC,
    mvfderiv_eq_fderiv, hd.fderiv]
  change detThreeMultilinear.linearDeriv (C p) (mvfderiv (𝓡 3) C p u) = _
  rw [ContinuousMultilinearMap.linearDeriv_apply]
  rfl

/-- Replacing a row is calculated through the actual inverse coefficient matrix. -/
theorem det_updateRow_right_inverse (C P B : Matrix (Fin 3) (Fin 3) ℝ)
    (hPC : P * C = 1) (j : Fin 3) :
    Matrix.det (Matrix.updateRow C j (B j)) = (B * P) j j * Matrix.det C := by
  have he : (∑ k : Fin 3, (B * P) j k • C k) = B j := by
    ext i
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M j i)
      (show (B * P) * C = B by rw [Matrix.mul_assoc, hPC, Matrix.mul_one])
    simpa only [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h
  rw [← he, Matrix.det_updateRow_sum]
  rfl

/-- Exact finite Jacobi row sum, with its determinant factor and trace order explicit. -/
theorem det_row_sum_right_inverse (C P B : Matrix (Fin 3) (Fin 3) ℝ) (hPC : P * C = 1) :
    (∑ j : Fin 3, Matrix.det (Matrix.updateRow C j (B j))) = Matrix.det C * Matrix.trace (P * B) := by
  simp only [det_updateRow_right_inverse C P B hPC]
  rw [← Finset.sum_mul]
  change Matrix.trace (B * P) * Matrix.det C = Matrix.det C * Matrix.trace (P * B)
  rw [Matrix.trace_mul_comm, mul_comm]

end KnotHolonomy.Dots.Development.SphereIntegration
