import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeRotatedDerivatives

/-! Actual normal Cartesian divergence and exterior rows; the moving polar corrections are derived and cancel. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Module Manifold Bundle
open scoped Manifold ContDiff Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace

/-- Exact normal divergence identity for the actual covered connection and one-form. -/
theorem nativeTubeCartesian_divergence_conversion (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (α : ConeSmoothOneForm K HilbertSU2) (x : nativeTubeSourceOpen K) :
    nativeTubeCoveredCartesianDerivative K n A hA (nativeTubeCoveredCartesianCoefficient K n α 1) x 1 +
      nativeTubeCoveredCartesianDerivative K n A hA (nativeTubeCoveredCartesianCoefficient K n α 2) x 2 =
      nativeTubeCoveredDerivative K n A hA (nativeTubeCoveredCoefficient K n α 1) x 1 +
      nativeTubeCoveredDerivative K n A hA (nativeTubeCoveredCoefficient K n α 2) x 2 + ‖x.1.2‖⁻¹ • nativeTubeCoveredCoefficient K n α 1 x := by
  rw [nativeTubeCoveredCartesianDerivative_one, nativeTubeCoveredCartesianDerivative_two]
  simp only [nativeTubeCoveredDerivative_cartesian_one K hn A hA α,
    nativeTubeCoveredDerivative_cartesian_two K hn A hA α, nativeTubeRotation_radial, nativeTubeRotation_angular,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    zero_smul, add_zero, sub_zero]
  calc
    _ = (nativeTubeRotation K 0 x ^ 2 + nativeTubeRotation K 1 x ^ 2) •
      (nativeTubeCoveredDerivative K n A hA (nativeTubeCoveredCoefficient K n α 1) x 1 +
      nativeTubeCoveredDerivative K n A hA (nativeTubeCoveredCoefficient K n α 2) x 2 + ‖x.1.2‖⁻¹ • nativeTubeCoveredCoefficient K n α 1 x) := by module
    _ = _ := by rw [nativeTubeRotation_sq, one_smul]

/-- Exact normal exterior identity for the actual covered connection and one-form. -/
theorem nativeTubeCartesian_exterior_conversion (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (α : ConeSmoothOneForm K HilbertSU2) (x : nativeTubeSourceOpen K) :
    nativeTubeCoveredCartesianDerivative K n A hA (nativeTubeCoveredCartesianCoefficient K n α 2) x 1 -
      nativeTubeCoveredCartesianDerivative K n A hA (nativeTubeCoveredCartesianCoefficient K n α 1) x 2 =
      nativeTubeCoveredDerivative K n A hA (nativeTubeCoveredCoefficient K n α 2) x 1 -
      nativeTubeCoveredDerivative K n A hA (nativeTubeCoveredCoefficient K n α 1) x 2 + ‖x.1.2‖⁻¹ • nativeTubeCoveredCoefficient K n α 2 x := by
  rw [nativeTubeCoveredCartesianDerivative_one, nativeTubeCoveredCartesianDerivative_two]
  simp only [nativeTubeCoveredDerivative_cartesian_one K hn A hA α,
    nativeTubeCoveredDerivative_cartesian_two K hn A hA α, nativeTubeRotation_radial, nativeTubeRotation_angular,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    zero_smul, add_zero, sub_zero]
  calc
    _ = (nativeTubeRotation K 0 x ^ 2 + nativeTubeRotation K 1 x ^ 2) •
      (nativeTubeCoveredDerivative K n A hA (nativeTubeCoveredCoefficient K n α 2) x 1 -
      nativeTubeCoveredDerivative K n A hA (nativeTubeCoveredCoefficient K n α 1) x 2 + ‖x.1.2‖⁻¹ • nativeTubeCoveredCoefficient K n α 2 x) := by module
    _ = _ := by rw [nativeTubeRotation_sq, one_smul]

end KnotHolonomy.Dots.Development.SphereIntegration
