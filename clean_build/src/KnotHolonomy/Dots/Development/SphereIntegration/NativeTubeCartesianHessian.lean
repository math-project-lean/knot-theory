import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeCartesianNormalRows
import KnotHolonomy.Dots.Development.SphereIntegration.NativeTubeCoveredPolarRows

/-! Exact actual covered 0+1 spatial block in the true-speed Cartesian normal frame. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Module Manifold Bundle
open scoped Manifold ContDiff Matrix.Norms.Elementwise
namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace

/-- The literal native gauge row is the ordinary Cartesian covariant divergence on the cover. -/
theorem nativeConeExtendedHessian_cartesian_gauge_row (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (z₀ : Circle) (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (σ : ConeSmoothSection K HilbertSU2) (α : ConeSmoothOneForm K HilbertSU2)
    (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ < innerRadius K) :
    (nativeConeExtendedHessian K (by exact_mod_cast hn : (n : ℝ) ≠ 0) z₀ A hA hreg (σ, α)).1
      (nativeTubeCoveredParam K n x) =
      nativeTubeCoveredCartesianDerivative K n A hA (nativeTubeCoveredCartesianCoefficient K n α 0) x 0 +
      nativeTubeCoveredCartesianDerivative K n A hA (nativeTubeCoveredCartesianCoefficient K n α 1) x 1 +
      nativeTubeCoveredCartesianDerivative K n A hA (nativeTubeCoveredCartesianCoefficient K n α 2) x 2 := by
  have he := nativeTubeCartesian_divergence_conversion K hn A hA α x
  rw [nativeConeExtendedHessian_covered_gauge_row K hn z₀ A hA hreg σ α x hx]
  change _ = nativeTubeCoveredDerivative K n A hA (nativeTubeCoveredCoefficient K n α 0) x 0 +
    nativeTubeCoveredCartesianDerivative K n A hA (nativeTubeCoveredCartesianCoefficient K n α 1) x 1 +
    nativeTubeCoveredCartesianDerivative K n A hA (nativeTubeCoveredCartesianCoefficient K n α 2) x 2
  conv_rhs => rw [add_assoc]
  rw [he]
  abel

/-- The actual longitude row has the positive Cartesian normal exterior derivative. -/
theorem nativeConeExtendedHessian_cartesian_longitude_row (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (z₀ : Circle) (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (σ : ConeSmoothSection K HilbertSU2) (α : ConeSmoothOneForm K HilbertSU2)
    (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ < innerRadius K) :
    nativeTubeCoveredCartesianCoefficient K n
      (nativeConeExtendedHessian K (by exact_mod_cast hn : (n : ℝ) ≠ 0) z₀ A hA hreg (σ, α)).2 0 x =
      -nativeTubeCoveredCartesianDerivative K n A hA (σ ∘ nativeTubeCoveredParam K n) x 0 +
      (nativeTubeCoveredCartesianDerivative K n A hA (nativeTubeCoveredCartesianCoefficient K n α 2) x 1 -
        nativeTubeCoveredCartesianDerivative K n A hA (nativeTubeCoveredCartesianCoefficient K n α 1) x 2) := by
  rw [nativeTubeCoveredCartesianCoefficient_zero,
    nativeConeExtendedHessian_covered_longitude_row K hn z₀ A hA hreg σ α x hx,
    nativeTubeCoveredCartesianDerivative_zero, nativeTubeCartesian_exterior_conversion K hn A hA α x]

/-- First actual Cartesian normal row, retaining the actual covered original connection. -/
theorem nativeConeExtendedHessian_cartesian_one_row (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (z₀ : Circle) (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (σ : ConeSmoothSection K HilbertSU2) (α : ConeSmoothOneForm K HilbertSU2)
    (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ < innerRadius K) :
    nativeTubeCoveredCartesianCoefficient K n
      (nativeConeExtendedHessian K (by exact_mod_cast hn : (n : ℝ) ≠ 0) z₀ A hA hreg (σ, α)).2 1 x =
      -nativeTubeCoveredCartesianDerivative K n A hA (σ ∘ nativeTubeCoveredParam K n) x 1 +
      (nativeTubeCoveredCartesianDerivative K n A hA (nativeTubeCoveredCartesianCoefficient K n α 0) x 2 -
        nativeTubeCoveredCartesianDerivative K n A hA (nativeTubeCoveredCartesianCoefficient K n α 2) x 0) := by
  rw [show nativeTubeCoveredCartesianCoefficient K n α 0 = nativeTubeCoveredCoefficient K n α 0 from rfl]
  rw [nativeTubeCoveredCartesianCoefficient_one,
    nativeConeExtendedHessian_covered_radial_row K hn z₀ A hA hreg σ α x hx,
    nativeConeExtendedHessian_covered_angular_row K hn z₀ A hA hreg σ α x hx,
    nativeTubeCoveredCartesianDerivative_one, nativeTubeCoveredCartesianDerivative_two,
    nativeTubeCoveredCartesianDerivative_zero, nativeTubeCoveredDerivative_cartesian_two K hn A hA α x 0]
  simp only [nativeTubeRotation_longitude, zero_smul, add_zero]
  module

/-- Second Cartesian normal row, in the same positive spatial orientation. -/
theorem nativeConeExtendedHessian_cartesian_two_row (K : Representative) {n : ℕ} (hn : n ≠ 0)
    (z₀ : Circle) (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (σ : ConeSmoothSection K HilbertSU2) (α : ConeSmoothOneForm K HilbertSU2)
    (x : nativeTubeSourceOpen K) (hx : ‖x.1.2‖ < innerRadius K) :
    nativeTubeCoveredCartesianCoefficient K n
      (nativeConeExtendedHessian K (by exact_mod_cast hn : (n : ℝ) ≠ 0) z₀ A hA hreg (σ, α)).2 2 x =
      -nativeTubeCoveredCartesianDerivative K n A hA (σ ∘ nativeTubeCoveredParam K n) x 2 +
      (nativeTubeCoveredCartesianDerivative K n A hA (nativeTubeCoveredCartesianCoefficient K n α 1) x 0 -
        nativeTubeCoveredCartesianDerivative K n A hA (nativeTubeCoveredCartesianCoefficient K n α 0) x 1) := by
  rw [show nativeTubeCoveredCartesianCoefficient K n α 0 = nativeTubeCoveredCoefficient K n α 0 from rfl]
  rw [nativeTubeCoveredCartesianCoefficient_two,
    nativeConeExtendedHessian_covered_radial_row K hn z₀ A hA hreg σ α x hx,
    nativeConeExtendedHessian_covered_angular_row K hn z₀ A hA hreg σ α x hx,
    nativeTubeCoveredCartesianDerivative_two, nativeTubeCoveredCartesianDerivative_zero,
    nativeTubeCoveredCartesianDerivative_one, nativeTubeCoveredDerivative_cartesian_one K hn A hA α x 0]
  simp only [nativeTubeRotation_longitude, zero_smul, add_zero, sub_zero]
  module

end KnotHolonomy.Dots.Development.SphereIntegration
