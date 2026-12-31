import KnotHolonomy.Dots.Development.SphereIntegration.ConeSmoothDivergence
import KnotHolonomy.Dots.Development.GaugeGeometry.NativeHilbertConnection

/-! The actual smooth native spatial block with sign (div a, -D0 phi + star D1 a).
Ordinary cone-volume divergence is separate from weighted adjoints and domains. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Metric Module Manifold Bundle
open scoped Matrix Manifold ContDiff Matrix.Norms.Elementwise

namespace KnotHolonomy.Dots.Development.SphereIntegration
open KnotHolonomy.Geometry KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.SingularAnalysis KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def coneSmoothExtendedHessian (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (cov : CovariantDerivative (𝓡 3) V (Bundle.Trivial (Complement K) V))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) :
    (ConeSmoothSection K V × ConeSmoothOneForm K V) →ₗ[ℝ]
      (ConeSmoothSection K V × ConeSmoothOneForm K V) :=
  ((coneSmoothCoordinateDivergence K hnu z₀ cov hcov).comp (LinearMap.snd ℝ _ _)).prod
    (-(nativeSmoothD0 cov hcov).comp (LinearMap.fst ℝ _ _) +
      (nativeSmoothHodgeD1 K hnu z₀ cov hcov).comp (LinearMap.snd ℝ _ _))

theorem coneSmoothExtendedHessian_apply (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (cov : CovariantDerivative (𝓡 3) V (Bundle.Trivial (Complement K) V))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    (u : ConeSmoothSection K V × ConeSmoothOneForm K V) :
    coneSmoothExtendedHessian K hnu z₀ cov hcov u =
      (coneSmoothCoordinateDivergence K hnu z₀ cov hcov u.2,
        -nativeSmoothD0 cov hcov u.1 + nativeSmoothHodgeD1 K hnu z₀ cov hcov u.2) := rfl

/-- Exact gauge-only block, for actual smooth sections. -/
theorem coneSmoothExtendedHessian_gauge (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (cov : CovariantDerivative (𝓡 3) V (Bundle.Trivial (Complement K) V))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivative cov ∞) (σ : ConeSmoothSection K V) :
    coneSmoothExtendedHessian K hnu z₀ cov hcov (σ, 0) = (0, -nativeSmoothD0 cov hcov σ) := by
  rw [coneSmoothExtendedHessian_apply]
  simp

/-- The concrete actual A-dependent smooth block in the existing tagged physical coefficient carrier. -/
def nativeConeExtendedHessian (K : Representative) {nu : ℝ} (hnu : nu ≠ 0) (z₀ : Circle)
    (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2)) :
    (ConeSmoothSection K HilbertSU2 × ConeSmoothOneForm K HilbertSU2) →ₗ[ℝ]
      (ConeSmoothSection K HilbertSU2 × ConeSmoothOneForm K HilbertSU2) :=
  coneSmoothExtendedHessian K hnu z₀ (hilbertNativeAdjointConnection (𝓡 3) A hA)
    (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg)

theorem nativeConeExtendedHessian_gauge (K : Representative) {nu : ℝ} (hnu : nu ≠ 0)
    (z₀ : Circle) (A : TangentMatrixForm (𝓡 3) (M := Complement K)) (hA : ∀ p u, A p u ∈ su2)
    (hreg : ContMDiff (𝓡 3).tangent 𝓘(ℝ, Matrix2) ∞
      (fun z : TangentBundle (𝓡 3) (Complement K) => A z.proj z.2))
    (σ : ConeSmoothSection K HilbertSU2) :
    nativeConeExtendedHessian K hnu z₀ A hA hreg (σ, 0) =
      (0, -nativeSmoothD0 (hilbertNativeAdjointConnection (𝓡 3) A hA)
        (hilbertNativeAdjointConnection_contMDiff (𝓡 3) A hA hreg) σ) :=
  coneSmoothExtendedHessian_gauge K hnu z₀ _ _ σ

end KnotHolonomy.Dots.Development.SphereIntegration
