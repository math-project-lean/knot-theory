import KnotHolonomy.Dots.Development.FlatCorrespondence.DiagonalExponentialCalculus
import KnotHolonomy.Dots.Development.GaugeGeometry.ManifoldGauge

/-! Literal native gauge calculus for the actual full SU2 diagonal exponential.
The sign is derived from the genuine derivative and existing gauge action. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.BoundaryTransport
namespace KnotHolonomy.Dots.Development.FlatCorrespondence
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology

/-- The unchanged full diagonal SU2 matrix commutes with the literal generator. -/
theorem meridianMatrix_mul_H (θ : ℝ) :
    (Family.SU2Characters.meridian θ : Matrix2) * H =
      H * (Family.SU2Characters.meridian θ : Matrix2) := by
  change Family.SU2Characters.meridianMatrix θ * H = H * Family.SU2Characters.meridianMatrix θ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Family.SU2Characters.meridianMatrix, H, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H' : Type*} [TopologicalSpace H'] (I : ModelWithCorners ℝ E H')
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]

/-- Positive exp(Q H) subtracts the genuine native derivative from a diagonal
coefficient, exactly in the existing canonical gauge-transform carrier. -/
theorem manifoldGaugeTransform_diagonal_exponential
    (α : (x : M) → TangentSpace I x →L[ℝ] ℝ) (Q : M → ℝ) {x : M}
    (hQ : MDifferentiableAt I 𝓘(ℝ, ℝ) Q x) (u : TangentSpace I x) :
    manifoldGaugeTransform I (fun y => (α y).smulRight H)
      (fun y => Family.SU2Characters.meridian (Q y)) x u =
        (α x u - mvfderiv I Q x u) • H := by
  have hi : (Family.SU2Characters.meridian (Q x) : Matrix2) *
      ((Family.SU2Characters.meridian (Q x))⁻¹ : SU2) = 1 := by
    change ((Family.SU2Characters.meridian (Q x) *
      (Family.SU2Characters.meridian (Q x))⁻¹ : SU2) : Matrix2) = 1
    simp
  rw [manifoldGaugeTransform_apply, meridianMatrix_mvfderiv I hQ u]
  simp only [ContinuousLinearMap.smulRight_apply, Algebra.mul_smul_comm,
    Algebra.smul_mul_assoc, meridianMatrix_mul_H, mul_assoc, hi, mul_one, sub_smul]

end KnotHolonomy.Dots.Development.FlatCorrespondence
