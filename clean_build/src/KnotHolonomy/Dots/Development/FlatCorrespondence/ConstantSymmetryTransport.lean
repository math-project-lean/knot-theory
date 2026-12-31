import KnotHolonomy.Dots.Development.FlatCorrespondence.FrameGaugeTransport

/-! A genuine constant full-SU2 coefficient symmetry is preserved by
actual covering transport on every continuous path class. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  (A : TangentMatrixForm 𝓘(ℝ, E) (M := M)) (Q : SU2)
  (hQ : ∀ x v, (Q : Matrix2) * A x v = A x v * (Q : Matrix2))

include hQ in
/-- The actual canonical gauge action fixes the coefficient form when the
full constant gauge genuinely commutes with every coefficient. -/
theorem constantGaugeTransform_eq_of_commute :
    manifoldGaugeTransform 𝓘(ℝ, E) A (fun _ => Q) = A := by
  have hi : (Q : Matrix2) * ((Q⁻¹ : SU2) : Matrix2) = 1 := by
    change ((Q * Q⁻¹ : SU2) : Matrix2) = 1
    simp
  funext x
  apply ContinuousLinearMap.ext
  intro v
  rw [manifoldGaugeTransform_apply, mvfderiv_const, zero_apply, zero_mul, sub_zero,
    hQ x v, mul_assoc, hi, mul_one]

variable {ι : Type*} (C : SimplyConnectedOpenCover M ι) (U : ι → M → SU2)
  (hD : ∀ i x, x ∈ C.baseSet i →
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) (fun y => (U i y : Matrix2)) x)
  (hPDE : ∀ i x, x ∈ C.baseSet i → ∀ v : TangentSpace 𝓘(ℝ, E) x,
    mvfderiv 𝓘(ℝ, E) (fun y => (U i y : Matrix2)) x v = -(A x v * (U i x : Matrix2)))

include hQ in
/-- Every actual full transport matrix preserves the same constant symmetry,
by genuine all-continuous-path gauge covariance. -/
theorem parallelFrameTransport_commute_of_fixedGauge {x y : M}
    (γ : Path.Homotopic.Quotient x y) :
    Commute (parallelFrameTransport C A U hD hPDE γ) Q := by
  have he := parallelFrameTransport_gauge C A U hD hPDE C A U hD hPDE
    (fun _ => Q) mdifferentiable_const (constantGaugeTransform_eq_of_commute A Q hQ) γ
  exact (eq_mul_inv_iff_mul_eq).mp he

end KnotHolonomy.Dots.Development.FlatCorrespondence
