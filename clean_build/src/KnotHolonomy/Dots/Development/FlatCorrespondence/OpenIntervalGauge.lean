import KnotHolonomy.Dots.Development.FlatCorrespondence.OpenIntervalCoefficient
import KnotHolonomy.Dots.Development.GaugeGeometry.ManifoldGauge

/-! The full native gauge convention becomes the literal real-time gauge
coefficient law through the actual inverse inclusion and its derivative. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Manifold Bundle NormedSpace
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable (S : TopologicalSpace.Opens ℝ) (a : S)

/-- Actual real derivative of a native matrix map through the proved open
coordinate inverse, retaining the canonical vector-space tangent conversion. -/
theorem openIntervalLift_deriv (g : S → Matrix2) {t : ℝ} (ht : t ∈ S)
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix2) g (openIntervalLift S a t)) :
    deriv (g ∘ openIntervalLift S a) t =
      mvfderiv 𝓘(ℝ, ℝ) g (openIntervalLift S a t) (openIntervalUnitTangent S a t) := by
  have hc := congrArg
    (fun L : TangentSpace 𝓘(ℝ, ℝ) t →L[ℝ] Matrix2 => L ((fromTangentSpace (𝕜 := ℝ) t).symm 1))
    (mvfderiv_comp t hg ((openIntervalLift_contMDiffAt S a ht).mdifferentiableAt (by simp)))
  rw [mvfderiv_eq_fderiv] at hc
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply, fderiv_apply_one_eq_deriv, openIntervalUnitTangent] using hc

/-- The real coefficient transformation has exactly the fixed full-SU2 sign
and multiplication order; it follows from the existing native gauge action. -/
theorem openIntervalCoefficient_gauge
    (A : TangentMatrixForm 𝓘(ℝ, ℝ) (M := S)) (g : S → SU2)
    {t : ℝ} (ht : t ∈ S)
    (hg : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Matrix2)
      (fun r => (g r : Matrix2)) (openIntervalLift S a t)) :
    openIntervalCoefficient S a (manifoldGaugeTransform 𝓘(ℝ, ℝ) A g) t =
      (g (openIntervalLift S a t) : Matrix2) * openIntervalCoefficient S a A t *
        ((g (openIntervalLift S a t))⁻¹ : SU2) -
      deriv (fun r => (g (openIntervalLift S a r) : Matrix2)) t *
        ((g (openIntervalLift S a t))⁻¹ : SU2) := by
  rw [openIntervalCoefficient, manifoldGaugeTransform_apply]
  rw [show (fun r => (g (openIntervalLift S a r) : Matrix2)) =
    (fun r => (g r : Matrix2)) ∘ openIntervalLift S a from rfl,
    openIntervalLift_deriv S a _ ht hg]
  rfl

end KnotHolonomy.Dots.Development.FlatCorrespondence
