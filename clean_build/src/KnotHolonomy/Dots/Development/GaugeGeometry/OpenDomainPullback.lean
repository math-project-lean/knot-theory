import KnotHolonomy.Dots.Development.GaugeGeometry.OpenDomainNativeFrame

/-! Exact identification of an open-domain coordinate form with the literal
manifold pullback of the original form. The actual inclusion and parametrization
derivatives are composed by the chain rule, with local hypotheses retained. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Manifold NormedSpace TopologicalSpace
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.ReferenceConnection
namespace KnotHolonomy.Dots.Development.GaugeGeometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ F H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The constructed open-domain coefficient is literally the original
canonical manifold pullback along the actual restricted parametrization. -/
theorem openDomainForm_coordinatePullback (S : Opens E)
    (A : TangentMatrixForm I (M := M)) (f : E → M)
    (hf : ∀ x ∈ S, MDifferentiableAt 𝓘(ℝ, E) I f x) :
    openDomainForm S (coordinatePullback I A f) =
      manifoldPullback 𝓘(ℝ, E) I A (fun x : S => f (x : E)) := by
  funext x
  apply ContinuousLinearMap.ext
  intro v
  simp only [openDomainForm_apply, coordinatePullback_apply, manifoldPullback_apply]
  simp only [ContinuousLinearEquiv.symm_apply_apply]
  have hc := mfderiv_comp x (hf x x.property)
    ((contMDiff_subtype_val (I := 𝓘(ℝ, E)) (n := ∞)).mdifferentiable (by simp) x)
  exact (congrArg (fun L => A (f x) (L v)) hc).symm

end KnotHolonomy.Dots.Development.GaugeGeometry
