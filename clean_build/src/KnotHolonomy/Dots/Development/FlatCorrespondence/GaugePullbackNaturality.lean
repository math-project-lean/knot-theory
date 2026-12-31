import KnotHolonomy.Dots.Development.GaugeGeometry.ManifoldGauge

/-! Actual native pullback commutes with the existing full SU2 gauge action. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Manifold
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.ReferenceConnection
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F H')
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace H M] [ChartedSpace H' N]

/-- Exact pointwise naturality uses the genuine derivative of the composite
matrix gauge, with both map and gauge differentiability retained. -/
theorem manifoldGaugeTransform_pullback (A : TangentMatrixForm J (M := N))
    (g : N → SU2) (f : M → N) {x : M}
    (hg : MDifferentiableAt J 𝓘(ℝ, Matrix2) (fun y => (g y : Matrix2)) (f x))
    (hf : MDifferentiableAt I J f x) (u : TangentSpace I x) :
    manifoldPullback I J (manifoldGaugeTransform J A g) f x u =
      manifoldGaugeTransform I (manifoldPullback I J A f) (g ∘ f) x u := by
  simp only [manifoldPullback_apply, manifoldGaugeTransform_apply, Function.comp_apply]
  rw [show (fun y => (g (f y) : Matrix2)) = (fun y => (g y : Matrix2)) ∘ f from rfl,
    mvfderiv_comp x hg hf]
  rfl

end KnotHolonomy.Dots.Development.FlatCorrespondence
