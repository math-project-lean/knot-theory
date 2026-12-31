import KnotHolonomy.Dots.Development.ReferenceConnection.Pullback
import KnotHolonomy.Dots.Development.GaugeGeometry.ManifoldMatrixCalculus

/-! Genuine native chain-rule naturality for full parallel matrix frames
and the existing canonical tangent pullback. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Manifold
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.ReferenceConnection
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {H H' H'' : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F H') (L : ModelWithCorners ℝ G H'')
  {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [ChartedSpace H X] [ChartedSpace H' Y] [ChartedSpace H'' Z]

/-- Actual composition of canonical tangent pullbacks at a genuinely
differentiable point. Both derivatives in the formula are the native ones. -/
theorem nativeMatrixPullback_comp_at (A : TangentMatrixForm L (M := Z))
    (f : X → Y) (g : Y → Z) {x : X}
    (hf : MDifferentiableAt I J f x) (hg : MDifferentiableAt J L g (f x)) :
    manifoldPullback I J (manifoldPullback J L A g) f x =
      manifoldPullback I L A (g ∘ f) x := by
  apply ContinuousLinearMap.ext
  intro v
  simp only [manifoldPullback_apply, mfderiv_comp x hg hf, ContinuousLinearMap.comp_apply]
  rfl

/-- The actual full matrix parallel equation pulls back through a genuine
native differentiable map, with the fixed minus sign. -/
theorem nativeParallelFrame_comp (A : TangentMatrixForm J (M := Y))
    (U : Y → SU2) (f : X → Y) {x : X}
    (hU : MDifferentiableAt J 𝓘(ℝ, Matrix2) (fun y => (U y : Matrix2)) (f x))
    (hf : MDifferentiableAt I J f x)
    (hPDE : ∀ v : TangentSpace J (f x),
      mvfderiv J (fun y => (U y : Matrix2)) (f x) v = -(A (f x) v * (U (f x) : Matrix2)))
    (v : TangentSpace I x) :
    mvfderiv I (fun y => (U (f y) : Matrix2)) x v =
      -(manifoldPullback I J A f x v * (U (f x) : Matrix2)) := by
  have he := congrArg (fun T : TangentSpace I x →L[ℝ] Matrix2 => T v) (mvfderiv_comp x hU hf)
  exact he.trans (hPDE (mfderiv I J f x v))

end KnotHolonomy.Dots.Development.FlatCorrespondence
