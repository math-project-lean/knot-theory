import KnotHolonomy.Dots.Development.FlatCorrespondence.NativeDeckFrameFactor
import KnotHolonomy.Dots.Development.FlatCorrespondence.PullbackFramePeriodValue
import KnotHolonomy.Dots.Development.FlatCorrespondence.PullbackFrameDifferentiable
import KnotHolonomy.Dots.Development.FlatCorrespondence.FamilyPullbackFramePDE

/-! The actual constructed pullback frame solves the original native
parallel equation for the literal tangent pullback of the connection. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Filter Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.ReferenceConnection
open KnotHolonomy.Dots.Development.GaugeGeometry
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {ι S : Type*} (C : SimplyConnectedOpenCover M ι)
  (A : S → TangentMatrixForm 𝓘(ℝ, E) (M := M)) (F : ι → M × S → SU2)
  (hD : ∀ t i x, x ∈ C.baseSet i →
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) (fun y => (F i (y, t) : Matrix2)) x)
  (hPDE : ∀ t i x, x ∈ C.baseSet i → ∀ v : TangentSpace 𝓘(ℝ, E) x,
    mvfderiv 𝓘(ℝ, E) (fun y => (F i (y, t) : Matrix2)) x v = -(A t x v * (F i (x, t) : Matrix2)))
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace W Y] [IsManifold 𝓘(ℝ, W) ∞ Y]
  [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]
  (f : C(Y, M)) {b : M} {a : Y} (η : Path.Homotopic.Quotient b (f a))
  (q : (y : Y) → Path.Homotopic.Quotient a y)

/-- The constructed full pullback frame has its exact right deck action by
original based holonomy. The actual return loop, access whisker and endpoint
cast are retained explicitly, with no inverse/opposite convention inferred. -/
theorem familyPullbackFrame_deck_holonomy (τ : Y → Y)
    (hf : MDifferentiable 𝓘(ℝ, W) 𝓘(ℝ, E) f)
    (hτ : MDifferentiable 𝓘(ℝ, W) 𝓘(ℝ, W) τ)
    (hper : ∀ y, f (τ y) = f y) (t : S) (y : Y) :
    familyPullbackFrame C A F hD hPDE f η q (τ y, t) =
      familyPullbackFrame C A F hD hPDE f η q (y, t) *
        parallelFrameHolonomy C (A t) (fun i x => F i (x, t)) (hD t) (hPDE t) b
          ((η.trans (((q (τ a)).map f).cast rfl (hper a).symm)).trans η.symm) := by
  have he := nativeParallelFrame_deck_rightFactor 𝓘(ℝ, E) (A t) f τ
    (fun y => familyPullbackFrame C A F hD hPDE f η q (y, t)) hf hτ (funext hper)
    (fun y => familyPullbackFrame_mdifferentiableAt C A F hD hPDE 𝓘(ℝ, W) f η q t (hf y))
    (fun y v => familyPullbackFrame_mvfderiv C A F hD hPDE 𝓘(ℝ, W) f η q t (hf y) v) y a
  rw [familyPullbackFrame_periodValue C A F hD hPDE f η q t (τ a) (hper a)] at he
  exact he

end KnotHolonomy.Dots.Development.FlatCorrespondence
