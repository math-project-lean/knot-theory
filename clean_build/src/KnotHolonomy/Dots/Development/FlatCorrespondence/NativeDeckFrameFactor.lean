import KnotHolonomy.Dots.Development.FlatCorrespondence.GlobalParallelFrameRatio
import KnotHolonomy.Dots.Development.FlatCorrespondence.NativeParallelFrameNaturality

/-! Exact full right deck factor of a genuine global parallel frame on a
connected pullback source. Invariance of the pulled connection is derived from
the actual invariant map and native derivative chain rule. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Manifold
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.ReferenceConnection
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [TopologicalSpace H] (J : ModelWithCorners ℝ V H)
  {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
  [ChartedSpace E X] [ChartedSpace H M]
  [IsManifold 𝓘(ℝ, E) ∞ X] [PreconnectedSpace X]
  (A : TangentMatrixForm J (M := M)) (f : X → M) (τ : X → X) (U : X → SU2)
  (hf : MDifferentiable 𝓘(ℝ, E) J f)
  (hτ : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E) τ)
  (hper : f ∘ τ = f)
  (hU : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) (fun x => (U x : Matrix2)))
  (hPDE : ∀ x (v : TangentSpace 𝓘(ℝ, E) x),
    mvfderiv 𝓘(ℝ, E) (fun y => (U y : Matrix2)) x v =
      -(manifoldPullback 𝓘(ℝ, E) J A f x v * (U x : Matrix2)))

include hf hτ hper hU hPDE

/-- The translated frame satisfies the SAME genuine native parallel PDE;
this is derived from the actual map invariance, not an assumed deck certificate. -/
theorem nativeParallelFrame_deck_PDE (x : X) (v : TangentSpace 𝓘(ℝ, E) x) :
    mvfderiv 𝓘(ℝ, E) (fun y => (U (τ y) : Matrix2)) x v =
      -(manifoldPullback 𝓘(ℝ, E) J A f x v * (U (τ x) : Matrix2)) := by
  have he := nativeParallelFrame_comp 𝓘(ℝ, E) 𝓘(ℝ, E)
    (manifoldPullback 𝓘(ℝ, E) J A f) U τ (hU (τ x)) (hτ x) (hPDE (τ x)) v
  rw [nativeMatrixPullback_comp_at 𝓘(ℝ, E) 𝓘(ℝ, E) J A τ f (hτ x) (hf (τ x)), hper] at he
  exact he

/-- The exact full-SU2 deck law is a right factor determined at the chosen
source basepoint. Its identification with based holonomy is separate. -/
theorem nativeParallelFrame_deck_rightFactor (x a : X) :
    U (τ x) = U x * ((U a)⁻¹ * U (τ a)) :=
  globalParallelFrame_rightFactor (manifoldPullback 𝓘(ℝ, E) J A f) (fun y => U (τ y)) U
    (fun y => (hU (τ y)).comp y (hτ y)) hU
    (nativeParallelFrame_deck_PDE J A f τ U hf hτ hper hU hPDE) hPDE x a

end KnotHolonomy.Dots.Development.FlatCorrespondence
