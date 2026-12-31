import KnotHolonomy.Dots.Development.GaugeGeometry.NativeCoordinateCurvature
import KnotHolonomy.Dots.Development.ReferenceConnection.Pullback

/-! Exact native pullback identities for genuinely differentiable sections.
These use only the existing canonical tangent form and actual manifold derivative. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Manifold Function
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.ReferenceConnection
namespace KnotHolonomy.Dots.Development.GaugeGeometry
attribute [local instance] LieRing.ofAssociativeRing nativeSU2Module

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  (I : ModelWithCorners ℝ V H) (J : ModelWithCorners ℝ W H')
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace H M] [ChartedSpace H' N]

/-- Genuine native pullback compatibility, with actual differentiability
of both the map and section and no equality on arbitrary section functions. -/
theorem nativeAdjointConnection_pullback_section
    (A : TangentMatrixForm J (M := N)) (hA : ∀ p u, A p u ∈ su2)
    (f : M → N) (σ : N → su2) (p : M) (u : TangentSpace I p)
    (hf : MDifferentiableAt I J f p) (hσ : MDifferentiableAt J 𝓘(ℝ, su2) σ (f p)) :
    nativeAdjointConnection I (manifoldPullback I J A f)
        (fun q v => manifoldPullback_mem_su2 I J A f q v (hA (f q)))
        (fun q => σ (f q)) p u =
      nativeAdjointConnection J A hA σ (f p) (mfderiv I J f p u) := by
  rw [nativeAdjointConnection_apply, nativeAdjointConnection_apply]
  congr 1
  exact congrArg (fun L : TangentSpace I p →L[ℝ] su2 => L u) (mvfderiv_comp p hσ hf)

/-- Coordinate native derivatives are precisely the original native
connection evaluated on the genuine parametrized tangent. -/
theorem coordinateNativeDerivative_pullback_section
    (A : TangentMatrixForm J (M := N)) (hA : ∀ p u, A p u ∈ su2)
    (f : V → N) (σ : N → su2) (p u : V)
    (hf : MDifferentiableAt 𝓘(ℝ, V) J f p)
    (hσ : MDifferentiableAt J 𝓘(ℝ, su2) σ (f p)) :
    coordinateNativeDerivative (coordinatePullback J A f)
        (fun q v => coordinatePullback_mem_su2 J A f q v (hA (f q)))
        (fun q => σ (f q)) p u =
      nativeAdjointConnection J A hA σ (f p)
        (mfderiv 𝓘(ℝ, V) J f p ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm u)) := by
  unfold coordinateNativeDerivative
  rw [nativeAdjointConnection_apply, nativeAdjointConnection_apply]
  congr 1
  · exact congrArg
      (fun L : TangentSpace 𝓘(ℝ, V) p →L[ℝ] su2 => L ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm u))
      (mvfderiv_comp p hσ hf)

end KnotHolonomy.Dots.Development.GaugeGeometry
