import KnotHolonomy.Dots.Development.FlatCorrespondence.CompatibleFrameHolonomy

/-! Exact full transport of compatible original frames on every actual
endpoint-relative continuous path class, using the proved representation-cover
monodromy. No smooth-path approximation or pathwise ODE existence is invoked. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [LocallyPathConnectedSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {ι : Type*} {b : M} (C : SimplyConnectedOpenCover M ι)
  (p : (x : M) → Path.Homotopic.Quotient b x) (ρ : FundamentalGroup M b →* SU2)
  (A : TangentMatrixForm 𝓘(ℝ, E) (M := M)) (F : ι → M → SU2)
  (hD : ∀ i x, x ∈ C.baseSet i →
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) (fun y => (F i y : Matrix2)) x)
  (hPDE : ∀ i x, x ∈ C.baseSet i → ∀ v : TangentSpace 𝓘(ℝ, E) x,
    mvfderiv 𝓘(ℝ, E) (fun y => (F i y : Matrix2)) x v = -(A x v * (F i x : Matrix2)))
  (hF : ∀ i j x, F j x * representationTransition C p ρ i j x = F i x)

include hF in
/-- Exact endpoint-relative full transport, with terminal frame on the left
and inverse initial frame on the right, for the existing chronological law. -/
theorem compatibleFrame_transport {x y : M} (γ : Path.Homotopic.Quotient x y) :
    parallelFrameTransport C A F hD hPDE γ =
      F (C.indexAt y) y * representationTransport ρ (bundlePathFrame C p) γ *
        (F (C.indexAt x) x)⁻¹ := by
  rw [parallelFrameTransport, compatibleFrame_cover_eq C p ρ A F hD hPDE hF,
    representationFrameMonodromy, mul_assoc]

end KnotHolonomy.Dots.Development.FlatCorrespondence
