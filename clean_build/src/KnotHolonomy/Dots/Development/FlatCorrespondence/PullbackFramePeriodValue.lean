import KnotHolonomy.Dots.Development.FlatCorrespondence.FamilyPullbackFrameGerm
import KnotHolonomy.Dots.Development.FlatCorrespondence.ComplementMeridianConvention

/-! The full frame ratio at an actual return point is the literal based
holonomy of its projected source path, including all endpoint casts and the
original access whisker. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Manifold Bundle
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {ι S : Type*} (C : SimplyConnectedOpenCover M ι)
  (A : S → TangentMatrixForm 𝓘(ℝ, E) (M := M)) (F : ι → M × S → SU2)
  (hD : ∀ t i x, x ∈ C.baseSet i →
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) (fun y => (F i (y, t) : Matrix2)) x)
  (hPDE : ∀ t i x, x ∈ C.baseSet i → ∀ v : TangentSpace 𝓘(ℝ, E) x,
    mvfderiv 𝓘(ℝ, E) (fun y => (F i (y, t) : Matrix2)) x v = -(A t x v * (F i (x, t) : Matrix2)))
  {Y : Type*} [TopologicalSpace Y] [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]
  (f : C(Y, M)) {b : M} {a : Y} (η : Path.Homotopic.Quotient b (f a))
  (q : (y : Y) → Path.Homotopic.Quotient a y)

/-- The constant full right factor is exactly the based representation value
on the projected return loop. Its order and access conjugation are explicit. -/
theorem familyPullbackFrame_periodValue (t : S) (y : Y) (hy : f y = f a) :
    (familyPullbackFrame C A F hD hPDE f η q (a, t))⁻¹ *
        familyPullbackFrame C A F hD hPDE f η q (y, t) =
      parallelFrameHolonomy C (A t) (fun i x => F i (x, t)) (hD t) (hPDE t) b
        ((η.trans (((q y).map f).cast rfl hy.symm)).trans η.symm) := by
  rw [familyPullbackFrame_base, familyPullbackFrame, mappedReferencePath,
    parallelFrameHolonomy_apply, parallelFrameTransport_trans, parallelFrameTransport_trans,
    parallelFrameTransport_trans, parallelFrameTransport_symm,
    parallelFrameTransport_cast C (A t) (fun i x => F i (x, t)) (hD t) (hPDE t)]

end KnotHolonomy.Dots.Development.FlatCorrespondence
