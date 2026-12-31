import KnotHolonomy.Dots.Development.FlatCorrespondence.FamilyPullbackFrameGerm
import KnotHolonomy.Dots.Development.ReferenceConnection.Pullback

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
  {H' : Type*} [TopologicalSpace H'] (L : ModelWithCorners ℝ W H') [L.Boundaryless]
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H' Y]
  [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]
  (f : C(Y, M)) {b : M} {a : Y} (η : Path.Homotopic.Quotient b (f a))
  (q : (y : Y) → Path.Homotopic.Quotient a y)

/-- The actual native pullback PDE follows from the uniform local frame
identity and genuine chain/product rules on the unchanged tangent spaces. -/
theorem familyPullbackFrame_mvfderiv (t : S) {y : Y}
    (hf : MDifferentiableAt L 𝓘(ℝ, E) f y) (v : TangentSpace L y) :
    mvfderiv L (fun z => (familyPullbackFrame C A F hD hPDE f η q (z, t) : Matrix2)) y v =
      -(manifoldPullback L 𝓘(ℝ, E) (A t) f y v *
        (familyPullbackFrame C A F hD hPDE f η q (y, t) : Matrix2)) := by
  let i := C.indexAt (f y)
  have hi : f y ∈ C.baseSet i := C.mem_baseSet_at _
  let c : SU2 := (F i (f y, t))⁻¹ * familyPullbackFrame C A F hD hPDE f η q (y, t)
  have hg : (fun z => (familyPullbackFrame C A F hD hPDE f η q (z, t) : Matrix2)) =ᶠ[𝓝 y]
      (fun z => (F i (f z, t) : Matrix2) * (c : Matrix2)) := by
    filter_upwards [familyPullbackFrame_uniform_local_germ C A F hD hPDE f η q i hi] with z hz
    exact congrArg (fun U : SU2 => (U : Matrix2)) (hz t)
  have hval : (F i (f y, t) : Matrix2) * (c : Matrix2) =
      (familyPullbackFrame C A F hD hPDE f η q (y, t) : Matrix2) :=
    congrArg (fun U : SU2 => (U : Matrix2)) (mul_inv_cancel_left (F i (f y, t)) _)
  have hd : mvfderiv L (fun z => (F i (f z, t) : Matrix2)) y v =
      mvfderiv 𝓘(ℝ, E) (fun z => (F i (z, t) : Matrix2)) (f y)
        (mfderiv L 𝓘(ℝ, E) f y v) :=
    congrArg (fun T : TangentSpace L y →L[ℝ] Matrix2 => T v)
      (mvfderiv_comp y (hD t i (f y) hi) hf)
  rw [mvfderiv_eq_of_eventuallyEq L hg,
    matrix_mvfderiv_mul_apply L (f := fun z : Y => (F i (f z, t) : Matrix2))
      (h := fun _ : Y => (c : Matrix2)) v ((hD t i (f y) hi).comp y hf) mdifferentiableAt_const,
    mvfderiv_const, zero_apply, mul_zero, add_zero, hd, hPDE t i (f y) hi,
    neg_mul, mul_assoc, hval]
  rfl

end KnotHolonomy.Dots.Development.FlatCorrespondence
