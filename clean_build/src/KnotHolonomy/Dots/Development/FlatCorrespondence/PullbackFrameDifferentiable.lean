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

/-- Genuine differentiability of the constructed transported frame follows
from its actual local frame germ and differentiability of the source map. -/
theorem familyPullbackFrame_mdifferentiableAt (t : S) {y : Y}
    (hf : MDifferentiableAt L 𝓘(ℝ, E) f y) :
    MDifferentiableAt L 𝓘(ℝ, Matrix2)
      (fun z => (familyPullbackFrame C A F hD hPDE f η q (z, t) : Matrix2)) y := by
  let i := C.indexAt (f y)
  have hi : f y ∈ C.baseSet i := C.mem_baseSet_at _
  let c : SU2 := (F i (f y, t))⁻¹ * familyPullbackFrame C A F hD hPDE f η q (y, t)
  have hcomp : MDifferentiableAt L 𝓘(ℝ, Matrix2) (fun z => (F i (f z, t) : Matrix2)) y :=
    (hD t i (f y) hi).comp (f := f) y hf
  have hm := matrix_mdifferentiableAt_mul L hcomp (mdifferentiableAt_const (c := (c : Matrix2)))
  apply hm.congr_of_eventuallyEq
  filter_upwards [familyPullbackFrame_uniform_local_germ C A F hD hPDE f η q i hi] with z hz
  exact congrArg (fun U : SU2 => (U : Matrix2)) (hz t)

end KnotHolonomy.Dots.Development.FlatCorrespondence
