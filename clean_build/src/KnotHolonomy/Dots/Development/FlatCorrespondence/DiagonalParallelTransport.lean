import KnotHolonomy.Dots.Development.FlatCorrespondence.ConstantSymmetryTransport
import KnotHolonomy.Dots.Development.FlatCorrespondence.BirthGeneratorSymmetry
import KnotHolonomy.Dots.Development.FlatCorrespondence.FamilyPullbackFrameGerm

/-! The actual diagonal axis is preserved by full transport whenever the
original coefficients commute with H. The existing full SU2 representative of
H is reused, so no adjoint-only transport or ODE assumption is introduced. -/
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Manifold ContDiff Matrix Matrix.Norms.Elementwise
open Set Topology Manifold
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.ManifoldConnections
namespace KnotHolonomy.Dots.Development.FlatCorrespondence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {ι : Type*} (C : SimplyConnectedOpenCover M ι)
  (A : TangentMatrixForm 𝓘(ℝ, E) (M := M)) (U : ι → M → SU2)
  (hD : ∀ i x, x ∈ C.baseSet i →
    MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) (fun y => (U i y : Matrix2)) x)
  (hPDE : ∀ i x, x ∈ C.baseSet i → ∀ v : TangentSpace 𝓘(ℝ, E) x,
    mvfderiv 𝓘(ℝ, E) (fun y => (U i y : Matrix2)) x v = -(A x v * (U i x : Matrix2)))

/-- Every actual full transport preserves the literal H matrix when the
original connection has the actual diagonal coefficient symmetry. -/
theorem parallelFrameTransport_commutes_H
    (hH : ∀ x v, A x v * H = H * A x v) {x y : M}
    (γ : Path.Homotopic.Quotient x y) :
    (parallelFrameTransport C A U hD hPDE γ : Matrix2) * H =
      H * (parallelFrameTransport C A U hD hPDE γ : Matrix2) := by
  have hQ : ∀ x v, (birthSignGauge : Matrix2) * A x v = A x v * (birthSignGauge : Matrix2) := by
    intro x v
    rw [birthSignGauge_coe]
    exact (hH x v).symm
  have he := parallelFrameTransport_commute_of_fixedGauge A birthSignGauge hQ C U hD hPDE γ
  simpa only [Submonoid.coe_mul, birthSignGauge_coe] using
    congrArg (fun Q : SU2 => (Q : Matrix2)) he.eq

/-- In particular, the constructed pullback frame itself preserves H when
its source connection has the genuine diagonal coefficient property. -/
theorem familyPullbackFrame_commutes_H
    {S : Type*} (Af : S → TangentMatrixForm 𝓘(ℝ, E) (M := M)) (F : ι → M × S → SU2)
    (hDf : ∀ t i x, x ∈ C.baseSet i →
      MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, Matrix2) (fun y => (F i (y, t) : Matrix2)) x)
    (hPf : ∀ t i x, x ∈ C.baseSet i → ∀ v : TangentSpace 𝓘(ℝ, E) x,
      mvfderiv 𝓘(ℝ, E) (fun y => (F i (y, t) : Matrix2)) x v = -(Af t x v * (F i (x, t) : Matrix2)))
    {Y : Type*} [TopologicalSpace Y] [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y]
    (f : C(Y, M)) {b : M} {a : Y} (η : Path.Homotopic.Quotient b (f a))
    (q : (y : Y) → Path.Homotopic.Quotient a y) (t : S)
    (hH : ∀ x v, Af t x v * H = H * Af t x v) (y : Y) :
    (familyPullbackFrame C Af F hDf hPf f η q (y, t) : Matrix2) * H =
      H * (familyPullbackFrame C Af F hDf hPf f η q (y, t) : Matrix2) :=
  parallelFrameTransport_commutes_H C (Af t) (fun i x => F i (x, t)) (hDf t) (hPf t) hH
    (mappedReferencePath f η q y)

end KnotHolonomy.Dots.Development.FlatCorrespondence
