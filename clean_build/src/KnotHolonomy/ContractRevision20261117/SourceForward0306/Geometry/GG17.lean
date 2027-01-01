import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG13Data
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG15UniqueFrame
import KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold
open scoped Topology ContDiff Manifold Matrix BigOperators Matrix.Norms.Elementwise
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.Analysis.SU2AngularConnection
open KnotHolonomy.Family.SU2Characters
open KnotHolonomy.Dots.Development.SingularAnalysis.CompatibleCover
open KnotHolonomy.Dots.Development.RepresentationDeformation
open KnotHolonomy.ContractRevision20261020.NativeAdjointModelIdentification
private abbrev basisTwo := EuclideanSpace.basisFun (Fin 2) ℂ

/-- Literal original rank-two deck action, not a new character assumption. -/
theorem original_deckUnitaryAction_toLin (nu ell : ℕ) (k : ℤ) (v : SU2Model) :
    deckUnitaryAction nu ell k v =
      Matrix.toLin basisTwo.toBasis basisTwo.toBasis (deckGauge ell (deckCircle nu k) : Matrix2) v := by
  apply basisTwo.toBasis.repr.injective
  ext i
  have h := congrFun (Matrix.repr_toLin basisTwo.toBasis basisTwo.toBasis
    (deckGauge ell (deckCircle nu k) : Matrix2) v) i
  simpa only [basisTwo, OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    deckUnitaryAction, Matrix.mulVec, dotProduct] using h.symm

theorem original_deckCircle_neg (nu : ℕ) (k : ℤ) :
    deckCircle nu (-k) = (deckCircle nu k)⁻¹ := by
  unfold deckCircle
  rw [← Circle.exp_neg]
  congr 1
  push_cast
  ring

theorem original_deckGauge_neg (nu ell : ℕ) (k : ℤ) :
    deckGauge ell (deckCircle nu (-k)) = (deckGauge ell (deckCircle nu k))⁻¹ := by
  rw [original_deckCircle_neg]
  simp [deckGauge]

/-- Preserve the original gauge's inferred group type before matrix coercion. -/
def originalInverseDeckGauge (nu ell : ℕ) (k : ℤ) :=
  (deckGauge ell (deckCircle nu k))⁻¹

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : FramedSU2Bundle.{u} d G) {nu : ℕ} {omega : ℝ} (C : OrbifoldChart E nu omega)

/-- Same actual original isotropy, read as its exact matrix conjugation. -/
theorem original_isotropy_modelMatrix (k : ℤ) (T : AdjointModel) :
    modelMatrix (C.isotropy k T) =
      (deckGauge C.ell (deckCircle nu k) : Matrix2) * modelMatrix T *
        (originalInverseDeckGauge nu C.ell k : Matrix2) := by
  have hop : AdjointFiber.toEnd SU2Model (C.isotropy k T) =
      (Matrix.toLin basisTwo.toBasis basisTwo.toBasis (deckGauge C.ell (deckCircle nu k) : Matrix2)).toContinuousLinearMap.comp
        ((AdjointFiber.toEnd SU2Model T).comp
          (Matrix.toLin basisTwo.toBasis basisTwo.toBasis
            (deckGauge C.ell (deckCircle nu (-k)) : Matrix2)).toContinuousLinearMap) := by
    ext v
    rw [C.isotropy_actual, original_deckUnitaryAction_toLin,
      original_deckUnitaryAction_toLin]
    rfl
  change modelMatrix (C.isotropy k T) =
    (deckGauge C.ell (deckCircle nu k) : Matrix2) * modelMatrix T *
      (originalInverseDeckGauge nu C.ell k : Matrix2)
  rw [modelMatrix_eq_operatorMatrix, operatorMatrix, hop]
  change LinearMap.toMatrix basisTwo.toBasis basisTwo.toBasis
    ((Matrix.toLin basisTwo.toBasis basisTwo.toBasis (deckGauge C.ell (deckCircle nu k) : Matrix2)).comp
      ((AdjointFiber.toEnd SU2Model T).toLinearMap.comp
        (Matrix.toLin basisTwo.toBasis basisTwo.toBasis (deckGauge C.ell (deckCircle nu (-k)) : Matrix2)))) = _
  rw [LinearMap.toMatrix_comp basisTwo.toBasis basisTwo.toBasis basisTwo.toBasis,
    LinearMap.toMatrix_comp basisTwo.toBasis basisTwo.toBasis basisTwo.toBasis,
    LinearMap.toMatrix_toLin, LinearMap.toMatrix_toLin]
  have hmatrix : LinearMap.toMatrix basisTwo.toBasis basisTwo.toBasis
      (AdjointFiber.toEnd SU2Model T).toLinearMap = modelMatrix T :=
    (modelMatrix_eq_operatorMatrix T).symm
  rw [original_deckGauge_neg, hmatrix]
  exact (mul_assoc _ _ _).symm

/-- The inverse killing gauge fixes the meridian sign before any frame or
holonomy output has been introduced. The cover integrality is original C data. -/
theorem original_deckGauge_generator :
    deckGauge C.ell (deckCircle nu 1) =
      meridian (-(2 * Real.pi * omega)) := by
  unfold deckGauge deckCircle
  simp only [Int.cast_one, mul_one]
  change circleDiagonal ((Circle.exp (2 * Real.pi / (nu : ℝ)) ^ C.ell)⁻¹) = _
  rw [← Circle.exp_natCast_mul, ← Circle.exp_neg, circleDiagonal_exp]
  congr 1
  have hn : (nu : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt C.positive_order)
  rw [← C.original_cover_integrality]
  field_simp [hn]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17.original_isotropy_modelMatrix
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG17.original_deckGauge_generator
