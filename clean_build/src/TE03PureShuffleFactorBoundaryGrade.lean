import TE03PureShuffleTotalMap
import TE03PureShuffleFactorBoundaryExpansion
import TE03PureShuffleFactorBoundarySubsum

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped BigOperators TensorProduct

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass

/-- The literal X input grade, after identifying the common output
bidegree with the intended total degree. -/
theorem shuffleXBoundaryGradeAt (p q n : ℕ) (h : p + q = n) : (p + 1) + q = n + 1 :=
  (shuffleXBoundaryGrade p q).trans (congrArg (fun t : ℕ => t + 1) h)

theorem shuffleYBoundaryGradeAt (p q n : ℕ) (h : p + q = n) : p + (q + 1) = n + 1 :=
  (shuffleYBoundaryGrade p q).trans (congrArg (fun t : ℕ => t + 1) h)

theorem shuffleRawXBoundarySubsum_transport (X Y : TopCat.{0}) {p q n m : ℕ}
    (e : p + q = n + 1) (h : n = m) (a : originalSimplex X p) (b : originalSimplex Y q) :
    (eqToHom (congrArg (chainComplexQ (actualProduct X Y)).X h))
        (∑ u : ShuffleXBoundaryLabel e, shuffleRawBoundaryTerm X Y e a b u.val) =
      ∑ u : ShuffleXBoundaryLabel (e.trans (congrArg (fun t : ℕ => t + 1) h)),
        shuffleRawBoundaryTerm X Y (e.trans (congrArg (fun t : ℕ => t + 1) h)) a b u.val := by
  subst m
  rw [eqToHom_refl]
  rfl

theorem shuffleRawYBoundarySubsum_transport (X Y : TopCat.{0}) {p q n m : ℕ}
    (e : p + q = n + 1) (h : n = m) (a : originalSimplex X p) (b : originalSimplex Y q) :
    (eqToHom (congrArg (chainComplexQ (actualProduct X Y)).X h))
        (∑ u : ShuffleYBoundaryLabel e, shuffleRawBoundaryTerm X Y e a b u.val) =
      ∑ u : ShuffleYBoundaryLabel (e.trans (congrArg (fun t : ℕ => t + 1) h)),
        shuffleRawBoundaryTerm X Y (e.trans (congrArg (fun t : ℕ => t + 1) h)) a b u.val := by
  subst m
  rw [eqToHom_refl]
  rfl

/-- The actual reindexed shuffle after the left tensor boundary is
the literal X class in the common grades, on two original units. -/
theorem shuffleLeftBoundaryAtGrade_units (X Y : TopCat.{0}) {p q n : ℕ}
    (h : p + q = n) (a : originalSimplex X (p + 1)) (b : originalSimplex Y q) :
    shuffleBidegreeAtGrade X Y n (⟨(p, q), h⟩ : Bidegree n)
        (leftTensorBoundary X Y p q (originalUnit X a ⊗ₜ[ℚ] originalUnit Y b)) =
      ∑ u : ShuffleXBoundaryLabel (shuffleXBoundaryGradeAt p q n h),
        shuffleRawBoundaryTerm X Y (shuffleXBoundaryGradeAt p q n h) a b u.val := by
  subst n
  rw [shuffleBidegreeAtGrade_canonical]
  exact (actualShuffleBidegree_leftBoundary_original_units X Y p q a b).trans
    (shuffleXFactorBoundarySubsum X Y a b).symm

/-- The actual reindexed shuffle after the signed right tensor
boundary is the literal Y class in the common grades. -/
theorem shuffleRightBoundaryAtGrade_units (X Y : TopCat.{0}) {p q n : ℕ}
    (h : p + q = n) (a : originalSimplex X p) (b : originalSimplex Y (q + 1)) :
    (-1 : ℤ)^p • shuffleBidegreeAtGrade X Y n (⟨(p, q), h⟩ : Bidegree n)
        (rightTensorBoundary X Y p q (originalUnit X a ⊗ₜ[ℚ] originalUnit Y b)) =
      ∑ u : ShuffleYBoundaryLabel (shuffleYBoundaryGradeAt p q n h),
        shuffleRawBoundaryTerm X Y (shuffleYBoundaryGradeAt p q n h) a b u.val := by
  subst n
  rw [shuffleBidegreeAtGrade_canonical]
  exact (congrArg
    (fun z : (chainComplexQ (actualProduct X Y)).X (p + q) => (-1 : ℤ)^p • z)
    (actualShuffleBidegree_rightBoundary_original_units X Y p q a b)).trans
      (shuffleYFactorBoundarySubsum X Y a b).symm

theorem shuffleRightBoundaryAtGrade_zsmul_units (X Y : TopCat.{0}) {p q n : ℕ}
    (h : p + q = n) (a : originalSimplex X p) (b : originalSimplex Y (q + 1)) :
    shuffleBidegreeAtGrade X Y n (⟨(p, q), h⟩ : Bidegree n)
        ((-1 : ℤ)^p • rightTensorBoundary X Y p q (originalUnit X a ⊗ₜ[ℚ] originalUnit Y b)) =
      ∑ u : ShuffleYBoundaryLabel (shuffleYBoundaryGradeAt p q n h),
        shuffleRawBoundaryTerm X Y (shuffleYBoundaryGradeAt p q n h) a b u.val := by
  change (shuffleBidegreeAtGrade X Y n (⟨(p, q), h⟩ : Bidegree n)).hom
    ((-1 : ℤ)^p • rightTensorBoundary X Y p q (originalUnit X a ⊗ₜ[ℚ] originalUnit Y b)) = _
  rw [map_zsmul]
  exact shuffleRightBoundaryAtGrade_units X Y h a b

#print axioms shuffleRawXBoundarySubsum_transport
#print axioms shuffleRawYBoundarySubsum_transport
#print axioms shuffleLeftBoundaryAtGrade_units
#print axioms shuffleRightBoundaryAtGrade_zsmul_units
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
