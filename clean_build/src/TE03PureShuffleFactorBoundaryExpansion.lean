import TE03PureShuffleTensor
import TE03PureAWOutputBoundary

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped Simplicial BigOperators TensorProduct

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass

/-- Shuffle after the actual left tensor differential, on two original
unit simplices. This is the literal finite sum of left-factor faces. -/
theorem actualShuffleBidegree_leftBoundary_original_units (X Y : TopCat.{0})
    (p q : ℕ) (a : originalSimplex X (p+1)) (b : originalSimplex Y q) :
    actualShuffleBidegree X Y p q
        (leftTensorBoundary X Y p q (originalUnit X a ⊗ₜ[ℚ] originalUnit Y b)) =
      ∑ i : Fin (p+2), ((-1:ℤ)^i.val) •
        shuffleAtUnits X Y (selectedSimplex X a (SimplexCategory.δ i)) b := by
  change actualShuffleBidegree X Y p q
      (TensorProduct.map ((chainComplexQ X).d (p+1) p).hom LinearMap.id
        (originalUnit X a ⊗ₜ[ℚ] originalUnit Y b)) = _
  simp only [TensorProduct.map_tmul, LinearMap.id_apply]
  let F : (chainComplexQ X).X p →ₗ[ℚ] shuffleTarget X Y p q :=
    (actualShuffleBidegree X Y p q).hom.comp
      ((TensorProduct.mk ℚ ((chainComplexQ X).X p) ((chainComplexQ Y).X q)).flip
        (originalUnit Y b))
  change F ((chainComplexQ X).d (p+1) p (originalUnit X a)) = _
  rw [originalUnitBoundary X p a, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  exact congrArg (fun z : shuffleTarget X Y p q => ((-1:ℤ)^i.val) • z)
    (actualShuffleBidegree_original_units X Y p q
      (selectedSimplex X a (SimplexCategory.δ i)) b)

/-- Shuffle after the actual unsigned right tensor differential, on
two original unit simplices. The global factor (-1)^p belongs to
totalization and is not inserted here. -/
theorem actualShuffleBidegree_rightBoundary_original_units (X Y : TopCat.{0})
    (p q : ℕ) (a : originalSimplex X p) (b : originalSimplex Y (q+1)) :
    actualShuffleBidegree X Y p q
        (rightTensorBoundary X Y p q (originalUnit X a ⊗ₜ[ℚ] originalUnit Y b)) =
      ∑ i : Fin (q+2), ((-1:ℤ)^i.val) •
        shuffleAtUnits X Y a (selectedSimplex Y b (SimplexCategory.δ i)) := by
  change actualShuffleBidegree X Y p q
      (TensorProduct.map LinearMap.id ((chainComplexQ Y).d (q+1) q).hom
        (originalUnit X a ⊗ₜ[ℚ] originalUnit Y b)) = _
  simp only [TensorProduct.map_tmul, LinearMap.id_apply]
  let F : (chainComplexQ Y).X q →ₗ[ℚ] shuffleTarget X Y p q :=
    (actualShuffleBidegree X Y p q).hom.comp
      (TensorProduct.mk ℚ ((chainComplexQ X).X p) ((chainComplexQ Y).X q)
        (originalUnit X a))
  change F ((chainComplexQ Y).d (q+1) q (originalUnit Y b)) = _
  rw [originalUnitBoundary Y q b, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  exact congrArg (fun z : shuffleTarget X Y p q => ((-1:ℤ)^i.val) • z)
    (actualShuffleBidegree_original_units X Y p q
      a (selectedSimplex Y b (SimplexCategory.δ i)))

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
