import TE03PureAWBoundaryCommon
import Mathlib.LinearAlgebra.TensorProduct.Map

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped Simplicial BigOperators TensorProduct

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass

/-- The unsigned left part of the tensor differential, with the actual
original rational singular differential on the left factor. -/
def leftTensorBoundary (X Y : TopCat.{0}) (p q : ℕ) :
    awTarget X Y (p+1) q ⟶ awTarget X Y p q :=
  ModuleCat.ofHom (TensorProduct.map ((chainComplexQ X).d (p+1) p).hom LinearMap.id)

/-- The unsigned right part of the tensor differential. The global
Koszul factor belongs to the total differential, not to this map. -/
def rightTensorBoundary (X Y : TopCat.{0}) (p q : ℕ) :
    awTarget X Y p (q+1) ⟶ awTarget X Y p q :=
  ModuleCat.ofHom (TensorProduct.map LinearMap.id ((chainComplexQ Y).d (q+1) q).hom)

private theorem bidegreeFromAtUnit (X Y : TopCat.{0}) {p q n : ℕ}
    (a : ⦋p⦌ ⟶ ⦋n⦌) (b : ⦋q⦌ ⟶ ⦋n⦌)
    (s : originalSimplex (actualProduct X Y) n) :
    awBidegreeFrom X Y a b (originalUnit (actualProduct X Y) s) =
      productFaceTensor X Y s a b := by
  have h := awBidegreeFrom_on_generator X Y a b s
  have atOne := congrArg
    (fun f : rationalCoefficient ⟶ awTarget X Y p q => f (ULift.up (1:ℚ))) h
  exact atOne.trans (fromCoefficient_one _)

/-- Expand the left component on one genuine product simplex, reusing
the actual original differential on the selected projected simplex. -/
theorem leftBoundaryAtUnit (X Y : TopCat.{0}) (p q : ℕ)
    (s : originalSimplex (actualProduct X Y) (p+q+1)) :
    leftTensorBoundary X Y p q
        (awBidegreeFrom X Y (raisedFront p q) (raisedBack p q)
          (originalUnit (actualProduct X Y) s)) =
      ∑ i : Fin (p+2), ((-1:ℤ)^i.val) •
        productFaceTensor X Y s
          (SimplexCategory.δ i ≫ raisedFront p q) (raisedBack p q) := by
  rw [bidegreeFromAtUnit]
  let sx : originalSimplex X (p+q+1) :=
    (TopCat.toSSet.map (actualProductFst X Y)).app (Opposite.op ⦋p+q+1⦌) s
  let sy : originalSimplex Y (p+q+1) :=
    (TopCat.toSSet.map (actualProductSnd X Y)).app (Opposite.op ⦋p+q+1⦌) s
  let v : (chainComplexQ Y).X q := originalFaceGenerator Y sy (raisedBack p q)
  change TensorProduct.map ((chainComplexQ X).d (p+1) p).hom LinearMap.id
    (originalUnit X (selectedSimplex X sx (raisedFront p q)) ⊗ₜ[ℚ] v) = _
  simp only [TensorProduct.map_tmul, LinearMap.id_apply]
  rw [originalUnitBoundary X p (selectedSimplex X sx (raisedFront p q))]
  change ((TensorProduct.mk ℚ ((chainComplexQ X).X p) ((chainComplexQ Y).X q)).flip v)
    (∑ i : Fin (p+2), ((-1:ℤ)^i.val) •
      originalUnit X
        (selectedSimplex X (selectedSimplex X sx (raisedFront p q)) (SimplexCategory.δ i))) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  change ((-1:ℤ)^i.val) •
      (originalFaceGenerator X (selectedSimplex X sx (raisedFront p q)) (SimplexCategory.δ i)
        ⊗ₜ[ℚ] v) =
    ((-1:ℤ)^i.val) •
      (originalFaceGenerator X sx (SimplexCategory.δ i ≫ raisedFront p q) ⊗ₜ[ℚ] v)
  rw [originalFaceGenerator_select]

/-- Expand the right component on one genuine product simplex, before
multiplication by the Koszul sign determined by its left degree. -/
theorem rightBoundaryAtUnit (X Y : TopCat.{0}) (p q : ℕ)
    (s : originalSimplex (actualProduct X Y) (p+q+1)) :
    rightTensorBoundary X Y p q
        (awBidegreeFrom X Y (awFront p (q+1)) (awBack p (q+1))
          (originalUnit (actualProduct X Y) s)) =
      ∑ i : Fin (q+2), ((-1:ℤ)^i.val) •
        productFaceTensor X Y s
          (awFront p (q+1)) (SimplexCategory.δ i ≫ awBack p (q+1)) := by
  rw [bidegreeFromAtUnit]
  let sx : originalSimplex X (p+q+1) :=
    (TopCat.toSSet.map (actualProductFst X Y)).app (Opposite.op ⦋p+q+1⦌) s
  let sy : originalSimplex Y (p+q+1) :=
    (TopCat.toSSet.map (actualProductSnd X Y)).app (Opposite.op ⦋p+q+1⦌) s
  let u : (chainComplexQ X).X p := originalFaceGenerator X sx (awFront p (q+1))
  change TensorProduct.map LinearMap.id ((chainComplexQ Y).d (q+1) q).hom
    (u ⊗ₜ[ℚ] originalUnit Y (selectedSimplex Y sy (awBack p (q+1)))) = _
  simp only [TensorProduct.map_tmul, LinearMap.id_apply]
  rw [originalUnitBoundary Y q (selectedSimplex Y sy (awBack p (q+1)))]
  change (TensorProduct.mk ℚ ((chainComplexQ X).X p) ((chainComplexQ Y).X q) u)
    (∑ i : Fin (q+2), ((-1:ℤ)^i.val) •
      originalUnit Y
        (selectedSimplex Y (selectedSimplex Y sy (awBack p (q+1))) (SimplexCategory.δ i))) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  change ((-1:ℤ)^i.val) •
      (u ⊗ₜ[ℚ]
        originalFaceGenerator Y (selectedSimplex Y sy (awBack p (q+1))) (SimplexCategory.δ i)) =
    ((-1:ℤ)^i.val) •
      (u ⊗ₜ[ℚ] originalFaceGenerator Y sy (SimplexCategory.δ i ≫ awBack p (q+1)))
  rw [originalFaceGenerator_select]

#print axioms leftTensorBoundary
#print axioms rightTensorBoundary
#print axioms leftBoundaryAtUnit
#print axioms rightBoundaryAtUnit
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
