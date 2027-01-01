import TE03PureAWBoundaryCommon

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped Simplicial BigOperators TensorProduct

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass

/-- The actual input boundary followed by the literal bidegree AW map,
on a unit basis simplex of the original unnormalized product complex. -/
theorem inputBoundaryAtUnit (X Y : TopCat.{0}) (p q : ℕ)
    (s : originalSimplex (actualProduct X Y) (p + q + 1)) :
    actualAWBidegree X Y p q
        ((chainComplexQ (actualProduct X Y)).d (p + q + 1) (p + q)
          (originalUnit (actualProduct X Y) s)) =
      ∑ i : Fin (p + q + 2), ((-1 : ℤ) ^ i.val) •
        productFaceTensor X Y s (awFront p q ≫ SimplexCategory.δ i)
          (awBack p q ≫ SimplexCategory.δ i) := by
  rw [originalUnitBoundary (actualProduct X Y) (p + q) s]
  change (actualAWBidegree X Y p q).hom
      (∑ i : Fin (p + q + 2), ((-1 : ℤ) ^ i.val) •
        originalUnit (actualProduct X Y)
          (selectedSimplex (actualProduct X Y) s (SimplexCategory.δ i))) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  have h :
      (actualAWBidegree X Y p q).hom
          (originalUnit (actualProduct X Y)
            (selectedSimplex (actualProduct X Y) s (SimplexCategory.δ i))) =
        productFaceTensor X Y
          (selectedSimplex (actualProduct X Y) s (SimplexCategory.δ i))
          (awFront p q) (awBack p q) :=
    actualAWBidegree_original_unit X Y p q
      (selectedSimplex (actualProduct X Y) s (SimplexCategory.δ i))
  rw [h, productFaceTensor_select]

#print axioms inputBoundaryAtUnit
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
