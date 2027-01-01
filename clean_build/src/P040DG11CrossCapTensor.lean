import P040DG11CrossCapShuffle

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
open CategoryTheory
open scoped Simplicial BigOperators TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open DG01 DG01.RationalCap SC24 TE03.PureAW

/-- The exact original rational cap/cross square on all chains. Both
arrows are the literal existing AW cap and the signed original shuffle. -/
theorem capCross_shuffle_tensor (X Y : TopCat.{0})
    (a : qCochain (TopCat.toSSet.obj X) 2) (b : qCochain (TopCat.toSSet.obj Y) 2)
    (ha : TwoNormalized _ a) (hb : TwoNormalized _ b) :
    actualShuffleBidegree X Y 4 4 ≫
        rationalAWChains (actualProduct X Y) 4 4 (rationalCross22 X Y a b) =
      ModuleCat.ofHom (TensorProduct.map (rationalAWChains X 2 2 a).hom
        (rationalAWChains Y 2 2 b).hom) ≫ actualShuffleBidegree X Y 2 2 := by
  apply shuffleOriginalTensorHom_ext_units X Y 4 4
  intro s t
  change (rationalAWChains (actualProduct X Y) 4 4 (rationalCross22 X Y a b)).hom
      (actualShuffleBidegree X Y 4 4 (originalUnit X s ⊗ₜ[ℚ] originalUnit Y t)) =
    (actualShuffleBidegree X Y 2 2).hom
      ((rationalAWChains X 2 2 a).hom (originalUnit X s) ⊗ₜ[ℚ]
        (rationalAWChains Y 2 2 b).hom (originalUnit Y t))
  rw [actualShuffleBidegree_original_units,capCross_shuffle_units X Y a b ha hb,
    rationalAW_unit,rationalAW_unit]
  rw [TensorProduct.smul_tmul_smul,map_smul,actualShuffleBidegree_original_units]

#print axioms capCross_shuffle_tensor
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
