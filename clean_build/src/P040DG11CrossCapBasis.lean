import P040DG11NormalizedFaces
import TE03PureShuffleProductSupportBidegree

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
open CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators TensorProduct
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
open DG01 DG01.RationalCap SC24 TE03.PureAW

/-- Actual rational external Alexander–Whitney cup on the literal
product space, retaining the two ordered factors. -/
def rationalCross22 (X Y : TopCat.{0})
    (a : qCochain (TopCat.toSSet.obj X) 2) (b : qCochain (TopCat.toSSet.obj Y) 2) :
    qCochain (TopCat.toSSet.obj (actualProduct X Y)) 4 :=
  operatorOfValues _ 4 coeff (fun s => ULift.up
    (qValue _ 2 a (selectedSimplex X (mapOriginalSimplex (actualProductFst X Y) s) (DG01.awFront 2 2)) *
     qValue _ 2 b (selectedSimplex Y (mapOriginalSimplex (actualProductSnd X Y) s) (DG01.awBack 2 2))))

theorem rationalCross22_value (X Y : TopCat.{0})
    (a : qCochain (TopCat.toSSet.obj X) 2) (b : qCochain (TopCat.toSSet.obj Y) 2)
    (s : originalSimplex (actualProduct X Y) 4) :
    qValue _ 4 (rationalCross22 X Y a b) s =
      qValue _ 2 a (selectedSimplex X (mapOriginalSimplex (actualProductFst X Y) s) (DG01.awFront 2 2)) *
      qValue _ 2 b (selectedSimplex Y (mapOriginalSimplex (actualProductSnd X Y) s) (DG01.awBack 2 2)) := by
  unfold qValue rationalCross22
  rw [operatorOfValues_generator]
  rfl

theorem pairSimplex_fst (X Y : TopCat.{0}) {k : ℕ}
    (s : originalSimplex X k) (t : originalSimplex Y k) :
    mapOriginalSimplex (actualProductFst X Y) (pairOriginalSimplex X Y s t) = s := by
  apply (TopCat.toSSetObjEquiv X (Opposite.op ⦋k⦌)).injective
  apply ContinuousMap.ext
  intro v
  have h := congrArg (fun f => (f v).1) (pairOriginalSimplex_coordinates X Y s t)
  exact h

theorem pairSimplex_snd (X Y : TopCat.{0}) {k : ℕ}
    (s : originalSimplex X k) (t : originalSimplex Y k) :
    mapOriginalSimplex (actualProductSnd X Y) (pairOriginalSimplex X Y s t) = t := by
  apply (TopCat.toSSetObjEquiv Y (Opposite.op ⦋k⦌)).injective
  apply ContinuousMap.ext
  intro v
  have h := congrArg (fun f => (f v).2) (pairOriginalSimplex_coordinates X Y s t)
  exact h

/-- On the original basis, the public rational cap evaluates the literal
front face and retains the literal back face. -/
theorem rationalAW_unit (X : TopCat.{0}) (p q : ℕ)
    (a : qCochain (TopCat.toSSet.obj X) p) (s : originalSimplex X (p+q)) :
    (rationalAWChains X p q a).hom (originalUnit X s) =
      qValue _ p a (selectedSimplex X s (DG01.awFront p q)) •
        originalUnit X (selectedSimplex X s (DG01.awBack p q)) := by
  have h := ConcreteCategory.congr_hom (rationalAWChains_onSimplex X p q a s) (ULift.up (1:ℚ))
  change (rationalAWChains X p q a).hom (originalUnit X s) =
    ((TopCat.toSSet.obj X).ιChainComplex (R:=coeff) (awFaces X p q s).2).hom
      (a.hom (originalUnit X (awFaces X p q s).1)) at h
  have hq : a.hom (originalUnit X (awFaces X p q s).1) =
      qValue _ p a (selectedSimplex X s (DG01.awFront p q)) • (ULift.up (1:ℚ) : coeff) := by
    change a.hom (originalUnit X (awFaces X p q s).1) =
      (a.hom (originalUnit X (awFaces X p q s).1)).down • (ULift.up (1:ℚ) : coeff)
    apply ULift.ext
    simp
  rw [hq,map_smul] at h
  exact h

theorem rationalCross22_shuffle_front (X Y : TopCat.{0})
    (a : qCochain (TopCat.toSSet.obj X) 2) (b : qCochain (TopCat.toSSet.obj Y) 2)
    (s : originalSimplex X 4) (t : originalSimplex Y 4) (w : ShuffleWord 4 4) :
    qValue _ 4 (rationalCross22 X Y a b)
      (selectedSimplex (actualProduct X Y) (shuffleSimplex X Y s t w) (DG01.awFront 4 4)) =
      qValue _ 2 a (selectedSimplex X s (DG01.awFront 2 2 ≫ DG01.awFront 4 4 ≫ shuffleLeft w)) *
      qValue _ 2 b (selectedSimplex Y t (DG01.awBack 2 2 ≫ DG01.awFront 4 4 ≫ shuffleRight w)) := by
  rw [shuffleSimplex_select,rationalCross22_value,pairSimplex_fst,pairSimplex_snd,
    selectedSimplex_comp,selectedSimplex_comp]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040DG11
