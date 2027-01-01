import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.PD09ActualPointClassAugmentation
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD09
open DG01 DG01.RationalCap
theorem degreeZeroCycle (X : TopCat.{0}) (z : (awQChains X).X 0) (j : ℕ) :
    ((awQChains X).d 0 j).hom z = 0 := by
  rw [(awQChains X).shape 0 j (by intro h; change j+1=0 at h; omega)]
  rfl
def pointH0Class (X : TopCat.{0}) (z : (awQChains X).X 0) : (awQChains X).homology 0 :=
  ((awQChains X).homologyπ 0).hom ((awQChains X).moduleCatCyclesMk z ((ComplexShape.down ℕ).next 0) rfl (degreeZeroCycle X z _))
theorem pointH0Class_value (X : TopCat.{0}) (z : (awQChains X).X 0) :
   (rationalH0Count X).hom (pointH0Class X z) = (pointCount X).hom z := by
  let v := (awQChains X).moduleCatCyclesMk z ((ComplexShape.down ℕ).next 0) rfl (degreeZeroCycle X z _)
  have e := ConcreteCategory.congr_hom (rationalH0Count_readback X) v
  change (rationalH0Count X).hom (((awQChains X).homologyπ 0).hom v) = (pointCount X).hom (((awQChains X).iCycles 0).hom v) at e
  simpa only [v,pointH0Class,HomologicalComplex.iCycles_moduleCatCyclesMk] using e
/-- If the ORIGINAL top evaluation on a pair chain is the positively normalized
unit, augmentation of the actual capped H0 class is +1 (no H0-rank premise). -/
theorem top_cap_normalized_value (P : TopPair.{0}) (k : ℕ)
    (a : ((TopPair.toSSetPair.obj P).chainComplex coeff).X k ⟶ coeff)
    (z : ((TopPair.toSSetPair.obj P).chainComplex coeff).X k) :
    (rationalH0Count P.right).hom (pointH0Class P.right ((relativeAWChains P k 0 a).hom z)) = a.hom z :=
  (pointH0Class_value _ _).trans (ConcreteCategory.congr_hom (pointCount_relative_top_cap P k a) z)
#print axioms pointH0Class_value
#print axioms top_cap_normalized_value
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD09
