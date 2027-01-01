import P040CT06CapClassCoefficient
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 4000
open CategoryTheory DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalX
open DG01 DG01.RationalCap P040DG11 CT06NativeCapHomology

lemma rationalCocycleRepresentative_closed (Y : TopCat.{0})
    (a : ((qDual Y).sc 2).g.hom.ker) : (awQChains Y).d 3 2 ≫ a.val = 0 := by
  have h := a.property
  change ((qDual Y).d 2 ((ComplexShape.up ℕ).next 2)).hom a.val = 0 at h
  rw [show (ComplexShape.up ℕ).next 2 = 3 from (ComplexShape.up ℕ).next_eq' (by decide)] at h
  exact h

def rationalCocycleRepresentativeEvaluation (Y : TopCat.{0})
    (a : ((qDual Y).sc 2).g.hom.ker) : (awQChains Y).homology 2 →ₗ[ℚ] ℚ :=
  rationalCoefficientValue.comp
    (cocycleEvaluation (C:=awQChains Y) (V:=coeff) 2 a.val
      (rationalCocycleRepresentative_closed Y a)).hom

lemma rationalCocycleRepresentativeEvaluation_class (Y : TopCat.{0})
    (a b : ((qDual Y).sc 2).g.hom.ker)
    (hab : moduleHomologyClass ((qDual Y).sc 2) a = moduleHomologyClass ((qDual Y).sc 2) b) :
    rationalCocycleRepresentativeEvaluation Y a = rationalCocycleRepresentativeEvaluation Y b := by
  obtain ⟨v,hv⟩ := (moduleHomologyClass_eq_iff ((qDual Y).sc 2) a b).mp hab
  change ((qDual Y).dTo 2).hom v = a.val - b.val at hv
  rw [(qDual Y).dTo_eq (show (ComplexShape.up ℕ).Rel 1 2 from rfl)] at hv
  let v1 : (qDual Y).X 1 :=
    ((qDual Y).XIsoOfEq ((ComplexShape.up ℕ).prev_eq' (show (ComplexShape.up ℕ).Rel 1 2 from rfl))).hom.hom v
  change (awQChains Y).d 2 1 ≫ v1 = a.val - b.val at hv
  apply LinearMap.ext
  intro c
  obtain ⟨z,rfl⟩ := moduleHomologyClass_surjective ((awQChains Y).sc 2) c
  change ((cocycleEvaluation (C:=awQChains Y) (V:=coeff) 2 a.val (rationalCocycleRepresentative_closed Y a)).hom
    (moduleHomologyClass ((awQChains Y).sc 2) z)).down =
      ((cocycleEvaluation (C:=awQChains Y) (V:=coeff) 2 b.val (rationalCocycleRepresentative_closed Y b)).hom
        (moduleHomologyClass ((awQChains Y).sc 2) z)).down
  rw [cocycleEvaluation_moduleClass,cocycleEvaluation_moduleClass]
  apply congrArg ULift.down
  have hz := z.property
  change ((awQChains Y).d 2 ((ComplexShape.down ℕ).next 2)).hom z.val = 0 at hz
  rw [show (ComplexShape.down ℕ).next 2 = 1 from (ComplexShape.down ℕ).next_eq' (by decide)] at hz
  have he := ConcreteCategory.congr_hom hv z.val
  change v1.hom (((awQChains Y).d 2 1).hom z.val) = a.val.hom z.val - b.val.hom z.val at he
  rw [hz,map_zero] at he
  exact sub_eq_zero.mp he.symm

lemma ct06RationalEvaluation_ofRepresentative (P : TopPair.{0})
    (a : Hco ℤ P) (aQ : ((qDual P.right).sc 2).g.hom.ker)
    (haQ : moduleHomologyClass ((qDual P.right).sc 2) aQ = ct06RationalForgottenClass P a) :
    rationalCocycleRepresentativeEvaluation P.right aQ = ct06RationalEvaluation P a := by
  let ar := ct06AbsoluteRepresentative P ((CT06OriginalAbsoluteForgetSquare.forgetTwo P).hom a)
  let aq := rationalCochainRepresentative P.right 2 ar
  have hclass : moduleHomologyClass ((qDual P.right).sc 2) aq = ct06RationalForgottenClass P a :=
    (cohomologyCoefficientMap_moduleClass P.right 2 ar).symm.trans
      (congrArg (cohomologyCoefficientMap P.right 2).hom
        (ct06AbsoluteRepresentative_class P ((CT06OriginalAbsoluteForgetSquare.forgetTwo P).hom a)))
  have he := rationalCocycleRepresentativeEvaluation_class P.right aQ aq (haQ.trans hclass.symm)
  apply he.trans
  have hval : aq.val = ct06RationalAbsoluteCochain P
      ((CT06OriginalAbsoluteForgetSquare.forgetTwo P).hom a) :=
    rationalCochainRepresentative_val P.right 2 ar
  apply LinearMap.ext
  intro c
  obtain ⟨z,rfl⟩ := moduleHomologyClass_surjective ((awQChains P.right).sc 2) c
  change ((cocycleEvaluation (C:=awQChains P.right) (V:=coeff) 2 aq.val
    (rationalCocycleRepresentative_closed P.right aq)).hom
      (moduleHomologyClass ((awQChains P.right).sc 2) z)).down =
    ((cocycleEvaluation (C:=awQChains P.right) (V:=coeff) 2
      (ct06RationalAbsoluteCochain P ((CT06OriginalAbsoluteForgetSquare.forgetTwo P).hom a))
      (ct06RationalAbsoluteCochain_closed P ((CT06OriginalAbsoluteForgetSquare.forgetTwo P).hom a))).hom
        (moduleHomologyClass ((awQChains P.right).sc 2) z)).down
  rw [cocycleEvaluation_moduleClass,cocycleEvaluation_moduleClass]
  exact congrArg (fun f : (awQChains P.right).X 2 ⟶ coeff => (f.hom z.val).down) hval

#print axioms rationalCocycleRepresentativeEvaluation_class
#print axioms ct06RationalEvaluation_ofRepresentative
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalX
