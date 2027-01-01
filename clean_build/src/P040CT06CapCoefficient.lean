import P040IntegralRationalCap
import P040RationalChainClasses
import P040RationalCochainClasses
import P040CT06RationalEvaluation

/-! The original CT06 cap of its original relative dual, applied to the
same absolute fundamental cycle, commutes with literal coefficient change.
The rational cochain represents precisely the original forgetTwo class. -/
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
open DG01 DG01.RationalCap CT06NativeCapHomology CT06IntersectionPreservation

variable (P : TopPair.{0})

def ct06ForgottenRepresentative (a : CoRep ℤ P) : CT06AbsoluteEvaluation.AbsoluteCoRep P :=
  moduleCycleMap (CT06AbsoluteEvaluation.forgetShortComplexMap P) a

lemma ct06ForgottenRepresentative_val (a : CoRep ℤ P) :
    (ct06ForgottenRepresentative P a).val = (P.singularChainComplexπ intCoef).f 2 ≫ a.val := rfl

def ct06RationalForgottenRepresentative (a : CoRep ℤ P) : ((qDual P.right).sc 2).g.hom.ker :=
  rationalCochainRepresentative P.right 2 (ct06ForgottenRepresentative P a)

lemma ct06RationalForgottenRepresentative_val (a : CoRep ℤ P) :
    (ct06RationalForgottenRepresentative P a).val =
      rationalizeCochain P.right 2 ((P.singularChainComplexπ intCoef).f 2 ≫ a.val) :=
  rationalCochainRepresentative_val P.right 2 (ct06ForgottenRepresentative P a)

lemma ct06RationalForgottenRepresentative_class (a : CoRep ℤ P) :
    ct06RationalForgottenClass P (moduleHomologyClass (SCco ℤ P) a) =
      moduleHomologyClass ((qDual P.right).sc 2) (ct06RationalForgottenRepresentative P a) := by
  exact (congrArg (cohomologyCoefficientMap P.right 2).hom
    (CT06AbsoluteEvaluation.forgetTwo_moduleClass P a)).trans
      (cohomologyCoefficientMap_moduleClass P.right 2 (ct06ForgottenRepresentative P a))

def ct06TopProjectionRepresentative (z : ((intChains P.right).sc 4).g.hom.ker) : TopRep ℤ P :=
  moduleCycleMap ((HomologicalComplex.shortComplexFunctor (ModuleCat ℤ)
    (ComplexShape.down ℕ) 4).map (P.singularChainComplexπ intCoef)) z

lemma ct06TopProjectionRepresentative_val (z : ((intChains P.right).sc 4).g.hom.ker) :
    (ct06TopProjectionRepresentative P z).val =
      ((P.singularChainComplexπ intCoef).f 4).hom z.val := rfl

lemma ct06TopProjectionRepresentative_class (z : ((intChains P.right).sc 4).g.hom.ker) :
    (rho_X P).hom (moduleHomologyClass ((intChains P.right).sc 4) z) =
      moduleHomologyClass (SCtop ℤ P) (ct06TopProjectionRepresentative P z) :=
  moduleHomologyClass_map ((HomologicalComplex.shortComplexFunctor (ModuleCat ℤ)
    (ComplexShape.down ℕ) 4).map (P.singularChainComplexπ intCoef)) z

def ct06RationalCapRepresentative (a : CoRep ℤ P)
    (z : ((intChains P.right).sc 4).g.hom.ker) : ((awQChains P.right).sc 2).g.hom.ker :=
  rationalChainRepresentative P.right 2 (capRep ℤ P a (ct06TopProjectionRepresentative P z))

lemma ct06RationalCapRepresentative_val (a : CoRep ℤ P)
    (z : ((intChains P.right).sc 4).g.hom.ker) :
    (ct06RationalCapRepresentative P a z).val =
      (rationalAWChains P.right 2 2 (ct06RationalForgottenRepresentative P a).val).hom
        (fromIntegerBasis 4 z.val) := by
  have hp := ConcreteCategory.congr_hom (ct06_relativeCap24_projection P a.val) z.val
  change (capRep ℤ P a (ct06TopProjectionRepresentative P z)).val =
    (CT06OriginalFrontCap24.frontCap24 ℤ (TopCat.toSSet.obj P.right)
      ((P.singularChainComplexπ intCoef).f 2 ≫ a.val)).hom z.val at hp
  have hq := ct06_frontCap24_coefficient P.right
    ((P.singularChainComplexπ intCoef).f 2 ≫ a.val) z.val
  rw [ct06RationalForgottenRepresentative_val]
  exact (rationalChainRepresentative_val P.right 2
    (capRep ℤ P a (ct06TopProjectionRepresentative P z))).trans
      ((congrArg (fromIntegerBasis 2) hp).trans hq.symm)

lemma ct06RationalCapRepresentative_class (a : CoRep ℤ P)
    (z : ((intChains P.right).sc 4).g.hom.ker) :
    moduleHomologyClass ((awQChains P.right).sc 2) (ct06RationalCapRepresentative P a z) =
      (homologyCoefficientMap P.right 2).hom
        (D_X P (moduleHomologyClass ((intChains P.right).sc 4) z)
          (moduleHomologyClass (SCco ℤ P) a)) := by
  have hp := ct06TopProjectionRepresentative_class P z
  have hc := capOnHomology_ofReps ℤ P a (ct06TopProjectionRepresentative P z)
  have hd : D_X P (moduleHomologyClass ((intChains P.right).sc 4) z)
      (moduleHomologyClass (SCco ℤ P) a) =
        moduleHomologyClass (SCabs ℤ P) (capRep ℤ P a (ct06TopProjectionRepresentative P z)) :=
    (congrArg (capOnHomology ℤ P (moduleHomologyClass (SCco ℤ P) a)) hp).trans hc
  exact (homologyCoefficientMap_moduleClass P.right 2
    (capRep ℤ P a (ct06TopProjectionRepresentative P z))).symm.trans
      (congrArg (homologyCoefficientMap P.right 2).hom hd.symm)

#print axioms ct06RationalForgottenRepresentative_class
#print axioms ct06RationalCapRepresentative_val
#print axioms ct06RationalCapRepresentative_class
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalX
