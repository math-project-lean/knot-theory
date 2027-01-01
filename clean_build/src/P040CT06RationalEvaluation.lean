import P040IntegralRationalEvaluation

/-! Exact coefficient transport of CT06's original forget-support and
absolute Kronecker evaluation, on its unchanged native X/caps pair. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000
set_option maxRecDepth 4000
open Set Function CategoryTheory CategoryTheory.Limits DifferentialGeometry.Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalX
open DG01 DG01.RationalCap P040DG11 CT06NativeCapHomology

variable (P : TopPair.{0})

def ct06AbsoluteRepresentative (a : CT06AbsoluteEvaluation.HabsoluteCochains P) :
    CT06AbsoluteEvaluation.AbsoluteCoRep P :=
  Classical.choose (moduleHomologyClass_surjective (CT06AbsoluteEvaluation.SCabsoluteCochains P) a)

lemma ct06AbsoluteRepresentative_class (a : CT06AbsoluteEvaluation.HabsoluteCochains P) :
    moduleHomologyClass (CT06AbsoluteEvaluation.SCabsoluteCochains P)
      (ct06AbsoluteRepresentative P a) = a :=
  Classical.choose_spec (moduleHomologyClass_surjective (CT06AbsoluteEvaluation.SCabsoluteCochains P) a)

def ct06AbsoluteCochain (a : CT06AbsoluteEvaluation.HabsoluteCochains P) :
    (intChains P.right).X 2 ⟶ intCoef := (ct06AbsoluteRepresentative P a).val

lemma ct06AbsoluteCochain_closed (a : CT06AbsoluteEvaluation.HabsoluteCochains P) :
    (intChains P.right).d 3 2 ≫ ct06AbsoluteCochain P a = 0 := by
  have h := (ct06AbsoluteRepresentative P a).property
  change ((intDual P.right).d 2 ((ComplexShape.up ℕ).next 2)).hom
    (ct06AbsoluteCochain P a) = 0 at h
  have hn : (ComplexShape.up ℕ).next 2 = 3 := (ComplexShape.up ℕ).next_eq' (by decide)
  rw [hn] at h
  exact h

lemma ct06AbsoluteCochain_evaluate (a : CT06AbsoluteEvaluation.HabsoluteCochains P)
    (c : Habs ℤ P) :
    ((cocycleEvaluation 2 (ct06AbsoluteCochain P a) (ct06AbsoluteCochain_closed P a)).hom c).down =
      CT06AbsoluteEvaluation.absoluteEvaluate P a c := by
  obtain ⟨v,rfl⟩ := moduleHomologyClass_surjective (SCabs ℤ P) c
  have he := cocycleEvaluation_moduleClass (intChains P.right) 2
    (ct06AbsoluteCochain P a) (ct06AbsoluteCochain_closed P a) v
  have h := CT06AbsoluteEvaluation.absoluteEvaluate_ofReps P (ct06AbsoluteRepresentative P a) v
  rw [ct06AbsoluteRepresentative_class] at h
  exact (congrArg ULift.down he).trans h.symm

def ct06RationalAbsoluteCochain (a : CT06AbsoluteEvaluation.HabsoluteCochains P) :
    (awQChains P.right).X 2 ⟶ coeff :=
  rationalizeCochain P.right 2 (ct06AbsoluteCochain P a)

lemma ct06RationalAbsoluteCochain_closed (a : CT06AbsoluteEvaluation.HabsoluteCochains P) :
    (awQChains P.right).d 3 2 ≫ ct06RationalAbsoluteCochain P a = 0 :=
  rationalizeCochain_closed P.right 2 _ (ct06AbsoluteCochain_closed P a)

def ct06RationalAbsoluteEvaluation (a : CT06AbsoluteEvaluation.HabsoluteCochains P) :
    (awQChains P.right).homology 2 →ₗ[ℚ] ℚ :=
  rationalCoefficientValue.comp
    (cocycleEvaluation 2 (ct06RationalAbsoluteCochain P a)
      (ct06RationalAbsoluteCochain_closed P a)).hom

lemma ct06AbsoluteEvaluation_coefficient (a : CT06AbsoluteEvaluation.HabsoluteCochains P)
    (c : Habs ℤ P) :
    ct06RationalAbsoluteEvaluation P a ((homologyCoefficientMap P.right 2).hom c) =
      (CT06AbsoluteEvaluation.absoluteEvaluate P a c : ℚ) := by
  exact (congrArg ULift.down (cocycleEvaluation_integer_rational P.right 2
    (ct06AbsoluteCochain P a) (ct06AbsoluteCochain_closed P a) c)).trans
      (congrArg (fun z : ℤ => (z:ℚ)) (ct06AbsoluteCochain_evaluate P a c))

/-- This is the same integral CT06 forgetTwo, followed by the proved
native cochain coefficient map. -/
def ct06RationalForgottenClass (a : Hco ℤ P) : (qDual P.right).homology 2 :=
  (cohomologyCoefficientMap P.right 2).hom
    ((CT06OriginalAbsoluteForgetSquare.forgetTwo P).hom a)

def ct06RationalEvaluation (a : Hco ℤ P) : (awQChains P.right).homology 2 →ₗ[ℚ] ℚ :=
  ct06RationalAbsoluteEvaluation P ((CT06OriginalAbsoluteForgetSquare.forgetTwo P).hom a)

lemma ct06Evaluation_coefficient (a : Hco ℤ P) (c : Habs ℤ P) :
    ct06RationalEvaluation P a ((homologyCoefficientMap P.right 2).hom c) =
      (CT06NativeEvaluation.evaluate P a c : ℚ) := by
  rw [ct06RationalEvaluation,ct06AbsoluteEvaluation_coefficient,
    CT06AbsoluteEvaluation.absoluteEvaluate_forget]

#print axioms ct06RationalForgottenClass
#print axioms ct06AbsoluteEvaluation_coefficient
#print axioms ct06Evaluation_coefficient
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalX
