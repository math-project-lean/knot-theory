import P040CT06CapCoefficient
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

def ct06RelativeRepresentative (a : Hco ℤ P) : CoRep ℤ P :=
  Classical.choose (moduleHomologyClass_surjective (SCco ℤ P) a)
lemma ct06RelativeRepresentative_class (a : Hco ℤ P) :
    moduleHomologyClass (SCco ℤ P) (ct06RelativeRepresentative P a) = a :=
  Classical.choose_spec (moduleHomologyClass_surjective (SCco ℤ P) a)

def ct06TopAbsoluteRepresentative (z : HabsoluteFour P) : ((intChains P.right).sc 4).g.hom.ker :=
  Classical.choose (moduleHomologyClass_surjective ((intChains P.right).sc 4) z)
lemma ct06TopAbsoluteRepresentative_class (z : HabsoluteFour P) :
    moduleHomologyClass ((intChains P.right).sc 4) (ct06TopAbsoluteRepresentative P z) = z :=
  Classical.choose_spec (moduleHomologyClass_surjective ((intChains P.right).sc 4) z)

/-- Simultaneous literal representatives of the same forgotten dual, top
class and actual AW cap, with all three classes transported by the native
coefficient map. -/
theorem ct06_cap_coefficient_representatives (z : HabsoluteFour P) (a : Hco ℤ P) :
    ∃ (aQ : ((qDual P.right).sc 2).g.hom.ker)
      (zQ : ((awQChains P.right).sc 4).g.hom.ker)
      (bQ : ((awQChains P.right).sc 2).g.hom.ker),
      moduleHomologyClass ((qDual P.right).sc 2) aQ = ct06RationalForgottenClass P a ∧
      moduleHomologyClass ((awQChains P.right).sc 4) zQ = (homologyCoefficientMap P.right 4).hom z ∧
      bQ.val = (rationalAWChains P.right 2 2 aQ.val).hom zQ.val ∧
      moduleHomologyClass ((awQChains P.right).sc 2) bQ =
        (homologyCoefficientMap P.right 2).hom (D_X P z a) := by
  let ar := ct06RelativeRepresentative P a
  let zr := ct06TopAbsoluteRepresentative P z
  refine ⟨ct06RationalForgottenRepresentative P ar,
    rationalChainRepresentative P.right 4 zr, ct06RationalCapRepresentative P ar zr, ?_, ?_, ?_, ?_⟩
  · exact (ct06RationalForgottenRepresentative_class P ar).symm.trans
      (congrArg (ct06RationalForgottenClass P) (ct06RelativeRepresentative_class P a))
  · exact (homologyCoefficientMap_moduleClass P.right 4 zr).symm.trans
      (congrArg (homologyCoefficientMap P.right 4).hom (ct06TopAbsoluteRepresentative_class P z))
  · rw [rationalChainRepresentative_val]
    exact ct06RationalCapRepresentative_val P ar zr
  · exact (ct06RationalCapRepresentative_class P ar zr).trans
      (congrArg (homologyCoefficientMap P.right 2).hom
        (congrArg₂ (D_X P) (ct06TopAbsoluteRepresentative_class P z)
          (ct06RelativeRepresentative_class P a)))

#print axioms ct06_cap_coefficient_representatives
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P040OriginalX
