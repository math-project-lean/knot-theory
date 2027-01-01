import AD021015OperatorsV2
import AD021015InclusionMonoV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD02Reentry1015
open SC20Actual TauCeti
variable {Y : Type} [TopologicalSpace Y]
variable (K : (Singular (Y:=Y)).Subcomplex) (hK : AffineClosed K)

theorem subdivision_comm (p q : ℕ) :
    subdivisionX K hK p ≫ (chains K).d p q =
      (chains K).d p q ≫ subdivisionX K hK q := by
  apply (cancel_mono ((inclusion K).f q)).1
  calc
    (subdivisionX K hK p ≫ (chains K).d p q) ≫ (inclusion K).f q =
      (subdivisionX K hK p ≫ (inclusion K).f p) ≫
        ((Singular (Y:=Y)).chainComplex rationalCoeff).d p q := by
          rw [Category.assoc,← (inclusion K).comm,← Category.assoc]
    _ = ((inclusion K).f p ≫ singularSubdivisionX rationalCoeff (TopCat.of Y) p) ≫
        ((Singular (Y:=Y)).chainComplex rationalCoeff).d p q := by rw [subdivision_inclusion]
    _ = (inclusion K).f p ≫ (((Singular (Y:=Y)).chainComplex rationalCoeff).d p q ≫
        singularSubdivisionX rationalCoeff (TopCat.of Y) q) := by
          rw [Category.assoc]
          exact congrArg (fun t => (inclusion K).f p ≫ t)
            ((singularSubdivisionChainMap rationalCoeff (TopCat.of Y)).comm p q)
    _ = ((chains K).d p q ≫ (inclusion K).f q) ≫
        singularSubdivisionX rationalCoeff (TopCat.of Y) q := by rw [← Category.assoc,(inclusion K).comm]
    _ = ((chains K).d p q ≫ subdivisionX K hK q) ≫ (inclusion K).f q := by
          rw [Category.assoc,← subdivision_inclusion,← Category.assoc]

def subdivision : chains K ⟶ chains K where
  f := subdivisionX K hK
  comm' := fun p q _ => subdivision_comm K hK p q
#print axioms subdivision_comm
#print axioms subdivision
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD02Reentry1015
