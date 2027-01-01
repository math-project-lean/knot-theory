import KnotHolonomy.ContractRevision20261109.SourceCircleHigherHomology001
import KnotHolonomy.ContractRevision20261109.SourcePinchedMayerNaturality001

/-! The actual boundary maps identify the original C² puncture relative
H4 with H2 of its SAME ordered torus. All vanishing premises are now
supplied. This isomorphism is not itself an orientation normalization. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicTopology
universe v u
namespace KnotHolonomy.ContractRevision20261109.SourceComplexLocalToTorusIso001
open SourceCapSmallConePair SourceComplexProductCover001 SourceComplexOverlapEquiv001
open SourceCircleHigherHomology001 SourcePinchedMayerNaturality001

variable {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C] (R : C)

theorem boundaryFour_isIso (P : TopPair.{0}) [ContractibleSpace P.fst] :
    IsIso (P.singularHomologyδ R 4 3 rfl) := by
  have h4:IsZero ((TopCat.toSSet.obj P.fst).homology R 4):=
    TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace R P.fst (by decide)
  have h3:IsZero ((TopCat.toSSet.obj P.fst).homology R 3):=
    TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace R P.fst (by decide)
  letI:Mono (P.singularHomologyδ R 4 3 rfl):=
    (P.singularHomology_exact_relative R 4 3 rfl).mono_g (h4.eq_of_src _ _)
  letI:Epi (P.singularHomologyδ R 4 3 rfl):=
    (P.singularHomology_exact_subspace R 4 3 rfl).epi_f (h3.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

theorem complexMayerBoundary_isIso : IsIso (complexMayerBoundary R) := by
  have hL3:=complexLeftHomologyHigher_isZero R 1
  have hR3:=complexRightHomologyHigher_isZero R 1
  have hL2:=complexLeftHomologyHigher_isZero R 0
  have hR2:=complexRightHomologyHigher_isZero R 0
  letI:Mono (complexMayerBoundary R):=by
    apply (TopCat.mayerVietoris_exact₃ R (X:=TopCat.of ComplexProductPuncture)
      complexLeftOpen_isOpen complexRightOpen_isOpen complexProduct_cover 3 2 rfl).mono_g
    apply biprod.hom_ext'
    · exact hL3.eq_of_src _ _
    · exact hR3.eq_of_src _ _
  letI:Epi (complexMayerBoundary R):=by
    apply (TopCat.mayerVietoris_exact₁ R (X:=TopCat.of ComplexProductPuncture)
      complexLeftOpen_isOpen complexRightOpen_isOpen complexProduct_cover 3 2 rfl).epi_f
    apply biprod.hom_ext
    · exact hL2.eq_of_tgt _ _
    · exact hR2.eq_of_tgt _ _
  exact isIso_of_mono_of_epi _

theorem complexBoundaryToTorus_isIso : IsIso (complexBoundaryToTorus R) := by
  letI:=complexMayerBoundary_isIso R
  change IsIso (complexMayerBoundary R ≫ (complexOverlapHomologyIso R 2).hom)
  infer_instance

theorem complexRelativeToTorus_isIso : IsIso (complexRelativeToTorus R) := by
  letI:ContractibleSpace coneProductPuncturedPair.fst:=
    show ContractibleSpace (ℂ × ℂ) from inferInstance
  letI:=boundaryFour_isIso R coneProductPuncturedPair
  letI:=complexBoundaryToTorus_isIso R
  change IsIso (coneProductPuncturedPair.singularHomologyδ R 4 3 rfl ≫ complexBoundaryToTorus R)
  infer_instance

def complexRelativeToTorusIso : coneProductPuncturedPair.singularHomology R 4 ≅
    (TopCat.toSSet.obj (TopCat.of (Circle×Circle))).homology R 2 :=
  @asIso _ _ _ _ (complexRelativeToTorus R) (complexRelativeToTorus_isIso R)

theorem complexRelativeToTorusIso_hom :
    (complexRelativeToTorusIso R).hom=complexRelativeToTorus R := rfl

#print axioms complexMayerBoundary_isIso
#print axioms complexRelativeToTorus_isIso
end KnotHolonomy.ContractRevision20261109.SourceComplexLocalToTorusIso001
