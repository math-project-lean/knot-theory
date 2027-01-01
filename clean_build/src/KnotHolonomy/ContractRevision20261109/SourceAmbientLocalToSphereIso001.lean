import KnotHolonomy.ContractRevision20261109.SourceAmbientRayContractible001
import KnotHolonomy.ContractRevision20261109.SourceComplexLocalToTorusIso001

/-! The actual original E4 relative boundary followed by the actual ray
Mayer boundary and reflected sphere projection is an isomorphism. All
vanishing hypotheses are supplied from explicit contractible pieces.
The original cube's value under this isomorphism is a separate obligation. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicTopology
universe v u
namespace KnotHolonomy.ContractRevision20261109.SourceAmbientLocalToSphereIso001
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Handoff20261011.TargetLinkingGaussMap
open SourceCapSmallConePair SourceAmbientFourCover001 SourceAmbientEquatorEquiv001
open SourceAmbientRayContractible001 SourcePinchedMayerNaturality001 SourceComplexLocalToTorusIso001

variable {C:Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C] (R:C)

theorem ambientMayerBoundary_isIso : IsIso (ambientMayerBoundary R) := by
  letI:=ambientPositive_contractible
  letI:=ambientNegative_contractible
  have hP (n:ℕ) (hn:n≠0):IsZero ((TopCat.toSSet.obj (TopCat.of ambientPositiveOpen)).homology R n):=
    TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace R (TopCat.of ambientPositiveOpen) hn
  have hN (n:ℕ) (hn:n≠0):IsZero ((TopCat.toSSet.obj (TopCat.of ambientNegativeOpen)).homology R n):=
    TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace R (TopCat.of ambientNegativeOpen) hn
  letI:Mono (ambientMayerBoundary R):=by
    apply (TopCat.mayerVietoris_exact₃ R (X:=TopCat.of AmbientFourPuncture)
      ambientPositiveOpen_isOpen ambientNegativeOpen_isOpen ambientFour_cover 3 2 rfl).mono_g
    apply biprod.hom_ext'
    · exact (hP 3 (by decide)).eq_of_src _ _
    · exact (hN 3 (by decide)).eq_of_src _ _
  letI:Epi (ambientMayerBoundary R):=by
    apply (TopCat.mayerVietoris_exact₁ R (X:=TopCat.of AmbientFourPuncture)
      ambientPositiveOpen_isOpen ambientNegativeOpen_isOpen ambientFour_cover 3 2 rfl).epi_f
    apply biprod.hom_ext
    · exact (hP 2 (by decide)).eq_of_tgt _ _
    · exact (hN 2 (by decide)).eq_of_tgt _ _
  exact isIso_of_mono_of_epi _

theorem ambientBoundaryToSphere_isIso : IsIso (ambientBoundaryToSphere R) := by
  letI:=ambientMayerBoundary_isIso R
  change IsIso (ambientMayerBoundary R ≫ (ambientEquatorHomologyIso R 2).hom)
  infer_instance

theorem ambientRelativeToSphere_isIso : IsIso (ambientRelativeToSphere R) := by
  letI:ContractibleSpace ambientFourPuncturedPair.fst:=show ContractibleSpace E4 from inferInstance
  letI:=boundaryFour_isIso R ambientFourPuncturedPair
  letI:=ambientBoundaryToSphere_isIso R
  change IsIso (ambientFourPuncturedPair.singularHomologyδ R 4 3 rfl ≫ ambientBoundaryToSphere R)
  infer_instance

def ambientRelativeToSphereIso : ambientFourPuncturedPair.singularHomology R 4 ≅
    (TopCat.toSSet.obj (TopCat.of Sphere2)).homology R 2 :=
  @asIso _ _ _ _ (ambientRelativeToSphere R) (ambientRelativeToSphere_isIso R)

theorem ambientRelativeToSphereIso_hom :
    (ambientRelativeToSphereIso R).hom=ambientRelativeToSphere R := rfl

#print axioms ambientRelativeToSphere_isIso
#print axioms ambientRelativeToSphereIso_hom
end KnotHolonomy.ContractRevision20261109.SourceAmbientLocalToSphereIso001
