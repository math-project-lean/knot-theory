import KnotHolonomy.ContractRevision20261109.SourceComplexEndsEquiv001
import TauCeti.AlgebraicTopology.Sphere.Equator
import TauCeti.AlgebraicTopology.Sphere.Puncture

/-! The minimum circle vanishing needed by the ACTUAL C² cover is
supplied from two contractible punctures and a discrete zero-sphere
equator. No generic sphere generator, orientation or reduced-MV supplier
is used. Thus H2 and H3 of both actual cover pieces vanish internally. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology Metric Module CategoryTheory Limits AlgebraicTopology
universe v u
namespace KnotHolonomy.ContractRevision20261109.SourceCircleHigherHomology001
open SourceComplexProductCover001 SourceComplexEndsEquiv001

variable {C : Type u} [Category.{v} C] [HasCoproducts.{0} C] [Abelian C] (R : C)

theorem circleHomologyHigher_isZero (k : ℕ) :
    IsZero ((TopCat.toSSet.obj (TopCat.of Circle)).homology R (k+2)) := by
  change IsZero ((TopCat.toSSet.obj (TopCat.of (sphere (0:ℂ) 1))).homology R (k+2))
  let p:sphere (0:ℂ) 1:=⟨1,by simp⟩
  let U:Set (sphere (0:ℂ) 1):={p}ᶜ
  let V:Set (sphere (0:ℂ) 1):={-p}ᶜ
  have hU:IsOpen U:=isOpen_compl_singleton
  have hV:IsOpen V:=isOpen_compl_singleton
  have hp:p≠-p:=by
    intro h
    have he:=congrArg Subtype.val h
    change (1:ℂ)= -1 at he
    norm_num at he
  have hUV:U∪V=univ:=by
    apply eq_univ_of_forall
    intro z
    by_cases hz:z=p
    · exact Or.inr (hz ▸ hp)
    · exact Or.inl hz
  letI:ContractibleSpace U:=TauCeti.contractibleSpace_sphere_compl_singleton p
  letI:ContractibleSpace V:=TauCeti.contractibleSpace_sphere_compl_singleton (-p)
  letI:Fact (finrank ℝ ℂ=1+1):=⟨by simp⟩
  have hp0:(p:ℂ)≠0:=by change (1:ℂ)≠0;exact one_ne_zero
  have hdim:finrank ℝ (ℝ ∙ (p:ℂ))ᗮ=1:=
    Submodule.finrank_orthogonal_span_singleton hp0
  letI:DiscreteTopology (sphere (0:(ℝ ∙ (p:ℂ))ᗮ) 1):=
    TauCeti.discreteTopology_sphere_of_finrank_eq_one hdim 0 1
  have hE:IsZero ((TopCat.toSSet.obj
      (TopCat.of (sphere (0:(ℝ ∙ (p:ℂ))ᗮ) 1))).homology R (k+1)):=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace C (k+1) R _ (by omega)
  have hI:IsZero ((TopCat.toSSet.obj (TopCat.of ↥(U∩V))).homology R (k+1)):=
    ((TauCeti.equatorHomotopyEquiv p).singularHomologyIso R (k+1)).isZero_iff.mpr hE
  have hUN:IsZero ((TopCat.toSSet.obj (TopCat.of U)).homology R (k+2)):=
    TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace R (TopCat.of U) (by omega)
  have hVN:IsZero ((TopCat.toSSet.obj (TopCat.of V)).homology R (k+2)):=
    TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace R (TopCat.of V) (by omega)
  have hex:=TopCat.mayerVietoris_exact₃ R (X:=TopCat.of (sphere (0:ℂ) 1))
    hU hV hUV (k+2) (k+1) (by omega)
  apply hex.isZero_X₂
  · apply biprod.hom_ext'
    · exact hUN.eq_of_src _ _
    · exact hVN.eq_of_src _ _
  · exact hI.eq_of_tgt _ _

theorem complexLeftHomologyHigher_isZero (k : ℕ) :
    IsZero ((TopCat.toSSet.obj (TopCat.of complexLeftOpen)).homology R (k+2)) :=
  (complexLeftCircleHomologyIso R (k+2)).isZero_iff.mpr (circleHomologyHigher_isZero R k)

theorem complexRightHomologyHigher_isZero (k : ℕ) :
    IsZero ((TopCat.toSSet.obj (TopCat.of complexRightOpen)).homology R (k+2)) :=
  (complexRightCircleHomologyIso R (k+2)).isZero_iff.mpr (circleHomologyHigher_isZero R k)

#print axioms circleHomologyHigher_isZero
#print axioms complexLeftHomologyHigher_isZero
#print axioms complexRightHomologyHigher_isZero
end KnotHolonomy.ContractRevision20261109.SourceCircleHigherHomology001
