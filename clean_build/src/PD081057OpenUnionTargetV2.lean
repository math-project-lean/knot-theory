import PD081057OrdinaryTargetComparison
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap
abbrev actualUnionTop (X : TopCat.{0}) (U V : Set X) := TopCat.of ↥(U ∪ V)
def actualUnionLeft (X : TopCat.{0}) (U V : Set X) : Set (actualUnionTop X U V) :=
  Subtype.val ⁻¹' U
def actualUnionRight (X : TopCat.{0}) (U V : Set X) : Set (actualUnionTop X U V) :=
  Subtype.val ⁻¹' V

theorem actual_union_cover (X : TopCat.{0}) (U V : Set X) :
    actualUnionLeft X U V ∪ actualUnionRight X U V = univ := by
  ext x
  exact iff_of_true x.property (mem_univ x)

def actualUnionIntersectionHomeo (X : TopCat.{0}) (U V : Set X) :
    ↥(actualUnionLeft X U V ∩ actualUnionRight X U V) ≃ₜ ↥(U ∩ V) where
  toFun z := ⟨z.val.val,z.property⟩
  invFun z := ⟨⟨z.val,Or.inl z.property.1⟩,z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- Literal ordinary H(U∪V) to H(U∩V), through the original signed small
cover sequence and its genuine open-cover homology comparison. -/
def actualOpenOrdinaryBoundary (X : TopCat.{0}) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (q : ℕ) :
    ((TopCat.toSSet.obj (actualUnionTop X U V)).chainComplex coeff).homology (q+1) ⟶
      ((TopCat.toSSet.obj (TopCat.of ↥(U ∩ V))).chainComplex coeff).homology q :=
  actualOrdinaryBoundary (actualUnionTop X U V) (actualUnionLeft X U V)
    (actualUnionRight X U V) (hU.preimage continuous_subtype_val)
    (hV.preimage continuous_subtype_val) (actual_union_cover X U V) q ≫
      HomologicalComplex.homologyMap
        (qPush (TopCat.isoOfHomeo (actualUnionIntersectionHomeo X U V)).hom) q
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
