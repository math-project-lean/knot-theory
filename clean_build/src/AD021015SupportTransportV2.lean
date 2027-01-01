import AD021015OperatorsV2
import AD021015InclusionMonoV2
import AD021015SupportSpeciesV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD02Reentry1015
open SC20Actual
variable {Y : Type} [TopologicalSpace Y]
variable (K : (Singular (Y:=Y)).Subcomplex) (hK : AffineClosed K) (B : Set Y)
abbrev supportChainForget := SSet.chainComplexMap (supportForget K B) rationalCoeff

theorem supportChainForget_inclusion (n : ℕ) :
    (supportChainForget K B).f n ≫ (inclusion K).f n = (inclusion (supported K B)).f n := by
  apply (supported K B).toSSet.chainComplex_hom_ext
  intro s
  simp only [supportChainForget,inclusion,← Category.assoc,SSet.ι_chainComplexMap_f]
  rfl

theorem subdivision_support (n : ℕ) :
    subdivisionX (supported K B) (supported_affine_closed K hK B) n ≫ (supportChainForget K B).f n =
      (supportChainForget K B).f n ≫ subdivisionX K hK n := by
  apply (cancel_mono ((inclusion K).f n)).1
  rw [Category.assoc,supportChainForget_inclusion,subdivision_inclusion,
    Category.assoc,subdivision_inclusion,← Category.assoc,supportChainForget_inclusion]

theorem prism_support (n : ℕ) :
    prismX (supported K B) (supported_affine_closed K hK B) n ≫ (supportChainForget K B).f (n+1) =
      (supportChainForget K B).f n ≫ prismX K hK n := by
  apply (cancel_mono ((inclusion K).f (n+1))).1
  rw [Category.assoc,supportChainForget_inclusion,prism_inclusion,
    Category.assoc,prism_inclusion,← Category.assoc,supportChainForget_inclusion]
/-- Literal rational relative support subspace, with an explicit supported witness. -/
theorem subdivision_preserves_relative (n : ℕ) {x : (chains K).X n}
    (hx : x ∈ LinearMap.range ((supportChainForget K B).f n).hom) :
    (subdivisionX K hK n).hom x ∈ LinearMap.range ((supportChainForget K B).f n).hom := by
  obtain ⟨y,rfl⟩ := hx
  refine ⟨(subdivisionX (supported K B) (supported_affine_closed K hK B) n).hom y,?_⟩
  exact ConcreteCategory.congr_hom (subdivision_support K hK B n) y

theorem prism_preserves_relative (n : ℕ) {x : (chains K).X n}
    (hx : x ∈ LinearMap.range ((supportChainForget K B).f n).hom) :
    (prismX K hK n).hom x ∈ LinearMap.range ((supportChainForget K B).f (n+1)).hom := by
  obtain ⟨y,rfl⟩ := hx
  refine ⟨(prismX (supported K B) (supported_affine_closed K hK B) n).hom y,?_⟩
  exact ConcreteCategory.congr_hom (prism_support K hK B n) y
#print axioms subdivision_preserves_relative
#print axioms prism_preserves_relative
#print axioms subdivision_support
#print axioms prism_support
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD02Reentry1015
