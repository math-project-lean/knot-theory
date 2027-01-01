import AD031023SmallSpeciesV3
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD03Reentry1023
open AD02Reentry1015
variable {Y : Type} [TopologicalSpace Y] {ι : Type}
variable (K : (Singular (Y:=Y)).Subcomplex) (U : ι → Set Y)
/-- An actual ordinary small factor of an admitted chain gives a factor through
exactly the intersection species, via the original degreewise chain generators. -/
theorem admitted_small_factor (n : ℕ) (c : (chains K).X n)
    (b : (chains ((TopCat.of Y).smallSingularSubcomplex U)).X n)
    (hb : ((inclusion ((TopCat.of Y).smallSingularSubcomplex U)).f n).hom b =
      ((inclusion K).f n).hom c) :
    ∃ a : (chains (smallSpecies K U)).X n, ((smallChainForget K U).f n).hom a = c := by
  refine ⟨(smallDegreeRetraction K U n).hom b,?_⟩
  have h := ConcreteCategory.congr_hom (smallDegreeRetraction_forget K U n) b
  change ((smallChainForget K U).f n).hom ((smallDegreeRetraction K U n).hom b) =
    (degreeRetraction K n).hom (((inclusion ((TopCat.of Y).smallSingularSubcomplex U)).f n).hom b) at h
  rw [h,hb]
  exact ConcreteCategory.congr_hom (inclusion_retraction K n) c
#print axioms admitted_small_factor
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD03Reentry1023
