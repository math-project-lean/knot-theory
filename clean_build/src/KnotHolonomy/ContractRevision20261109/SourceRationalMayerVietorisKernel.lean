import KnotHolonomy.ContractRevision20261109.SourceRationalMayerVietoris

/-!
The ACTUAL rational Mayer–Vietoris boundary identifies H2 with the kernel
of its signed intersection map when the two actual H2 groups vanish.
The later actual cap caller must supply its entire curtain open cover and
these vanishing groups. No abstract H2 identification is taken as Input.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicTopology
universe u
namespace KnotHolonomy.ContractRevision20261109.SourceRationalMayerVietorisKernel
open KnotHolonomy.Geometry.SurfaceHomology SourceRationalMayerVietoris

variable {X : TopCat.{u}} {U V : Set X}
  (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∪ V=Set.univ)

theorem rationalBoundary_mono (h₂U : IsZero (H2Object U))
    (h₂V : IsZero (H2Object V)) : Mono (rationalBoundary hU hV hUV) := by
  apply (rationalBoundary_exact_H2 hU hV hUV).mono_g
  apply biprod.hom_ext'
  · exact h₂U.eq_of_src _ _
  · exact h₂V.eq_of_src _ _

def rationalBoundaryKernelMap :
    H2Object X →ₗ[ℚ] LinearMap.ker (rationalIntersectionMap U V).hom :=
  (rationalBoundary hU hV hUV).hom.codRestrict _ (by
    intro z
    change ((rationalBoundary hU hV hUV ≫ rationalIntersectionMap U V).hom z)=0
    rw [rationalBoundary_intersection_zero]
    rfl)

theorem rationalBoundaryKernelMap_value (z : H2Object X) :
    (rationalBoundaryKernelMap hU hV hUV z).val=(rationalBoundary hU hV hUV).hom z := rfl

theorem rationalBoundaryKernelMap_bijective (h₂U : IsZero (H2Object U))
    (h₂V : IsZero (H2Object V)) :
    Function.Bijective (rationalBoundaryKernelMap hU hV hUV) := by
  letI := rationalBoundary_mono hU hV hUV h₂U h₂V
  constructor
  · intro a b h
    exact (ModuleCat.mono_iff_injective (rationalBoundary hU hV hUV)).mp
      inferInstance (congrArg Subtype.val h)
  · intro z
    obtain ⟨a,ha⟩ := (ShortComplex.moduleCat_exact_iff _).mp
      (rationalBoundary_exact_H1 hU hV hUV) z.val z.property
    exact ⟨a,Subtype.ext ha⟩

def rationalBoundaryKernelEquiv (h₂U : IsZero (H2Object U))
    (h₂V : IsZero (H2Object V)) :
    H2Object X ≃ₗ[ℚ] LinearMap.ker (rationalIntersectionMap U V).hom :=
  LinearEquiv.ofBijective (rationalBoundaryKernelMap hU hV hUV)
    (rationalBoundaryKernelMap_bijective hU hV hUV h₂U h₂V)

theorem rationalBoundaryKernelEquiv_value (h₂U : IsZero (H2Object U))
    (h₂V : IsZero (H2Object V)) (z : H2Object X) :
    (rationalBoundaryKernelEquiv hU hV hUV h₂U h₂V z).val=
      (rationalBoundary hU hV hUV).hom z := rfl

#print axioms rationalBoundary_mono
#print axioms rationalBoundaryKernelMap_bijective
#print axioms rationalBoundaryKernelEquiv
end KnotHolonomy.ContractRevision20261109.SourceRationalMayerVietorisKernel
