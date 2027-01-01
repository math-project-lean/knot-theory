import AD05_H_1051.ActualAugmentedSupportV4
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05H1051
open SC20Actual AD02Reentry1015 AD03Reentry1023
variable {Y : Type} [TopologicalSpace Y] (K : (Singular (Y:=Y)).Subcomplex)
variable {ι : Type} [LinearOrder ι] [WellFoundedLT ι] (U : ι → Set Y)

theorem actual_augmented_support_value (B : Set Y) (q : ℕ)
 (c : (chains (supported (smallSpecies K U) B)).X q) :
 (actualHorizontalSection K U q).hom (((supportChainForget (smallSpecies K U) B).f q).hom c) =
 (actualZeroRowSupportForget K U B q).hom ((actualHorizontalSectionSupported K U B q).hom c) := by
 exact ConcreteCategory.congr_hom (actual_augmented_support_square K U B q) c

/-- Finite sums of actual support-subcomplex chains, not chains crossing the union. -/
theorem actual_augmented_support_sum {J : Type} (t : Finset J) (B : J → Set Y) (q : ℕ)
 (c : ∀ j, (chains (supported (smallSpecies K U) (B j))).X q) :
 (actualHorizontalSection K U q).hom
   (∑ j ∈ t, ((supportChainForget (smallSpecies K U) (B j)).f q).hom (c j)) =
 ∑ j ∈ t, (actualZeroRowSupportForget K U (B j) q).hom
   ((actualHorizontalSectionSupported K U (B j) q).hom (c j)) := by
 rw [map_sum]
 apply Finset.sum_congr rfl
 intro j hj
 exact actual_augmented_support_value K U (B j) q (c j)
#print axioms actual_augmented_support_value
#print axioms actual_augmented_support_sum
#print axioms actualZeroRow
#print axioms actualZeroRowSupported
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05H1051
