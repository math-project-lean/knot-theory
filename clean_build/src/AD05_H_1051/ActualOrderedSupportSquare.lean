import AD05_H_1051.ActualOrderedSupport
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05H1051
open SC20Actual AD02Reentry1015 AD03Reentry1023
variable {Y : Type} [TopologicalSpace Y] (K : (Singular (Y:=Y)).Subcomplex)
variable {ι : Type} [LinearOrder ι] [WellFoundedLT ι] (U : ι → Set Y)

theorem actual_all_support_square (B : Set Y) (n q : ℕ) :
 actualOrderedSupportForget K U B n q ≫ actualHorizontalHomotopy K U n q =
 actualOrderedSupportHomotopy K U B n q ≫ actualOrderedSupportForget K U B (n+1) q := by
 apply Sigma.hom_ext
 intro l
 apply (supported (actualIntersectionSpecies K U l) B).toSSet.chainComplex_hom_ext
 intro s
 have hh : actualOrderedSupportGenerator K U B l s ≫
   (actualOrderedSupportForget K U B n q ≫ actualHorizontalHomotopy K U n q) =
  actualOrderedSupportGenerator K U B l s ≫
   (actualOrderedSupportHomotopy K U B n q ≫ actualOrderedSupportForget K U B (n+1) q) := by
  rw [←Category.assoc,actual_support_generator_forget,←Category.assoc,actual_support_generator_homotopy,
    actual_row_generator_homotopy]
  split_ifs with h
  · rw [actual_support_generator_forget]
    rfl
  · simp
 simpa only [actualOrderedSupportGenerator,Category.assoc] using hh

theorem actual_all_support_value (B : Set Y) (n q : ℕ) (c : actualOrderedSupportRow K U B n q) :
 (actualHorizontalHomotopy K U n q).hom ((actualOrderedSupportForget K U B n q).hom c) =
 (actualOrderedSupportForget K U B (n+1) q).hom ((actualOrderedSupportHomotopy K U B n q).hom c) :=
 ConcreteCategory.congr_hom (actual_all_support_square K U B n q) c

theorem actual_all_support_range (B : Set Y) (n q : ℕ) :
 Set.MapsTo (actualHorizontalHomotopy K U n q).hom
 (Set.range (actualOrderedSupportForget K U B n q).hom)
 (Set.range (actualOrderedSupportForget K U B (n+1) q).hom) := by
 rintro z ⟨c,rfl⟩
 exact ⟨(actualOrderedSupportHomotopy K U B n q).hom c,(actual_all_support_value K U B n q c).symm⟩

/-- Same simplex-basis support sums, never a physical-union substitute. -/
theorem actual_all_support_sum {J : Type} (t : Finset J) (B : J → Set Y) (n q : ℕ)
 (c : ∀ j, actualOrderedSupportRow K U (B j) n q) :
 (actualHorizontalHomotopy K U n q).hom
  (∑ j ∈ t, (actualOrderedSupportForget K U (B j) n q).hom (c j)) =
 ∑ j ∈ t, (actualOrderedSupportForget K U (B j) (n+1) q).hom
  ((actualOrderedSupportHomotopy K U (B j) n q).hom (c j)) := by
 rw [map_sum]
 apply Finset.sum_congr rfl
 intro j hj
 exact actual_all_support_value K U (B j) n q (c j)
#print axioms actual_all_support_square
#print axioms actual_all_support_value
#print axioms actual_all_support_range
#print axioms actual_all_support_sum
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05H1051
