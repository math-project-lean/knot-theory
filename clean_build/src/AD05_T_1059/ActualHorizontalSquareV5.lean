import AD05_T_1059.ActualGeneratorZeroV3
import AD05_T_1059.ActualAugmentationVertical
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
open SC20Actual AD02Reentry1015 AD03Reentry1023 AD05H1051
variable {Y : Type} [TopologicalSpace Y] (K : (Singular (Y:=Y)).Subcomplex)
variable {ι : Type} [LinearOrder ι] (U : ι → Set Y)
theorem actual_horizontal_square (n q : ℕ) :
 (actualHorizontalBoundary K U (n+1) q ≫ actualHorizontalBoundary K U n q :
 actualOrderedRow K U (n+2) q ⟶ actualOrderedRow K U n q) =
 (0 : actualOrderedRow K U (n+2) q ⟶ actualOrderedRow K U n q) := by
 apply actual_row_hom_ext K U (n:=n+2) (q:=q)
 intro l s
 rw [actual_double_boundary_generator_zero,comp_zero]
theorem actual_augmentation_horizontal (q : ℕ) :
 actualHorizontalBoundary K U 1 q ≫ actualTotalAugmentation K U q =
 (0 : actualOrderedRow K U 2 q ⟶ (chains (smallSpecies K U)).X q) := by
 unfold actualTotalAugmentation
 rw [←Category.assoc,actual_horizontal_square,zero_comp]
variable [WellFoundedLT ι]
def actualSmallSection (q : ℕ) : (chains (smallSpecies K U)).X q ⟶ actualOrderedRow K U 1 q :=
 actualEmptyRowMap K U q ≫ actualHorizontalHomotopy K U 0 q
theorem actual_small_section (q : ℕ) :
 actualSmallSection K U q ≫ actualTotalAugmentation K U q = 𝟙 _ := by
 unfold actualSmallSection actualTotalAugmentation
 calc
  _ = actualEmptyRowMap K U q ≫ (actualHorizontalHomotopy K U 0 q ≫ actualHorizontalBoundary K U 0 q) ≫ actualRowAugmentationReadback K U q := by simp only [Category.assoc]
  _ = actualEmptyRowMap K U q ≫ actualRowAugmentationReadback K U q := by rw [actual_augmented_row_contraction,Category.id_comp]
  _ = 𝟙 _ := actual_empty_map_readback K U q
#print axioms actual_horizontal_square
#print axioms actual_augmentation_horizontal
#print axioms actualSmallSection
#print axioms actual_small_section
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
