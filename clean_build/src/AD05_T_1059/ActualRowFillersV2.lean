import AD05_T_1059.ActualTotalSectionV3
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
open SC20Actual AD02Reentry1015 AD03Reentry1023 AD05H1051
variable {Y : Type} [TopologicalSpace Y] (K : (Singular (Y:=Y)).Subcomplex)
variable {ι : Type} [LinearOrder ι] [WellFoundedLT ι] (U : ι → Set Y)
theorem actual_row_cycle_filler (n q : ℕ) (c : actualOrderedRow K U (n+1) q)
 (hc : (actualHorizontalBoundary K U n q).hom c = 0) :
 (actualHorizontalBoundary K U (n+1) q).hom ((actualHorizontalHomotopy K U (n+1) q).hom c) = c := by
 have h := ConcreteCategory.congr_hom (actual_all_horizontal_contraction K U n q) c
 change (actualHorizontalBoundary K U (n+1) q).hom ((actualHorizontalHomotopy K U (n+1) q).hom c) +
  (actualHorizontalHomotopy K U n q).hom ((actualHorizontalBoundary K U n q).hom c) = c at h
 rw [hc,(actualHorizontalHomotopy K U n q).hom.map_zero,add_zero] at h
 exact h
omit [WellFoundedLT ι] in
theorem actual_augmentation_kernel (q : ℕ) (c : actualOrderedRow K U 1 q)
 (hc : (actualTotalAugmentation K U q).hom c = 0) :
 (actualHorizontalBoundary K U 0 q).hom c = 0 := by
 have h := ConcreteCategory.congr_hom (actual_empty_readback_map K U q)
  ((actualHorizontalBoundary K U 0 q).hom c)
 change (actualEmptyRowMap K U q).hom
  ((actualRowAugmentationReadback K U q).hom ((actualHorizontalBoundary K U 0 q).hom c)) =
  (actualHorizontalBoundary K U 0 q).hom c at h
 change (actualRowAugmentationReadback K U q).hom ((actualHorizontalBoundary K U 0 q).hom c) = 0 at hc
 rw [hc,(actualEmptyRowMap K U q).hom.map_zero] at h
 exact h.symm
theorem actual_augmentation_cycle_filler (q : ℕ) (c : actualOrderedRow K U 1 q)
 (hc : (actualTotalAugmentation K U q).hom c = 0) :
 (actualHorizontalBoundary K U 1 q).hom ((actualHorizontalHomotopy K U 1 q).hom c) = c :=
 actual_row_cycle_filler K U 0 q c (actual_augmentation_kernel K U q c hc)
#print axioms actual_row_cycle_filler
#print axioms actual_augmentation_kernel
#print axioms actual_augmentation_cycle_filler
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
