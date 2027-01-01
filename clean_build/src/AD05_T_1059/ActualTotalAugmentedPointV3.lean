import AD05_T_1059.ActualTotalComplex
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
open SC20Actual AD02Reentry1015 AD03Reentry1023 AD05H1051
def actualDiagonalZero (N : ℕ) : actualDiagonal N := ⟨(0,N),by simp⟩
variable {Y : Type} [TopologicalSpace Y] (K : (Singular (Y:=Y)).Subcomplex)
variable {ι : Type} [LinearOrder ι] (U : ι → Set Y)
def actualTotalE (N : ℕ) : actualTotal K U N →ₗ[ℚ] (chains (smallSpecies K U)).X N :=
 (actualTotalAugmentation K U N).hom.comp (LinearMap.proj (actualDiagonalZero N))
theorem actual_total_augmentation_point (N : ℕ) (c : actualTotal K U (N+1)) :
 actualTotalE K U N (actualTotalD K U N c) =
 ((chains (smallSpecies K U)).d (N+1) N).hom (actualTotalE K U (N+1) c) := by
 let a := actualDiagonalZero N
 have hb : (actualTotalAugmentation K U N).hom
  ((actualHorizontalBoundary K U 1 N).hom (c (actualDiagonalH a))) = 0 :=
  ConcreteCategory.congr_hom (actual_augmentation_horizontal K U N) (c (actualDiagonalH a))
 have hv : (actualTotalAugmentation K U N).hom
  ((actualVertical K U 1 (N+1) N).hom (c (actualDiagonalV a))) =
  ((chains (smallSpecies K U)).d (N+1) N).hom
   ((actualTotalAugmentation K U (N+1)).hom (c (actualDiagonalV a))) :=
  (ConcreteCategory.congr_hom (actual_augmentation_vertical K U (N+1) N) (c (actualDiagonalV a))).symm
 change (actualTotalAugmentation K U N).hom
  ((actualHorizontalBoundary K U 1 N).hom (c (actualDiagonalH a)) +
   (1 : ℤ) • (actualVertical K U 1 (N+1) N).hom (c (actualDiagonalV a))) = _
 rw [one_smul,(actualTotalAugmentation K U N).hom.map_add,hb,hv,zero_add]
 rfl
#print axioms actualTotalE
#print axioms actual_total_augmentation_point
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
