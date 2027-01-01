import AD05_T_1059.ActualRowFillersV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
open SC20Actual AD02Reentry1015 AD03Reentry1023 AD05H1051
variable {Y : Type} [TopologicalSpace Y] (K : (Singular (Y:=Y)).Subcomplex)
variable {ι : Type} [LinearOrder ι] (U : ι → Set Y)
def actualSingleColumn (N : ℕ) (a : actualDiagonal N)
 (x : actualOrderedRow K U (a.val.1+2) a.val.2) : actualTotal K U (N+1) :=
 Pi.single (M:=fun b : actualDiagonal (N+1) => actualOrderedRow K U (b.val.1+1) b.val.2)
  (actualDiagonalH a) x
theorem actual_single_column_at (N : ℕ) (a : actualDiagonal N)
 (x : actualOrderedRow K U (a.val.1+2) a.val.2) :
 actualTotalD K U N (actualSingleColumn K U N a x) a =
 (actualHorizontalBoundary K U (a.val.1+1) a.val.2).hom x := by
 have hn : actualDiagonalV a ≠ actualDiagonalH a := by
  intro h
  have hh := congrArg (fun z : actualDiagonal (N+1) => z.val.1) h
  change a.val.1=a.val.1+1 at hh
  omega
 change (actualHorizontalBoundary K U (a.val.1+1) a.val.2).hom
   (Pi.single (M:=fun b : actualDiagonal (N+1) => actualOrderedRow K U (b.val.1+1) b.val.2) (actualDiagonalH a) x (actualDiagonalH a)) +
  ((-1 : ℤ)^a.val.1) • (actualVertical K U (a.val.1+1) (a.val.2+1) a.val.2).hom
   (Pi.single (M:=fun b : actualDiagonal (N+1) => actualOrderedRow K U (b.val.1+1) b.val.2) (actualDiagonalH a) x (actualDiagonalV a)) = _
 have he := Pi.single_eq_same (M:=fun b : actualDiagonal (N+1) => actualOrderedRow K U (b.val.1+1) b.val.2) (actualDiagonalH a) x
 have hz := Pi.single_eq_of_ne (M:=fun b : actualDiagonal (N+1) => actualOrderedRow K U (b.val.1+1) b.val.2) hn x
 exact (congrArg₂ (fun y z => (actualHorizontalBoundary K U (a.val.1+1) a.val.2).hom y +
  ((-1 : ℤ)^a.val.1) • (actualVertical K U (a.val.1+1) (a.val.2+1) a.val.2).hom z) he hz).trans
  ((congrArg (fun z => (actualHorizontalBoundary K U (a.val.1+1) a.val.2).hom x + ((-1 : ℤ)^a.val.1) • z)
    (actualVertical K U (a.val.1+1) (a.val.2+1) a.val.2).hom.map_zero).trans
   ((congrArg (fun z => (actualHorizontalBoundary K U (a.val.1+1) a.val.2).hom x + z)
     (smul_zero ((-1 : ℤ)^a.val.1))).trans (add_zero _)))
theorem actual_single_column_augmentation (N : ℕ) (a : actualDiagonal N)
 (x : actualOrderedRow K U (a.val.1+2) a.val.2) :
 actualTotalE K U (N+1) (actualSingleColumn K U N a x) = 0 := by
 have hn : actualDiagonalZero (N+1) ≠ actualDiagonalH a := by
  intro h
  have hh := congrArg (fun z : actualDiagonal (N+1) => z.val.1) h
  change 0=a.val.1+1 at hh
  omega
 change (actualTotalAugmentation K U (N+1)).hom
  (Pi.single (M:=fun b : actualDiagonal (N+1) => actualOrderedRow K U (b.val.1+1) b.val.2) (actualDiagonalH a) x (actualDiagonalZero (N+1))) = 0
 exact (congrArg (actualTotalAugmentation K U (N+1)).hom
  (Pi.single_eq_of_ne (M:=fun b : actualDiagonal (N+1) => actualOrderedRow K U (b.val.1+1) b.val.2) hn x)).trans
  (actualTotalAugmentation K U (N+1)).hom.map_zero
#print axioms actualSingleColumn
#print axioms actual_single_column_at
#print axioms actual_single_column_augmentation
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
