import AD05_T_1059.ActualSingleColumnV3
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
open SC20Actual AD02Reentry1015 AD03Reentry1023 AD05H1051
variable {Y : Type} [TopologicalSpace Y] (K : (Singular (Y:=Y)).Subcomplex)
variable {ι : Type} [LinearOrder ι] (U : ι → Set Y)
theorem actual_single_column_lower (N p q r s : ℕ) (ha : p+q=N) (hb : r+s=N)
 (hr : r<p) (x : actualOrderedRow K U (p+2) q) :
 actualTotalD K U N (actualSingleColumn K U N ⟨(p,q),ha⟩ x) ⟨(r,s),hb⟩ = 0 := by
 have hH : actualDiagonalH (⟨(r,s),hb⟩ : actualDiagonal N) ≠ actualDiagonalH (⟨(p,q),ha⟩ : actualDiagonal N) := by
  intro h
  have hh := congrArg (fun z : actualDiagonal (N+1) => z.val.1) h
  change r+1=p+1 at hh
  omega
 have hV : actualDiagonalV (⟨(r,s),hb⟩ : actualDiagonal N) ≠ actualDiagonalH (⟨(p,q),ha⟩ : actualDiagonal N) := by
  intro h
  have hh := congrArg (fun z : actualDiagonal (N+1) => z.val.1) h
  change r=p+1 at hh
  omega
 have hzH := Pi.single_eq_of_ne (M:=fun b : actualDiagonal (N+1) => actualOrderedRow K U (b.val.1+1) b.val.2) hH x
 have hzV := Pi.single_eq_of_ne (M:=fun b : actualDiagonal (N+1) => actualOrderedRow K U (b.val.1+1) b.val.2) hV x
 exact (congrArg₂ (fun y z => (actualHorizontalBoundary K U (r+1) s).hom y +
  ((-1 : ℤ)^r) • (actualVertical K U (r+1) (s+1) s).hom z) hzH hzV).trans
  ((congrArg₂ (fun y z => y + ((-1 : ℤ)^r) • z)
    (actualHorizontalBoundary K U (r+1) s).hom.map_zero
    (actualVertical K U (r+1) (s+1) s).hom.map_zero).trans
   ((congrArg (fun z : actualOrderedRow K U (r+1) s => 0 + z)
     (smul_zero ((-1 : ℤ)^r))).trans (zero_add _)))
variable [WellFoundedLT ι]
theorem actual_single_cycle_fills (N : ℕ) (a : actualDiagonal N)
 (c : actualOrderedRow K U (a.val.1+1) a.val.2)
 (hc : (actualHorizontalBoundary K U a.val.1 a.val.2).hom c = 0) :
 actualTotalD K U N
  (actualSingleColumn K U N a ((actualHorizontalHomotopy K U (a.val.1+1) a.val.2).hom c)) a = c :=
 (actual_single_column_at K U N a _).trans (actual_row_cycle_filler K U a.val.1 a.val.2 c hc)
#print axioms actual_single_column_lower
#print axioms actual_single_cycle_fills
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
