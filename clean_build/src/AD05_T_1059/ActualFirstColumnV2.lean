import AD05_T_1059.ActualCycleColumnV3
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
open SC20Actual AD02Reentry1015 AD03Reentry1023 AD05H1051
theorem actual_diagonal_eq_first {N : ℕ} (a b : actualDiagonal N) (h : a.val.1=b.val.1) : a=b := by
 apply Subtype.ext
 apply Prod.ext h
 have ha := a.property
 have hb := b.property
 omega
variable {Y : Type} [TopologicalSpace Y] (K : (Singular (Y:=Y)).Subcomplex)
variable {ι : Type} [LinearOrder ι] (U : ι → Set Y)
theorem actual_first_column_horizontal_cycle (N : ℕ) (c : actualTotal K U N)
 (hc : actualTotalCycle K U N c) (he : actualTotalE K U N c = 0)
 (a : actualDiagonal N) (hl : actualLowerZero K U N c a.val.1) :
 (actualHorizontalBoundary K U a.val.1 a.val.2).hom (c a) = 0 := by
 rcases a with ⟨⟨p,q⟩,ha⟩
 cases p with
 | zero =>
   have hq : q=N := by omega
   subst q
   exact actual_augmentation_kernel K U N (c (actualDiagonalZero N)) he
 | succ p =>
   have hN : N=p+q+1 := by omega
   cases hN
   apply actual_positive_column_horizontal_cycle K U p q c hc
   exact hl (⟨(p,q+1),by omega⟩ : actualDiagonal (p+q+1)) (by dsimp; omega)
#print axioms actual_diagonal_eq_first
#print axioms actual_first_column_horizontal_cycle
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
