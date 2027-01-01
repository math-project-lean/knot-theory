import AD05_T_1059.ActualHorizontalSquareV5
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
open SC20Actual AD02Reentry1015 AD03Reentry1023 AD05H1051
/-- Non-augmented nonnegative diagonal, not the additional small column. -/
def actualDiagonal (N : ℕ) := {a : ℕ × ℕ // a.1+a.2=N}
def actualDiagonalEquiv (N : ℕ) : actualDiagonal N ≃ Fin (N+1) where
 toFun a := ⟨a.val.1,by have h := a.property; omega⟩
 invFun i := ⟨(i.val,N-i.val),by have h := i.isLt; omega⟩
 left_inv a := by apply Subtype.ext; apply Prod.ext; rfl; have h := a.property; dsimp; omega
 right_inv i := by rfl
instance (N : ℕ) : Fintype (actualDiagonal N) := Fintype.ofEquiv (Fin (N+1)) (actualDiagonalEquiv N).symm
instance (N : ℕ) : DecidableEq (actualDiagonal N) := inferInstanceAs (DecidableEq {a : ℕ × ℕ // a.1+a.2=N})
def actualDiagonalH {N : ℕ} (a : actualDiagonal N) : actualDiagonal (N+1) :=
 ⟨(a.val.1+1,a.val.2),by have h := a.property; omega⟩
def actualDiagonalV {N : ℕ} (a : actualDiagonal N) : actualDiagonal (N+1) :=
 ⟨(a.val.1,a.val.2+1),by have h := a.property; omega⟩
variable {Y : Type} [TopologicalSpace Y] (K : (Singular (Y:=Y)).Subcomplex)
variable {ι : Type} [LinearOrder ι] (U : ι → Set Y)
/-- Finite product presentation of the genuine finite diagonal direct sum. -/
abbrev actualTotal (N : ℕ) := (a : actualDiagonal N) → actualOrderedRow K U (a.val.1+1) a.val.2
theorem actual_total_finite_decomposition (N : ℕ) (c : actualTotal K U N) :
 (∑ a : actualDiagonal N, Pi.single a (c a)) = c := by
 ext b
 simp
#print axioms actualDiagonalEquiv
#print axioms actual_total_finite_decomposition
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
