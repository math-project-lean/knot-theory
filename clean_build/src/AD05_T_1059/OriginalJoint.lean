import AD05_H_1051.ActualBoundedHAggregate
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
open SC20Actual AD02Reentry1015 AD03Reentry1023 AD05H1051
/-- Original H joint for T only; same ordered intersection rows. -/
theorem original_H_joint {Y : Type} [TopologicalSpace Y]
 (K : (Singular (Y:=Y)).Subcomplex) {m : ℕ} (U : Fin m → Set Y) (p q : ℕ) :
 actualHorizontalHomotopy K U (p+1) q ≫ actualHorizontalBoundary K U (p+1) q +
 actualHorizontalBoundary K U p q ≫ actualHorizontalHomotopy K U p q = 𝟙 _ :=
 actual_all_horizontal_contraction K U p q
#print axioms original_H_joint
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
