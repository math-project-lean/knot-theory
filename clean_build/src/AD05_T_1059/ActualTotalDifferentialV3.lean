import AD05_T_1059.ActualTotalSpaceV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
open SC20Actual AD02Reentry1015 AD03Reentry1023 AD05H1051
variable {Y : Type} [TopologicalSpace Y] (K : (Singular (Y:=Y)).Subcomplex)
variable {ι : Type} [LinearOrder ι] (U : ι → Set Y)
/-- D=horizontal+(-1)^p vertical on genuine nonnegative finite diagonals.
There is no augmentation term in this differential. -/
def actualTotalD (N : ℕ) : actualTotal K U (N+1) →ₗ[ℚ] actualTotal K U N :=
 LinearMap.pi (fun a : actualDiagonal N =>
  (actualHorizontalBoundary K U (a.val.1+1) a.val.2).hom.comp
   (LinearMap.proj (actualDiagonalH a)) +
  ((-1 : ℤ)^a.val.1) • (actualVertical K U (a.val.1+1) (a.val.2+1) a.val.2).hom.comp
   (LinearMap.proj (actualDiagonalV a)))
#print axioms actualTotalD
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
