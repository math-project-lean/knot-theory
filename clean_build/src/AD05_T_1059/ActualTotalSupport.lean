import AD05_T_1059.ActualSupportHorizontal
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
open SC20Actual AD02Reentry1015 AD03Reentry1023 AD05H1051
variable {Y : Type} [TopologicalSpace Y] (K : (Singular (Y:=Y)).Subcomplex)
variable {ι : Type} [LinearOrder ι] (U : ι → Set Y) (B : Set Y)
abbrev actualTotalSupport (N : ℕ) := ∀ a : actualDiagonal N,
 actualOrderedSupportRow K U B (a.val.1+1) a.val.2
def actualTotalSupportForget (N : ℕ) : actualTotalSupport K U B N →ₗ[ℚ] actualTotal K U N :=
 LinearMap.pi (fun a => (actualOrderedSupportForget K U B (a.val.1+1) a.val.2).hom.comp (LinearMap.proj a))
def actualTotalSupportD (N : ℕ) : actualTotalSupport K U B (N+1) →ₗ[ℚ] actualTotalSupport K U B N :=
 LinearMap.pi (fun a : actualDiagonal N =>
  (actualSupportBoundary K U B (a.val.1+1) a.val.2).hom.comp (LinearMap.proj (actualDiagonalH a)) +
  ((-1 : ℤ)^a.val.1) • (actualSupportVertical K U B (a.val.1+1) (a.val.2+1) a.val.2).hom.comp (LinearMap.proj (actualDiagonalV a)))
theorem actual_total_support_square (N : ℕ) (c : actualTotalSupport K U B (N+1)) :
 actualTotalD K U N (actualTotalSupportForget K U B (N+1) c) =
 actualTotalSupportForget K U B N (actualTotalSupportD K U B N c) := by
 funext a
 have hh := congrArg (fun f => f.hom (c (actualDiagonalH a)))
  (actual_support_horizontal_square K U B (a.val.1+1) a.val.2)
 have hv := congrArg (fun f => f.hom (c (actualDiagonalV a)))
  (actual_support_vertical_square K U B (a.val.1+1) (a.val.2+1) a.val.2)
 change _ + ((-1 : ℤ)^a.val.1) • _ = (actualOrderedSupportForget K U B (a.val.1+1) a.val.2).hom (_ + ((-1 : ℤ)^a.val.1) • _)
 rw [map_add,map_zsmul]
 exact congrArg₂ (fun x y => x + ((-1 : ℤ)^a.val.1) • y) hh hv
#print axioms actualTotalSupportForget
#print axioms actualTotalSupportD
#print axioms actual_total_support_square
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
