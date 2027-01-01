import AD05_T_1059.SignedSquarePoint
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
open SC20Actual AD02Reentry1015 AD03Reentry1023 AD05H1051
variable {Y : Type} [TopologicalSpace Y] (K : (Singular (Y:=Y)).Subcomplex)
variable {ι : Type} [LinearOrder ι] (U : ι → Set Y)
theorem actual_total_square_point (N : ℕ) (c : actualTotal K U (N+2)) (a : actualDiagonal N) :
 actualTotalD K U N (actualTotalD K U (N+1) c) a = 0 := by
 let p := a.val.1
 let q := a.val.2
 let b := (actualHorizontalBoundary K U (p+1) q).hom
 let v := (actualVertical K U (p+1) (q+1) q).hom
 let b₁ := (actualHorizontalBoundary K U (p+2) q).hom
 let v₁ := (actualVertical K U (p+2) (q+1) q).hom
 let b₂ := (actualHorizontalBoundary K U (p+1) (q+1)).hom
 let v₂ := (actualVertical K U (p+1) (q+2) (q+1)).hom
 let d := c (actualDiagonalH (actualDiagonalH a))
 let e := c (actualDiagonalV (actualDiagonalH a))
 let f := c (actualDiagonalV (actualDiagonalV a))
 have hh : b (b₁ d) = 0 := ConcreteCategory.congr_hom (actual_horizontal_square K U (p+1) q) d
 have vv : v (v₂ f) = 0 := ConcreteCategory.congr_hom (actual_vertical_square K U (p+1) (q+2) (q+1) q) f
 have hv : b (v₁ e) = v (b₂ e) := (ConcreteCategory.congr_hom (actual_vertical_horizontal K U (p+1) (q+1) q) e).symm
 change b (b₁ d + ((-1 : ℤ)^(p+1)) • v₁ e) + ((-1 : ℤ)^p) • v (b₂ e + ((-1 : ℤ)^p) • v₂ f) = 0
 have hs : (-1 : ℤ)^(p+1) = -((-1 : ℤ)^p) := by rw [pow_succ]; ring
 rw [hs]
 exact signed_square_point b v b₁ v₁ b₂ v₂ d e f ((-1 : ℤ)^p) hh vv hv
theorem actual_total_square (N : ℕ) :
 (actualTotalD K U N).comp (actualTotalD K U (N+1)) = 0 := by
 apply LinearMap.ext
 intro c
 funext a
 exact actual_total_square_point K U N c a
#print axioms actual_total_square_point
#print axioms actual_total_square
#check ChainComplex.of
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
