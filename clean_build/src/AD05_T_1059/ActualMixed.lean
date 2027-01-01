import AD05_T_1059.ActualVerticalV5
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
open SC20Actual AD02Reentry1015 AD03Reentry1023 AD05H1051
variable {Y : Type} [TopologicalSpace Y] (K : (Singular (Y:=Y)).Subcomplex)
variable {ι : Type} [LinearOrder ι] (U : ι → Set Y)
theorem actual_vertical_horizontal (n p q : ℕ) :
 actualHorizontalBoundary K U n p ≫ actualVertical K U n p q =
 actualVertical K U (n+1) p q ≫ actualHorizontalBoundary K U n q := by
 apply Sigma.hom_ext
 intro l
 change Sigma.ι (fun e : actualOrderedLabels (ι:=ι) (n+1) => (chains (actualIntersectionSpecies K U e)).X p) l ≫
  (actualHorizontalBoundary K U n p ≫ actualVertical K U n p q) =
  Sigma.ι (fun e : actualOrderedLabels (ι:=ι) (n+1) => (chains (actualIntersectionSpecies K U e)).X p) l ≫
  (actualVertical K U (n+1) p q ≫ actualHorizontalBoundary K U n q)
 rw [← Category.assoc,← Category.assoc]
 unfold actualHorizontalBoundary actualVertical
 rw [Sigma.ι_comp_desc,Sigma.ι_comp_desc]
 simp only [Preadditive.sum_comp,Preadditive.zsmul_comp,Category.assoc,Sigma.ι_comp_desc,
  Preadditive.comp_sum,Preadditive.comp_zsmul]
 apply Finset.sum_congr rfl
 intro j hj
 rw [←Category.assoc,actual_face_vertical,Category.assoc]
#print axioms actual_vertical_horizontal
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
