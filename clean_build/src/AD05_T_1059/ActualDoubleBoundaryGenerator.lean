import AD05_T_1059.DoubleDeleteSum
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
open SC20Actual AD02Reentry1015 AD03Reentry1023 AD05H1051
variable {Y : Type} [TopologicalSpace Y] (K : (Singular (Y:=Y)).Subcomplex)
variable {ι : Type} [LinearOrder ι] (U : ι → Set Y)
theorem actual_double_boundary_generator {n q : ℕ} (l : actualOrderedLabels (ι:=ι) (n+2))
 (s : (actualIntersectionSpecies K U l).toSSet.obj (Opposite.op ⦋q⦌)) :
 actualRowGenerator K U q l s ≫ (actualHorizontalBoundary K U (n+1) q ≫ actualHorizontalBoundary K U n q) =
 ∑ i : Fin (n+2), ∑ j : Fin (n+1), ((-1 : ℤ)^i.val) • (((-1 : ℤ)^j.val) •
 actualRowGenerator K U q (actualDeleteLabel (actualDeleteLabel l i) j)
 ((actualFaceInclusion K U (actualDeleteLabel l i) j).app (Opposite.op ⦋q⦌)
 ((actualFaceInclusion K U l i).app (Opposite.op ⦋q⦌) s))) := by
 rw [←Category.assoc,actual_row_generator_boundary]
 simp only [Preadditive.sum_comp,Preadditive.zsmul_comp,actual_row_generator_boundary,Finset.smul_sum]
#print axioms actual_double_boundary_generator
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
