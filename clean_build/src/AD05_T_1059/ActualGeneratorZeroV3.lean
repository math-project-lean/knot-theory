import AD05_T_1059.ActualDoubleBoundaryGenerator
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
open SC20Actual AD02Reentry1015 AD03Reentry1023 AD05H1051
variable {Y : Type} [TopologicalSpace Y] (K : (Singular (Y:=Y)).Subcomplex)
variable {ι : Type} [LinearOrder ι] (U : ι → Set Y)
theorem actual_double_boundary_generator_zero {n q : ℕ} (l : actualOrderedLabels (ι:=ι) (n+2))
 (s : (actualIntersectionSpecies K U l).toSSet.obj (Opposite.op ⦋q⦌)) :
 actualRowGenerator K U q l s ≫ (actualHorizontalBoundary K U (n+1) q ≫ actualHorizontalBoundary K U n q) =
 (0 : rationalCoeff ⟶ actualOrderedRow K U n q) := by
 rw [actual_double_boundary_generator]
 let G : Fin (n+2) × Fin (n+1) → (rationalCoeff ⟶ actualOrderedRow K U n q) := fun a =>
  actualRowGenerator K U q (actualDeleteLabel (actualDeleteLabel l a.1) a.2)
   ((actualFaceInclusion K U (actualDeleteLabel l a.1) a.2).app (Opposite.op ⦋q⦌)
    ((actualFaceInclusion K U l a.1).app (Opposite.op ⦋q⦌) s))
 have hG : ∀ a, G a = G (deletePairSwap a) := fun a =>
  actual_double_delete_generator K U l s a.1 a.2
 exact double_delete_sum_zero (M:=rationalCoeff ⟶ actualOrderedRow K U n q) (n:=n) G hG
#print axioms actual_double_boundary_generator_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
