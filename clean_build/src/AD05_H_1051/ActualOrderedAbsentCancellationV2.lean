import AD05_H_1051.ActualOrderedInsertedFacesV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05H1051
open SC20Actual AD02Reentry1015 AD03Reentry1023
variable {Y : Type} [TopologicalSpace Y] (K : (Singular (Y:=Y)).Subcomplex)
variable {ι : Type} [LinearOrder ι] [WellFoundedLT ι] (U : ι → Set Y)

theorem actual_absent_generator_contraction {n q : ℕ}
 (l : actualOrderedLabels (ι:=ι) (n+1))
 (s : (actualIntersectionSpecies K U l).toSSet.obj (Opposite.op ⦋q⦌))
 (h : ∀ j, actualIntersectionMin K U q l s ≠ l j) :
 (actualRowGenerator K U q l s ≫ actualHorizontalHomotopy K U (n+1) q) ≫
   actualHorizontalBoundary K U (n+1) q +
 (actualRowGenerator K U q l s ≫ actualHorizontalBoundary K U n q) ≫
   actualHorizontalHomotopy K U n q = actualRowGenerator K U q l s := by
 have hleft :
  (actualRowGenerator K U q l s ≫ actualHorizontalHomotopy K U (n+1) q) ≫
   actualHorizontalBoundary K U (n+1) q =
  actualRowGenerator K U q l s -
   ∑ j : Fin (n+1), ((-1 : ℤ)^j.val) •
    (actualRowGenerator K U q (actualDeleteLabel l j) (actualFaceSimplex K U l s j) ≫
     actualHorizontalHomotopy K U n q) := by
  rw [actual_row_generator_homotopy,dite_eq_left h,actual_row_generator_boundary,
    actual_alternating_head,actual_inserted_face_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  congr 1
  exact actual_inserted_face_succ K U l s h j
 rw [hleft,actual_boundary_then_homotopy]
 abel

theorem actual_augmented_row_generator {q : ℕ} (l : actualOrderedLabels (ι:=ι) 0)
 (s : (actualIntersectionSpecies K U l).toSSet.obj (Opposite.op ⦋q⦌)) :
 (actualRowGenerator K U q l s ≫ actualHorizontalHomotopy K U 0 q) ≫
 actualHorizontalBoundary K U 0 q = actualRowGenerator K U q l s := by
 have h : ∀ j, actualIntersectionMin K U q l s ≠ l j := fun j => Fin.elim0 j
 rw [actual_row_generator_homotopy,dite_eq_left h,actual_row_generator_boundary,
   actual_alternating_head,actual_inserted_face_zero]
 simp

theorem actual_augmented_row_contraction (q : ℕ) :
 actualHorizontalHomotopy K U 0 q ≫ actualHorizontalBoundary K U 0 q = 𝟙 _ := by
 apply actual_row_hom_ext K U
 intro l s
 simpa only [Category.assoc,Category.comp_id] using actual_augmented_row_generator K U l s
#print axioms actual_absent_generator_contraction
#print axioms actual_augmented_row_generator
#print axioms actual_augmented_row_contraction
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05H1051
