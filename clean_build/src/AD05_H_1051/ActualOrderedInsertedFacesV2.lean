import AD05_H_1051.ActualOrderedCalculusV3
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05H1051
open SC20Actual AD02Reentry1015 AD03Reentry1023
variable {Y : Type} [TopologicalSpace Y] (K : (Singular (Y:=Y)).Subcomplex)
variable {ι : Type} [LinearOrder ι] [WellFoundedLT ι] (U : ι → Set Y)

abbrev actualInsertLabel {n q : ℕ} (l : actualOrderedLabels (ι:=ι) n)
 (s : (actualIntersectionSpecies K U l).toSSet.obj (Opposite.op ⦋q⦌))
 (h : ∀ j, actualIntersectionMin K U q l s ≠ l j) :=
 actualPrependLabel (actualIntersectionMin K U q l s) l
  (fun j => lt_of_le_of_ne (actual_intersection_min_le K U q l s j) (h j))

abbrev actualFaceSimplex {n q : ℕ} (l : actualOrderedLabels (ι:=ι) (n+1))
 (s : (actualIntersectionSpecies K U l).toSSet.obj (Opposite.op ⦋q⦌)) (j : Fin (n+1)) :=
 (actualFaceInclusion K U l j).app (Opposite.op ⦋q⦌) s

theorem actual_inserted_face_zero {n q : ℕ} (l : actualOrderedLabels (ι:=ι) n)
 (s : (actualIntersectionSpecies K U l).toSSet.obj (Opposite.op ⦋q⦌))
 (h : ∀ j, actualIntersectionMin K U q l s ≠ l j) :
 actualRowGenerator K U q (actualDeleteLabel (actualInsertLabel K U l s h) 0)
  (actualFaceSimplex K U (actualInsertLabel K U l s h) (actualInsertedSimplex K U q l s h) 0) =
 actualRowGenerator K U q l s := by
 apply actual_row_generator_congr K U
 · exact actual_delete_prepend_zero _ _ _
 · rfl

theorem actual_absent_face_absent {n q : ℕ} (l : actualOrderedLabels (ι:=ι) (n+1))
 (s : (actualIntersectionSpecies K U l).toSSet.obj (Opposite.op ⦋q⦌))
 (h : ∀ j, actualIntersectionMin K U q l s ≠ l j) (j : Fin (n+1)) :
 ∀ k, actualIntersectionMin K U q (actualDeleteLabel l j) (actualFaceSimplex K U l s j) ≠
   actualDeleteLabel l j k := by
 intro k
 exact h (j.succAbove k)

theorem actual_inserted_face_succ {n q : ℕ} (l : actualOrderedLabels (ι:=ι) (n+1))
 (s : (actualIntersectionSpecies K U l).toSSet.obj (Opposite.op ⦋q⦌))
 (h : ∀ j, actualIntersectionMin K U q l s ≠ l j) (j : Fin (n+1)) :
 actualRowGenerator K U q (actualDeleteLabel (actualInsertLabel K U l s h) j.succ)
  (actualFaceSimplex K U (actualInsertLabel K U l s h) (actualInsertedSimplex K U q l s h) j.succ) =
 actualRowGenerator K U q (actualDeleteLabel l j) (actualFaceSimplex K U l s j) ≫
  actualHorizontalHomotopy K U n q := by
 rw [actual_row_generator_homotopy,dite_eq_left (actual_absent_face_absent K U l s h j)]
 apply actual_row_generator_congr K U
 · exact actual_delete_prepend_succ _ _ _ j
 · rfl

theorem actual_boundary_then_homotopy {n q : ℕ} (l : actualOrderedLabels (ι:=ι) (n+1))
 (s : (actualIntersectionSpecies K U l).toSSet.obj (Opposite.op ⦋q⦌)) :
 (actualRowGenerator K U q l s ≫ actualHorizontalBoundary K U n q) ≫
  actualHorizontalHomotopy K U n q =
 ∑ j : Fin (n+1), ((-1 : ℤ)^j.val) •
  (actualRowGenerator K U q (actualDeleteLabel l j) (actualFaceSimplex K U l s j) ≫
   actualHorizontalHomotopy K U n q) := by
 rw [actual_row_generator_boundary,Preadditive.sum_comp]
 apply Finset.sum_congr rfl
 intro j hj
 exact Preadditive.zsmul_comp _ _ _
#print axioms actualInsertLabel
#print axioms actualFaceSimplex
#print axioms actual_inserted_face_zero
#print axioms actual_absent_face_absent
#print axioms actual_inserted_face_succ
#print axioms actual_boundary_then_homotopy
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05H1051
