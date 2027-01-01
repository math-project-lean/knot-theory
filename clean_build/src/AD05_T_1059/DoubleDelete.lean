import AD05_T_1059.DeletePairV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
open SC20Actual AD02Reentry1015 AD03Reentry1023 AD05H1051
theorem deletePair_sign {n : ℕ} (a : Fin (n+2) × Fin (n+1)) :
 (-1 : ℤ)^(a.1.val+a.2.val) +
 (-1 : ℤ)^((deletePairSwap a).1.val+(deletePairSwap a).2.val) = 0 := by
 rcases a with ⟨i,j⟩
 dsimp only [deletePairSwap]
 by_cases h : j.castSucc < i
 · rw [Fin.succAbove_of_castSucc_lt _ _ h,Fin.predAbove_of_castSucc_lt _ _ h]
   simp only [Fin.val_castSucc,Fin.val_pred]
   have hi : 0 < i.val := by change j.val < i.val at h; omega
   have he : i.val+j.val = (j.val+(i.val-1))+1 := by omega
   rw [he,pow_succ]
   ring
 · have hh : i ≤ j.castSucc := le_of_not_gt h
   rw [Fin.succAbove_of_le_castSucc _ _ hh,Fin.predAbove_of_le_castSucc _ _ hh]
   simp only [Fin.val_succ,Fin.coe_castPred]
   have he : j.val+1+i.val = (i.val+j.val)+1 := by omega
   rw [he,pow_succ]
   ring
variable {Y : Type} [TopologicalSpace Y] (K : (Singular (Y:=Y)).Subcomplex)
variable {ι : Type} [LinearOrder ι] (U : ι → Set Y)
theorem actual_double_delete_label {n : ℕ} (l : actualOrderedLabels (ι:=ι) (n+2))
 (i : Fin (n+2)) (j : Fin (n+1)) :
 actualDeleteLabel (actualDeleteLabel l i) j =
 actualDeleteLabel (actualDeleteLabel l (i.succAbove j)) (j.predAbove i) := by
 ext k
 change l (i.succAbove (j.succAbove k)) = l ((i.succAbove j).succAbove ((j.predAbove i).succAbove k))
 rw [Fin.succAbove_succAbove_succAbove_predAbove]
theorem actual_double_delete_generator {n q : ℕ} (l : actualOrderedLabels (ι:=ι) (n+2))
 (s : (actualIntersectionSpecies K U l).toSSet.obj (Opposite.op ⦋q⦌))
 (i : Fin (n+2)) (j : Fin (n+1)) :
 actualRowGenerator K U q (actualDeleteLabel (actualDeleteLabel l i) j)
 ((actualFaceInclusion K U (actualDeleteLabel l i) j).app (Opposite.op ⦋q⦌)
 ((actualFaceInclusion K U l i).app (Opposite.op ⦋q⦌) s)) =
 actualRowGenerator K U q (actualDeleteLabel (actualDeleteLabel l (i.succAbove j)) (j.predAbove i))
 ((actualFaceInclusion K U (actualDeleteLabel l (i.succAbove j)) (j.predAbove i)).app (Opposite.op ⦋q⦌)
 ((actualFaceInclusion K U l (i.succAbove j)).app (Opposite.op ⦋q⦌) s)) := by
 apply actual_row_generator_congr
 · exact actual_double_delete_label l i j
 · rfl
#print axioms deletePair_sign
#print axioms actual_double_delete_label
#print axioms actual_double_delete_generator
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05T1059
