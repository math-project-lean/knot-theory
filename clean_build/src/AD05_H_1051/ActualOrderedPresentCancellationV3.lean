import AD05_H_1051.ActualOrderedAbsentCancellationV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05H1051
open SC20Actual AD02Reentry1015 AD03Reentry1023
variable {Y : Type} [TopologicalSpace Y] (K : (Singular (Y:=Y)).Subcomplex)
variable {ι : Type} [LinearOrder ι] [WellFoundedLT ι] (U : ι → Set Y)

theorem actual_present_min_first {n q : ℕ} (l : actualOrderedLabels (ι:=ι) (n+1))
 (s : (actualIntersectionSpecies K U l).toSSet.obj (Opposite.op ⦋q⦌))
 (h : ¬ ∀ j, actualIntersectionMin K U q l s ≠ l j) :
 actualIntersectionMin K U q l s = l 0 := by
 classical
 have hh : ∃ j, actualIntersectionMin K U q l s = l j := by
  simpa only [not_forall,not_not] using h
 obtain ⟨j,hj⟩ := hh
 apply le_antisymm (actual_intersection_min_le K U q l s 0)
 rw [hj]
 exact l.monotone (Fin.zero_le j)

theorem actual_present_face_zero_absent {n q : ℕ} (l : actualOrderedLabels (ι:=ι) (n+1))
 (s : (actualIntersectionSpecies K U l).toSSet.obj (Opposite.op ⦋q⦌))
 (hz : actualIntersectionMin K U q l s = l 0) :
 ∀ k, actualIntersectionMin K U q (actualDeleteLabel l 0) (actualFaceSimplex K U l s 0) ≠
   actualDeleteLabel l 0 k := by
 intro k
 change actualIntersectionMin K U q l s ≠ l ((0 : Fin (n+1)).succAbove k)
 have hlt : l 0 < l k.succ := l.strictMono (by simp)
 simpa [hz] using ne_of_lt hlt

theorem actual_present_face_succ_zero {n q : ℕ} (l : actualOrderedLabels (ι:=ι) (n+1))
 (s : (actualIntersectionSpecies K U l).toSSet.obj (Opposite.op ⦋q⦌))
 (hz : actualIntersectionMin K U q l s = l 0) (j : Fin n) :
 actualRowGenerator K U q (actualDeleteLabel l j.succ) (actualFaceSimplex K U l s j.succ) ≫
 actualHorizontalHomotopy K U n q = 0 := by
 have : NeZero n := ⟨by have hj := j.isLt; omega⟩
 have hf : ¬ ∀ k, actualIntersectionMin K U q (actualDeleteLabel l j.succ)
   (actualFaceSimplex K U l s j.succ) ≠ actualDeleteLabel l j.succ k := by
  intro hk
  apply hk 0
  change actualIntersectionMin K U q l s = l (j.succ.succAbove 0)
  simpa using hz
 rw [actual_row_generator_homotopy,dite_eq_right hf]

theorem actual_present_face_zero_returns {n q : ℕ} (l : actualOrderedLabels (ι:=ι) (n+1))
 (s : (actualIntersectionSpecies K U l).toSSet.obj (Opposite.op ⦋q⦌))
 (hz : actualIntersectionMin K U q l s = l 0) :
 actualRowGenerator K U q (actualDeleteLabel l 0) (actualFaceSimplex K U l s 0) ≫
 actualHorizontalHomotopy K U n q = actualRowGenerator K U q l s := by
 rw [actual_row_generator_homotopy,dite_eq_left (actual_present_face_zero_absent K U l s hz)]
 apply actual_row_generator_congr K U
 · ext k
   cases k using Fin.cases with
   | zero => exact hz
   | succ k =>
     change l ((0 : Fin (n+1)).succAbove k) = l k.succ
     simp
 · rfl

theorem actual_present_generator_contraction {n q : ℕ}
 (l : actualOrderedLabels (ι:=ι) (n+1))
 (s : (actualIntersectionSpecies K U l).toSSet.obj (Opposite.op ⦋q⦌))
 (h : ¬ ∀ j, actualIntersectionMin K U q l s ≠ l j) :
 (actualRowGenerator K U q l s ≫ actualHorizontalHomotopy K U (n+1) q) ≫
   actualHorizontalBoundary K U (n+1) q +
 (actualRowGenerator K U q l s ≫ actualHorizontalBoundary K U n q) ≫
   actualHorizontalHomotopy K U n q = actualRowGenerator K U q l s := by
 have hz := actual_present_min_first K U l s h
 rw [actual_row_generator_homotopy,dite_eq_right h,zero_comp,zero_add,
   actual_boundary_then_homotopy,actual_alternating_head,actual_present_face_zero_returns K U l s hz]
 simp_rw [actual_present_face_succ_zero K U l s hz]
 simp

/-- All positive label lengths, on the literal original intersection-chain coproduct. -/
theorem actual_all_horizontal_contraction (n q : ℕ) :
 actualHorizontalHomotopy K U (n+1) q ≫ actualHorizontalBoundary K U (n+1) q +
 actualHorizontalBoundary K U n q ≫ actualHorizontalHomotopy K U n q = 𝟙 _ := by
 apply actual_row_hom_ext K U
 intro l s
 rw [Preadditive.comp_add]
 simp only [←Category.assoc,Category.comp_id]
 by_cases h : ∀ j, actualIntersectionMin K U q l s ≠ l j
 · exact actual_absent_generator_contraction K U l s h
 · exact actual_present_generator_contraction K U l s h
#print axioms actual_present_min_first
#print axioms actual_present_face_zero_absent
#print axioms actual_present_face_succ_zero
#print axioms actual_present_face_zero_returns
#print axioms actual_present_generator_contraction
#print axioms actual_all_horizontal_contraction
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05H1051
