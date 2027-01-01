import P009RelativeNaturality

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P009Relative
open SC20Actual AD02Reentry1015 AD03Reentry1023 AD05H1051 AD05T1059

variable {Y : Type} [TopologicalSpace Y]
variable {K L : (Singular (Y:=Y)).Subcomplex}
variable {ι : Type} [LinearOrder ι] [WellFoundedLT ι] (U : ι → Set Y)

theorem intersection_min_natural (h : K ≤ L) {n q : ℕ}
    (l : actualOrderedLabels (ι:=ι) n)
    (s : (actualIntersectionSpecies K U l).toSSet.obj (Opposite.op ⦋q⦌)) :
    actualIntersectionMin K U q l s =
      actualIntersectionMin L U q l ⟨s.val, intersectionLE U h l _ s.property⟩ := by
  apply le_antisymm
  · exact actualLeastIndex_le K U q (actualSmallOfIntersection K U q l s) _
      (actualLeastIndex_mem L U q
        (actualSmallOfIntersection L U q l ⟨s.val, intersectionLE U h l _ s.property⟩))
  · exact actualLeastIndex_le L U q
      (actualSmallOfIntersection L U q l ⟨s.val, intersectionLE U h l _ s.property⟩) _
      (actualLeastIndex_mem K U q (actualSmallOfIntersection K U q l s))

theorem rowInclusion_homotopy (h : K ≤ L) (n q : ℕ) :
    rowInclusion U h n q ≫ actualHorizontalHomotopy L U n q =
      actualHorizontalHomotopy K U n q ≫ rowInclusion U h (n+1) q := by
  apply actual_row_hom_ext K U
  intro l s
  rw [← Category.assoc, row_generator_inclusion, actual_row_generator_homotopy,
    ← Category.assoc, actual_row_generator_homotopy]
  let t : (actualIntersectionSpecies L U l).toSSet.obj (Opposite.op ⦋q⦌) :=
    ⟨s.val, intersectionLE U h l _ s.property⟩
  have hm : actualIntersectionMin K U q l s = actualIntersectionMin L U q l t :=
    intersection_min_natural U h l s
  by_cases hs : ∀ j, actualIntersectionMin K U q l s ≠ l j
  · have ht : ∀ j, actualIntersectionMin L U q l t ≠ l j := by rwa [← hm]
    rw [dif_pos hs, dif_pos ht, row_generator_inclusion]
    apply actual_row_generator_congr L U
    · ext j
      cases j using Fin.cases with
      | zero => exact hm.symm
      | succ j => rfl
    · rfl
  · have ht : ¬ ∀ j, actualIntersectionMin L U q l t ≠ l j := by rwa [← hm]
    rw [dif_neg hs, dif_neg ht, zero_comp]

/-- These are the literal cokernels of the original support-species row inclusions. -/
abbrev relativeRow (h : K ≤ L) (n q : ℕ) : ModuleCat ℚ :=
  cokernel (rowInclusion U h n q)

def relativeHorizontal (h : K ≤ L) (n q : ℕ) :
    relativeRow U h (n+1) q ⟶ relativeRow U h n q :=
  cokernel.map (rowInclusion U h (n+1) q) (rowInclusion U h n q)
    (actualHorizontalBoundary K U n q) (actualHorizontalBoundary L U n q)
      (rowInclusion_horizontal U h n q)

def relativeHorizontalHomotopy (h : K ≤ L) (n q : ℕ) :
    relativeRow U h n q ⟶ relativeRow U h (n+1) q :=
  cokernel.map (rowInclusion U h n q) (rowInclusion U h (n+1) q)
    (actualHorizontalHomotopy K U n q) (actualHorizontalHomotopy L U n q)
      (rowInclusion_homotopy U h n q)

@[reassoc] theorem relativeHorizontal_π (h : K ≤ L) (n q : ℕ) :
    cokernel.π (rowInclusion U h (n+1) q) ≫ relativeHorizontal U h n q =
      actualHorizontalBoundary L U n q ≫ cokernel.π (rowInclusion U h n q) :=
  cokernel.π_desc _ _ _

@[reassoc] theorem relativeHorizontalHomotopy_π (h : K ≤ L) (n q : ℕ) :
    cokernel.π (rowInclusion U h n q) ≫ relativeHorizontalHomotopy U h n q =
      actualHorizontalHomotopy L U n q ≫ cokernel.π (rowInclusion U h (n+1) q) :=
  cokernel.π_desc _ _ _

theorem relative_horizontal_contraction (h : K ≤ L) (n q : ℕ) :
    relativeHorizontalHomotopy U h (n+1) q ≫ relativeHorizontal U h (n+1) q +
      relativeHorizontal U h n q ≫ relativeHorizontalHomotopy U h n q = 𝟙 _ := by
  apply (cancel_epi (cokernel.π (rowInclusion U h (n+1) q))).mp
  rw [Preadditive.comp_add, Category.comp_id,
    relativeHorizontalHomotopy_π_assoc, relativeHorizontal_π,
    relativeHorizontal_π_assoc, relativeHorizontalHomotopy_π,
    ← Category.assoc, ← Category.assoc, ← Preadditive.add_comp,
    actual_all_horizontal_contraction, Category.id_comp]

theorem relative_augmented_horizontal_contraction (h : K ≤ L) (q : ℕ) :
    relativeHorizontalHomotopy U h 0 q ≫ relativeHorizontal U h 0 q = 𝟙 _ := by
  apply (cancel_epi (cokernel.π (rowInclusion U h 0 q))).mp
  rw [relativeHorizontalHomotopy_π_assoc, relativeHorizontal_π,
    ← Category.assoc, actual_augmented_row_contraction, Category.id_comp, Category.comp_id]

#print axioms intersection_min_natural
#print axioms relative_horizontal_contraction
#print axioms relative_augmented_horizontal_contraction

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P009Relative
