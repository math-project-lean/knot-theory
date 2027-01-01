import AD05_H_1051.ActualOrderedHomotopyV2
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
open Set CategoryTheory CategoryTheory.Limits
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05H1051
open SC20Actual AD02Reentry1015 AD03Reentry1023
variable {Y : Type} [TopologicalSpace Y] (K : (Singular (Y:=Y)).Subcomplex)
variable {ι : Type} [LinearOrder ι] [WellFoundedLT ι] (U : ι → Set Y)

omit [WellFoundedLT ι] in
theorem actual_row_hom_ext {n q : ℕ} {M : ModuleCat ℚ}
 (f g : actualOrderedRow K U n q ⟶ M)
 (h : ∀ l s, actualRowGenerator K U q l s ≫ f = actualRowGenerator K U q l s ≫ g) : f = g := by
 apply Sigma.hom_ext
 intro l
 apply (actualIntersectionSpecies K U l).toSSet.chainComplex_hom_ext
 intro s
 simpa only [actualRowGenerator,Category.assoc] using h l s

omit [WellFoundedLT ι] in
theorem actual_row_generator_congr {n q : ℕ} {l t : actualOrderedLabels (ι:=ι) n}
 (s : (actualIntersectionSpecies K U l).toSSet.obj (Opposite.op ⦋q⦌))
 (u : (actualIntersectionSpecies K U t).toSSet.obj (Opposite.op ⦋q⦌))
 (ht : l = t) (hs : s.val = u.val) :
 actualRowGenerator K U q l s = actualRowGenerator K U q t u := by
 subst t
 have hu : s = u := Subtype.ext hs
 subst u
 rfl

omit [WellFoundedLT ι] in
theorem actual_row_generator_boundary {n q : ℕ} (l : actualOrderedLabels (ι:=ι) (n+1))
 (s : (actualIntersectionSpecies K U l).toSSet.obj (Opposite.op ⦋q⦌)) :
 actualRowGenerator K U q l s ≫ actualHorizontalBoundary K U n q =
 ∑ j : Fin (n+1), ((-1 : ℤ)^j.val) • actualRowGenerator K U q (actualDeleteLabel l j)
  ((actualFaceInclusion K U l j).app (Opposite.op ⦋q⦌) s) := by
 unfold actualRowGenerator
 rw [Category.assoc]
 simp only [actualHorizontalBoundary,Sigma.ι_comp_desc,Preadditive.comp_sum,Preadditive.comp_zsmul]
 apply Finset.sum_congr rfl
 intro j hj
 congr 1
 rw [←Category.assoc,SSet.ι_chainComplexMap_f]

theorem actual_row_generator_homotopy {n q : ℕ} (l : actualOrderedLabels (ι:=ι) n)
 (s : (actualIntersectionSpecies K U l).toSSet.obj (Opposite.op ⦋q⦌)) :
 actualRowGenerator K U q l s ≫ actualHorizontalHomotopy K U n q =
 if h : ∀ j, actualIntersectionMin K U q l s ≠ l j then
  actualRowGenerator K U q
    (actualPrependLabel (actualIntersectionMin K U q l s) l
     (fun j => lt_of_le_of_ne (actual_intersection_min_le K U q l s j) (h j)))
    (actualInsertedSimplex K U q l s h)
 else 0 := by
 simp [actualRowGenerator,actualHorizontalHomotopy,Category.assoc,SSet.ιChainComplex]

theorem actual_face_min {n q : ℕ} (l : actualOrderedLabels (ι:=ι) (n+1))
 (s : (actualIntersectionSpecies K U l).toSSet.obj (Opposite.op ⦋q⦌)) (j : Fin (n+1)) :
 actualIntersectionMin K U q (actualDeleteLabel l j)
  ((actualFaceInclusion K U l j).app (Opposite.op ⦋q⦌) s) = actualIntersectionMin K U q l s := rfl

theorem actual_alternating_head {A : Type*} [AddCommGroup A] (n : ℕ) (f : Fin (n+1) → A) :
 (∑ j : Fin (n+1), ((-1 : ℤ)^j.val) • f j) =
 f 0 - ∑ j : Fin n, ((-1 : ℤ)^j.val) • f j.succ := by
 rw [Fin.sum_univ_succ]
 simp [pow_succ,Finset.sum_neg_distrib,sub_eq_add_neg]
#print axioms actual_row_hom_ext
#print axioms actual_row_generator_congr
#print axioms actual_row_generator_boundary
#print axioms actual_row_generator_homotopy
#print axioms actual_face_min
#print axioms actual_alternating_head
end KnotHolonomy.ContractRevision20261117.SourceForward0306.AD05H1051
