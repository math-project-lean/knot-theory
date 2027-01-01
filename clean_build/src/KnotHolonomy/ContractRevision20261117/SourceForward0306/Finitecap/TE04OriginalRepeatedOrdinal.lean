import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.TE04
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.AD07

/-! Exact old ordinal repeated-step factorization, with a direct application
to AD07's genuine normalization on the original continuous simplex. Draft only. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE04.NormalizedProduct

open TE03.PureAW
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass

private theorem predAbove_val_leForm {m : ℕ} (j : Fin (m + 1)) (t : Fin (m + 2)) :
    (j.predAbove t).val = if t.val ≤ j.val then t.val else t.val - 1 := by
  by_cases h : t ≤ j.castSucc
  · rw [Fin.predAbove_of_le_castSucc _ _ h]
    have hv : t.val ≤ j.val := h
    simp [hv]
  · have h' : j.castSucc < t := lt_of_not_ge h
    rw [Fin.predAbove_of_castSucc_lt _ _ h']
    have hv : j.val < t.val := h'
    simp [Nat.not_le_of_gt hv]

private theorem removeRepeatedVertex {m : ℕ} (j : Fin (m + 1)) (t : Fin (m + 2)) :
    j.succ.succAbove (j.predAbove t) = if t = j.succ then j.castSucc else t := by
  by_cases e : t = j.succ
  · subst t
    rw [if_pos rfl]
    apply Fin.ext
    rw [skip_value, predAbove_val_leForm]
    simp only [Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> omega
  · rw [if_neg e]
    apply Fin.ext
    have he : t.val ≠ j.val + 1 := by
      intro h
      apply e
      exact Fin.ext h
    rw [skip_value, predAbove_val_leForm]
    simp only [Fin.val_succ]
    split_ifs <;> omega

/-- Delete the second of the two equal adjacent values, and factor
through the *literal* old degeneracy. This is an ordinal map equality. -/
theorem ordinal_factor_actualDegeneracy {m n : ℕ} (j : Fin (m + 1))
    (f : ⦋m + 1⦌ ⟶ ⦋n⦌) (h : f.toOrderHom j.castSucc = f.toOrderHom j.succ) :
    SimplexCategory.σ j ≫ (SimplexCategory.δ j.succ ≫ f) = f := by
  apply SimplexCategory.Hom.ext
  ext t
  change (f.toOrderHom (j.succ.succAbove (j.predAbove t))).val = (f.toOrderHom t).val
  rw [removeRepeatedVertex]
  by_cases e : t = j.succ
  · rw [if_pos e, e]
    exact congrArg Fin.val h
  · simp only [if_neg e]

/-- Actual degree-m+1 singular generator through σ_j is killed by the
old AD07 projection, independently of any degeneracy of its image vertices. -/
theorem actualAD07_projection_kills_selected_degeneracy (X : TopCat.{0})
    (m : ℕ) (j : Fin (m + 1)) (s : originalSimplex X m) :
    (AD07.actual.p (TopCat.toSSet.obj X)).f (m + 1)
      (originalUnit X (selectedSimplex X s (SimplexCategory.σ j))) = 0 := by
  let U : SSet.{0} := TopCat.toSSet.obj X
  have h := congrArg (fun a : rationalCoefficient ⟶ (U.chainComplex rationalCoefficient).X (m + 1) =>
    a (ULift.up (1 : ℚ))) (AD07.Normalization.degeneracy_on_generator U m j s)
  have h' : AD07.Normalization.degeneracy U m j (originalUnit X s) =
      originalUnit X (selectedSimplex X s (SimplexCategory.σ j)) := h
  rw [← h']
  change ((AD07.Normalization.degeneracy U m j ≫ (AD07.Normalization.p U).f (m + 1))
      (originalUnit X s)) = 0
  rw [AD07.Normalization.p_kills_degeneracy] <;> rfl

theorem actualAD07_projection_kills_repeated_selector (X : TopCat.{0}) {m n : ℕ}
    (s : originalSimplex X n) (j : Fin (m + 1)) (f : ⦋m + 1⦌ ⟶ ⦋n⦌)
    (h : f.toOrderHom j.castSucc = f.toOrderHom j.succ) :
    (AD07.actual.p (TopCat.toSSet.obj X)).f (m + 1)
      (originalUnit X (selectedSimplex X s f)) = 0 := by
  rw [← ordinal_factor_actualDegeneracy j f h, ← selectedSimplex_comp]
  exact actualAD07_projection_kills_selected_degeneracy X m j _

#print axioms ordinal_factor_actualDegeneracy
#print axioms actualAD07_projection_kills_selected_degeneracy
#print axioms actualAD07_projection_kills_repeated_selector

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE04.NormalizedProduct
