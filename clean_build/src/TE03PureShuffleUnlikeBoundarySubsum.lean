import TE03PureShuffleUnlikeFaceSum

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped Simplicial BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass

/-- The index of the adjacent pair to the left and right of a literal
interior boundary vertex, without changing the word. -/
def shuffleRawInteriorIndex {p q k : ℕ} (e : p + q = k + 1)
    (d : Fin (k + 2)) (h : 0 < d.val ∧ d.val < k + 1) :
    Fin (p + q - 1) :=
  ⟨d.val - 1, by
    have hlo := h.1
    have hhi := h.2
    omega⟩

/-- The literal boundary label is unlike exactly when the deletion is
interior and its two neighboring steps are unlike. -/
def shuffleRawBoundaryUnlike {p q k : ℕ} (e : p + q = k + 1)
    (v : ShuffleWord p q × Fin (k + 2)) : Prop :=
  ∃ h : 0 < v.2.val ∧ v.2.val < k + 1,
    shuffleUnlikeAt v.1 (shuffleRawInteriorIndex e v.2 h)

abbrev ShuffleUnlikeBoundaryLabel {p q k : ℕ} (e : p + q = k + 1) :=
  {v : ShuffleWord p q × Fin (k + 2) // shuffleRawBoundaryUnlike e v}

instance instFintypeShuffleUnlikeBoundaryLabel {p q k : ℕ} (e : p + q = k + 1) :
    Fintype (ShuffleUnlikeBoundaryLabel e) := by
  classical
  delta ShuffleUnlikeBoundaryLabel
  infer_instance

theorem shuffleUnlikeOmittedVertexInGrade_val {p q k : ℕ} (e : p + q = k + 1)
    (u : ShuffleUnlikeFaceIndex p q) :
    (shuffleUnlikeOmittedVertexInGrade e u).val = u.val.2.val + 1 := by
  change (shuffleUnlikeFaceOmittedVertex u).val = u.val.2.val + 1
  exact shuffleUnlikeFaceOmittedVertex_val u

def shuffleUnlikeBoundaryLabelOf {p q k : ℕ} (e : p + q = k + 1)
    (u : ShuffleUnlikeFaceIndex p q) : ShuffleUnlikeBoundaryLabel e := by
  refine ⟨(u.val.1, shuffleUnlikeOmittedVertexInGrade e u), ?_⟩
  have hv := shuffleUnlikeOmittedVertexInGrade_val e u
  have hi := u.val.2.isLt
  have hin : 0 < (shuffleUnlikeOmittedVertexInGrade e u).val ∧
      (shuffleUnlikeOmittedVertexInGrade e u).val < k + 1 := by
    omega
  refine ⟨hin, ?_⟩
  have hidx : shuffleRawInteriorIndex e (shuffleUnlikeOmittedVertexInGrade e u) hin =
      u.val.2 := by
    apply Fin.ext
    change (shuffleUnlikeOmittedVertexInGrade e u).val - 1 = u.val.2.val
    omega
  change shuffleUnlikeAt u.val.1
    (shuffleRawInteriorIndex e (shuffleUnlikeOmittedVertexInGrade e u) hin)
  rw [hidx]
  exact u.property

theorem shuffleUnlikeBoundaryLabel_interior {p q k : ℕ} (e : p + q = k + 1)
    (v : ShuffleUnlikeBoundaryLabel e) :
    0 < v.val.2.val ∧ v.val.2.val < k + 1 :=
  Exists.elim v.property (fun h _ => h)

def shuffleUnlikeBoundaryLabelToIndex {p q k : ℕ} (e : p + q = k + 1)
    (v : ShuffleUnlikeBoundaryLabel e) : ShuffleUnlikeFaceIndex p q := by
  refine ⟨(v.val.1,
    shuffleRawInteriorIndex e v.val.2 (shuffleUnlikeBoundaryLabel_interior e v)), ?_⟩
  rcases v.property with ⟨h, hu⟩
  exact hu

/-- In each direction, preserve the exact word. On the index, pass
between a position and its following interior vertex via +1 and −1. -/
def shuffleUnlikeBoundaryLabelEquiv {p q k : ℕ} (e : p + q = k + 1) :
    ShuffleUnlikeFaceIndex p q ≃ ShuffleUnlikeBoundaryLabel e where
  toFun := shuffleUnlikeBoundaryLabelOf e
  invFun := shuffleUnlikeBoundaryLabelToIndex e
  left_inv u := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Fin.ext
      change (shuffleUnlikeOmittedVertexInGrade e u).val - 1 = u.val.2.val
      have hv := shuffleUnlikeOmittedVertexInGrade_val e u
      omega
  right_inv v := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · apply Fin.ext
      change (shuffleUnlikeOmittedVertexInGrade e
        (shuffleUnlikeBoundaryLabelToIndex e v)).val = v.val.2.val
      rw [shuffleUnlikeOmittedVertexInGrade_val]
      change v.val.2.val - 1 + 1 = v.val.2.val
      have hv := (shuffleUnlikeBoundaryLabel_interior e v).1
      omega

/-- One actual summand of the literal double boundary expansion. -/
def shuffleRawBoundaryTerm (X Y : TopCat.{0}) {p q k : ℕ} (e : p + q = k + 1)
    (a : originalSimplex X p) (b : originalSimplex Y q)
    (v : ShuffleWord p q × Fin (k + 2)) :
    (chainComplexQ (actualProduct X Y)).X k :=
  shuffleSign v.1 •
    (((-1 : ℤ) ^ v.2.val) •
      originalUnit (actualProduct X Y)
        (selectedSimplex (actualProduct X Y) (shuffleSimplexInGrade X Y e a b v.1)
          (SimplexCategory.δ v.2)))

theorem shuffleUnlikeBoundary_reindex (X Y : TopCat.{0}) {p q k : ℕ}
    (e : p + q = k + 1) (a : originalSimplex X p) (b : originalSimplex Y q) :
    (∑ u : ShuffleUnlikeFaceIndex p q, shuffleUnlikeFaceTerm X Y e a b u) =
      ∑ v : ShuffleUnlikeBoundaryLabel e, shuffleRawBoundaryTerm X Y e a b v.val := by
  apply Fintype.sum_equiv (shuffleUnlikeBoundaryLabelEquiv e)
  intro u
  rfl

/-- Exactly the restricted literal unlike-face subset has total zero. -/
theorem shuffleUnlikeBoundarySubsum_zero (X Y : TopCat.{0}) {p q k : ℕ}
    (e : p + q = k + 1) (a : originalSimplex X p) (b : originalSimplex Y q) :
    (∑ v : ShuffleUnlikeBoundaryLabel e, shuffleRawBoundaryTerm X Y e a b v.val) = 0 :=
  (shuffleUnlikeBoundary_reindex X Y e a b).symm.trans (shuffleUnlikeFaceSum_zero X Y e a b)

#print axioms shuffleUnlikeBoundaryLabelEquiv
#print axioms shuffleUnlikeBoundarySubsum_zero
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
