import SC24CellRealization

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open CategoryTheory
open scoped Simplicial BigOperators
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24.Universal

theorem cellMap_eraseIdx (m k : ℕ) (c : Cell) (hc : Valid m (k+1) c)
    (i : Fin (k+2)) (right : Bool) :
    cellMap m k (c.eraseIdx i.val) (valid_eraseIdx m k c hc i) right =
      SimplexCategory.δ i ≫ cellMap m (k+1) c hc right := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext j
  apply Fin.ext
  change coord right ((c.eraseIdx i.val)[j.val]'_) =
    coord right (c[(i.succAbove j).val]'_)
  rw [List.getElem_eraseIdx]
  by_cases hj : j.val < i.val
  · rw [dif_pos hj]
    have hi : j.castSucc < i := hj
    congr 2
    exact (congrArg Fin.val (Fin.succAbove_of_castSucc_lt i j hi)).symm
  · rw [dif_neg hj]
    have hi : i ≤ j.castSucc := Nat.le_of_not_gt hj
    congr 2
    exact (congrArg Fin.val (Fin.succAbove_of_le_castSucc i j hi)).symm

theorem realizeCell_eraseIdx (S : SSet.{0}) (m k : ℕ) (s : S _⦋m⦌)
    (c : Cell) (hc : Valid m (k+1) c) (i : Fin (k+2)) (right : Bool) :
    realizeCell S m k s (c.eraseIdx i.val) (valid_eraseIdx m k c hc i) right =
      S.map (SimplexCategory.δ i).op (realizeCell S m (k+1) s c hc right) := by
  unfold realizeCell
  rw [cellMap_eraseIdx m k c hc i right, op_comp, S.map_comp]
  rfl

/-- The recursive integral boundary is the ordinary alternating deletion
of each ordered affine vertex. -/
theorem boundaryCell_eq_delete (c : Cell) :
    boundaryCell c = ∑ i ∈ Finset.range c.length,
      (-1 : ℤ)^i • simplex (c.eraseIdx i) := by
  induction c with
  | nil => simp [boundaryCell]
  | cons v c hc =>
    rw [boundaryCell, hc]
    simp only [map_sum, map_zsmul, cone_simplex, List.length_cons]
    rw [Finset.sum_range_succ']
    simp only [pow_zero, List.eraseIdx_zero, one_zsmul,
      List.eraseIdx_cons_succ, pow_succ, mul_neg_one, neg_smul]
    rw [Finset.sum_neg_distrib]
    simp only [List.tail_cons]
    abel

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24.Universal
