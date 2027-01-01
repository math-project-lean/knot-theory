import SC24CellFaces
import SC24PrismSupport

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

theorem coord_faceVertex (right : Bool) (i : ℕ) (v : Vertex) :
    coord right (faceVertex i v) =
      if coord right v < i then coord right v else coord right v + 1 := by
  cases right <;> rfl

theorem cellMap_mapFace (m k : ℕ) (c : Cell) (hc : Valid m k c)
    (i : Fin (m+2)) (right : Bool) :
    cellMap (m+1) k (c.map (faceVertex i.val)) (valid_mapFace m k c hc i.val) right =
      cellMap m k c hc right ≫ SimplexCategory.δ i := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext j
  apply Fin.ext
  let u : Fin (m+1) := (cellMap m k c hc right).toOrderHom j
  change coord right ((c.map (faceVertex i.val))[j.val]'_) = (i.succAbove u).val
  rw [List.getElem_map,coord_faceVertex]
  change (if u.val < i.val then u.val else u.val+1) = (i.succAbove u).val
  by_cases h : u.castSucc < i
  · rw [if_pos (show u.val < i.val from h)]
    exact (congrArg Fin.val (Fin.succAbove_of_castSucc_lt i u h)).symm
  · rw [if_neg (show ¬ u.val < i.val from h)]
    exact (congrArg Fin.val (Fin.succAbove_of_le_castSucc i u (le_of_not_gt h))).symm

theorem realizeCell_mapFace (S : SSet.{0}) (m k : ℕ)
    (s : S _⦋m+1⦌) (c : Cell) (hc : Valid m k c) (i : Fin (m+2)) (right : Bool) :
    realizeCell S (m+1) k s (c.map (faceVertex i.val))
      (valid_mapFace m k c hc i.val) right =
    realizeCell S m k (S.map (SimplexCategory.δ i).op s) c hc right := by
  unfold realizeCell
  rw [cellMap_mapFace m k c hc i right,op_comp,S.map_comp]
  rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24.Universal
