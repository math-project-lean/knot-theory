import SC24LowerShuffleFaces

noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 30000
open Set CategoryTheory Convexity
open scoped Simplicial BigOperators ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
open Universal SC22R1 SC22

def lowerShuffleLeftFor (l : LowerSplit) (A : List ℕ) (hA : A ∈ subsets l.degree)
    (hp : A.length = l.left) : ⦋l.degree⦌ ⟶ ⦋l.left⦌ :=
  SimplexCategory.mkHom
    { toFun := fun i => ⟨horizontalBefore A i.val, by
        have h := (lower_shuffle_horizontal_le l A hA i).1
        omega⟩
      monotone' := (lowerShuffleLeftRaw l A hA).toOrderHom.monotone }

def lowerShuffleRightFor (l : LowerSplit) (A : List ℕ) (hA : A ∈ subsets l.degree)
    (hp : A.length = l.left) : ⦋l.degree⦌ ⟶ ⦋l.degree-l.left⦌ :=
  SimplexCategory.mkHom
    { toFun := fun i => ⟨i.val-horizontalBefore A i.val, by
        have h := ((lowerShuffleRightRaw l A hA).toOrderHom i).isLt
        change i.val-horizontalBefore A i.val < l.degree-A.length+1 at h
        omega⟩
      monotone' := (lowerShuffleRightRaw l A hA).toOrderHom.monotone }

theorem lower_shuffle_leftFor_factor (l : LowerSplit) (A : List ℕ) (hA : A ∈ subsets l.degree)
    (hp : A.length = l.left) :
    cellMap l.degree l.degree (shuffleCell l.degree A) (lower_shuffle_valid l A hA) false =
      lowerShuffleLeftFor l A hA hp ≫ lowerCutFront l l.left (LowerSplit.left_le l) := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  apply Fin.ext
  simp [cellMap,shuffleCell,coord,lowerShuffleLeftFor,lowerCutFront]

theorem lower_shuffle_rightFor_factor (l : LowerSplit) (A : List ℕ) (hA : A ∈ subsets l.degree)
    (hp : A.length = l.left) :
    cellMap l.degree l.degree (shuffleCell l.degree A) (lower_shuffle_valid l A hA) true =
      lowerShuffleRightFor l A hA hp ≫ lowerCutBack l l.left (LowerSplit.left_le l) := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  apply Fin.ext
  simp only [cellMap,shuffleCell,coord,List.getElem_map,List.getElem_range,ite_true]
  change A.length+i.val-horizontalBefore A i.val = l.left+(i.val-horizontalBefore A i.val)
  have h := (lower_shuffle_horizontal_le l A hA i).2
  omega


theorem lower_shuffle_left_coordinate (l : LowerSplit) (A : List ℕ) (hA : A ∈ subsets l.degree)
    (hp : A.length = l.left) (z : IF01.Coordinates l.degree) :
    simplexCoordinateMap (lowerShuffleLeftFor l A hA hp) z = Euclidean.pathLeftDim l.degree l.left A z := by
  ext i
  simp [simplexCoordinateMap,baryMap,Fin.tail,Fin.sum_univ_succ,
    lowerShuffleLeftFor,IF03.toBarycentric,Euclidean.pathLeftDim,Euclidean.pathLeftDimLinear,
    Fin.ext_iff,horizontalBefore]

theorem lower_shuffle_right_coordinate (l : LowerSplit) (A : List ℕ) (hA : A ∈ subsets l.degree)
    (hp : A.length = l.left) (z : IF01.Coordinates l.degree) :
    simplexCoordinateMap (lowerShuffleRightFor l A hA hp) z = Euclidean.pathRightDim l.degree l.right A z := by
  ext i
  simp [simplexCoordinateMap,baryMap,Fin.tail,Fin.sum_univ_succ,
    lowerShuffleRightFor,IF03.toBarycentric,Euclidean.pathRightDim,Euclidean.pathRightDimLinear,
    Fin.ext_iff,horizontalBefore]

theorem lower_shuffle_left_derivative (l : LowerSplit) (A : List ℕ) (hA : A ∈ subsets l.degree)
    (hp : A.length = l.left) :
    simplexCoordinateDerivative (lowerShuffleLeftFor l A hA hp) = Euclidean.pathLeftDim l.degree l.left A := by
  have h := simplexCoordinateMap_hasFDerivAt (lowerShuffleLeftFor l A hA hp) 0
  have he : simplexCoordinateMap (lowerShuffleLeftFor l A hA hp) = Euclidean.pathLeftDim l.degree l.left A :=
    funext (lower_shuffle_left_coordinate l A hA hp)
  rw [he] at h
  exact h.unique (Euclidean.pathLeftDim l.degree l.left A).hasFDerivAt

theorem lower_shuffle_right_derivative (l : LowerSplit) (A : List ℕ) (hA : A ∈ subsets l.degree)
    (hp : A.length = l.left) :
    simplexCoordinateDerivative (lowerShuffleRightFor l A hA hp) = Euclidean.pathRightDim l.degree l.right A := by
  have h := simplexCoordinateMap_hasFDerivAt (lowerShuffleRightFor l A hA hp) 0
  have he : simplexCoordinateMap (lowerShuffleRightFor l A hA hp) = Euclidean.pathRightDim l.degree l.right A :=
    funext (lower_shuffle_right_coordinate l A hA hp)
  rw [he] at h
  exact h.unique (Euclidean.pathRightDim l.degree l.right A).hasFDerivAt

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
