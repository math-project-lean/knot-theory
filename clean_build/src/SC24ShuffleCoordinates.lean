import SC24ShuffleFaces
import SC24ShuffleIntegral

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

def shuffleLeftFor (p : Fin 5) (A : List ℕ) (hA : A ∈ subsets 4)
    (hp : A.length = p.val) : ⦋4⦌ ⟶ ⦋p.val⦌ :=
  SimplexCategory.mkHom
    { toFun := fun i => ⟨horizontalBefore A i.val, by
        have h := (original_shuffle_horizontal_le A hA i).1
        omega⟩
      monotone' := (shuffleLeft A hA).toOrderHom.monotone }

def shuffleRightFor (p : Fin 5) (A : List ℕ) (hA : A ∈ subsets 4)
    (hp : A.length = p.val) : ⦋4⦌ ⟶ ⦋4-p.val⦌ :=
  SimplexCategory.mkHom
    { toFun := fun i => ⟨i.val-horizontalBefore A i.val, by
        have h := ((shuffleRight A hA).toOrderHom i).isLt
        change i.val-horizontalBefore A i.val < 4-A.length+1 at h
        omega⟩
      monotone' := (shuffleRight A hA).toOrderHom.monotone }

theorem shuffle_leftFor_factor (p : Fin 5) (A : List ℕ) (hA : A ∈ subsets 4)
    (hp : A.length = p.val) :
    cellMap 4 4 (shuffleCell 4 A) (original_shuffle_valid A hA) false =
      shuffleLeftFor p A hA hp ≫ cutFront p.val (Nat.le_of_lt_succ p.isLt) := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  apply Fin.ext
  simp [cellMap,shuffleCell,coord,shuffleLeftFor,cutFront]

theorem shuffle_rightFor_factor (p : Fin 5) (A : List ℕ) (hA : A ∈ subsets 4)
    (hp : A.length = p.val) :
    cellMap 4 4 (shuffleCell 4 A) (original_shuffle_valid A hA) true =
      shuffleRightFor p A hA hp ≫ cutBack p.val (Nat.le_of_lt_succ p.isLt) := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  apply Fin.ext
  simp only [cellMap,shuffleCell,coord,List.getElem_map,List.getElem_range,ite_true]
  change A.length+i.val-horizontalBefore A i.val = p.val+(i.val-horizontalBefore A i.val)
  have h := (original_shuffle_horizontal_le A hA i).2
  omega

namespace Euclidean
def pathLeftNLinear (r : ℕ) (A : List ℕ) : IF01.Coordinates 4 →ₗ[ℝ] IF01.Coordinates r where
  toFun z i := ∑ j : Fin 4, if horizontalBefore A (j.val+1) = i.val+1 then z j else 0
  map_add' z w := by
    ext i
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp_all
  map_smul' c z := by ext i; simp [Finset.mul_sum]

def pathRightNLinear (r : ℕ) (A : List ℕ) : IF01.Coordinates 4 →ₗ[ℝ] IF01.Coordinates r where
  toFun z i := ∑ j : Fin 4, if j.val+1-horizontalBefore A (j.val+1) = i.val+1 then z j else 0
  map_add' z w := by
    ext i
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> simp_all
  map_smul' c z := by ext i; simp [Finset.mul_sum]

def pathLeftN (r : ℕ) (A : List ℕ) : IF01.Coordinates 4 →L[ℝ] IF01.Coordinates r :=
  (pathLeftNLinear r A).toContinuousLinearMap
def pathRightN (r : ℕ) (A : List ℕ) : IF01.Coordinates 4 →L[ℝ] IF01.Coordinates r :=
  (pathRightNLinear r A).toContinuousLinearMap
end Euclidean

theorem shuffle_left_coordinate (p : Fin 5) (A : List ℕ) (hA : A ∈ subsets 4)
    (hp : A.length = p.val) (z : IF01.Coordinates 4) :
    simplexCoordinateMap (shuffleLeftFor p A hA hp) z = Euclidean.pathLeftN p.val A z := by
  ext i
  simp [simplexCoordinateMap,baryMap,Fin.tail,Fin.sum_univ_succ,
    shuffleLeftFor,IF03.toBarycentric,Euclidean.pathLeftN,Euclidean.pathLeftNLinear,
    Fin.ext_iff,horizontalBefore]
  rfl

theorem shuffle_right_coordinate (p : Fin 5) (A : List ℕ) (hA : A ∈ subsets 4)
    (hp : A.length = p.val) (z : IF01.Coordinates 4) :
    simplexCoordinateMap (shuffleRightFor p A hA hp) z = Euclidean.pathRightN (4-p.val) A z := by
  ext i
  simp [simplexCoordinateMap,baryMap,Fin.tail,Fin.sum_univ_succ,
    shuffleRightFor,IF03.toBarycentric,Euclidean.pathRightN,Euclidean.pathRightNLinear,
    Fin.ext_iff,horizontalBefore]
  rfl

theorem shuffle_left_derivative (p : Fin 5) (A : List ℕ) (hA : A ∈ subsets 4)
    (hp : A.length = p.val) :
    simplexCoordinateDerivative (shuffleLeftFor p A hA hp) = Euclidean.pathLeftN p.val A := by
  have h := simplexCoordinateMap_hasFDerivAt (shuffleLeftFor p A hA hp) 0
  have he : simplexCoordinateMap (shuffleLeftFor p A hA hp) = Euclidean.pathLeftN p.val A :=
    funext (shuffle_left_coordinate p A hA hp)
  rw [he] at h
  exact h.unique (Euclidean.pathLeftN p.val A).hasFDerivAt

theorem shuffle_right_derivative (p : Fin 5) (A : List ℕ) (hA : A ∈ subsets 4)
    (hp : A.length = p.val) :
    simplexCoordinateDerivative (shuffleRightFor p A hA hp) = Euclidean.pathRightN (4-p.val) A := by
  have h := simplexCoordinateMap_hasFDerivAt (shuffleRightFor p A hA hp) 0
  have he : simplexCoordinateMap (shuffleRightFor p A hA hp) = Euclidean.pathRightN (4-p.val) A :=
    funext (shuffle_right_coordinate p A hA hp)
  rw [he] at h
  exact h.unique (Euclidean.pathRightN (4-p.val) A).hasFDerivAt

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
