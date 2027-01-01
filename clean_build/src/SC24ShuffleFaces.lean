import SC24SimplexNaturality
import SC24TopPrismIntegral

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

theorem original_shuffle_valid (A : List ℕ) (hA : A ∈ subsets 4) :
    Valid 4 4 (shuffleCell 4 A) := by
  have h : ∀ B ∈ subsets 4, Valid 4 4 (shuffleCell 4 B) := by decide
  exact h A hA

theorem original_shuffle_length (A : List ℕ) (hA : A ∈ subsets 4) : A.length ≤ 4 := by
  have h : ∀ B ∈ subsets 4, B.length ≤ 4 := by decide
  exact h A hA

theorem original_shuffle_horizontal_le (A : List ℕ) (hA : A ∈ subsets 4)
    (i : Fin 5) : horizontalBefore A i.val ≤ A.length ∧ horizontalBefore A i.val ≤ i.val := by
  have h : ∀ B ∈ subsets 4, ∀ j : Fin 5,
      horizontalBefore B j.val ≤ B.length ∧ horizontalBefore B j.val ≤ j.val := by decide
  exact h A hA i

def cutFront (r : ℕ) (hr : r ≤ 4) : ⦋r⦌ ⟶ ⦋4⦌ :=
  SimplexCategory.mkHom
    { toFun := fun i => ⟨i.val, by omega⟩
      monotone' := fun _ _ h => h }

def cutBack (r : ℕ) (hr : r ≤ 4) : ⦋4-r⦌ ⟶ ⦋4⦌ :=
  SimplexCategory.mkHom
    { toFun := fun i => ⟨r+i.val, by omega⟩
      monotone' := fun _ _ h => Nat.add_le_add_left h r }

def shuffleLeft (A : List ℕ) (hA : A ∈ subsets 4) : ⦋4⦌ ⟶ ⦋A.length⦌ :=
  SimplexCategory.mkHom
    { toFun := fun i => ⟨horizontalBefore A i.val,
        Nat.lt_succ_of_le (original_shuffle_horizontal_le A hA i).1⟩
      monotone' := by
        have h : ∀ B ∈ subsets 4, ∀ i j : Fin 5, i ≤ j →
            horizontalBefore B i.val ≤ horizontalBefore B j.val := by decide
        exact h A hA }

def shuffleRight (A : List ℕ) (hA : A ∈ subsets 4) : ⦋4⦌ ⟶ ⦋4-A.length⦌ :=
  SimplexCategory.mkHom
    { toFun := fun i => ⟨i.val-horizontalBefore A i.val, by
        have h : ∀ B ∈ subsets 4, ∀ j : Fin 5,
          j.val-horizontalBefore B j.val ≤ 4-B.length := by decide
        exact Nat.lt_succ_of_le (h A hA i)⟩
      monotone' := by
        have h : ∀ B ∈ subsets 4, ∀ i j : Fin 5, i ≤ j →
            i.val-horizontalBefore B i.val ≤ j.val-horizontalBefore B j.val := by decide
        exact h A hA }

theorem shuffle_left_factor (A : List ℕ) (hA : A ∈ subsets 4) :
    cellMap 4 4 (shuffleCell 4 A) (original_shuffle_valid A hA) false =
      shuffleLeft A hA ≫ cutFront A.length (original_shuffle_length A hA) := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  apply Fin.ext
  simp [cellMap,shuffleCell,coord,shuffleLeft,cutFront]

theorem shuffle_right_factor (A : List ℕ) (hA : A ∈ subsets 4) :
    cellMap 4 4 (shuffleCell 4 A) (original_shuffle_valid A hA) true =
      shuffleRight A hA ≫ cutBack A.length (original_shuffle_length A hA) := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  apply Fin.ext
  simp only [cellMap,shuffleCell,coord,List.getElem_map,List.getElem_range,ite_true]
  change A.length+i.val-horizontalBefore A i.val = A.length+(i.val-horizontalBefore A i.val)
  have h := (original_shuffle_horizontal_le A hA i).2
  omega

theorem realize_shuffle_left (S : SSet.{0}) (s : S _⦋4⦌)
    (A : List ℕ) (hA : A ∈ subsets 4) :
    realizeCell S 4 4 s (shuffleCell 4 A) (original_shuffle_valid A hA) false =
      S.map (shuffleLeft A hA).op
        (S.map (cutFront A.length (original_shuffle_length A hA)).op s) := by
  unfold realizeCell
  rw [shuffle_left_factor,op_comp,S.map_comp]
  rfl

theorem realize_shuffle_right (S : SSet.{0}) (s : S _⦋4⦌)
    (A : List ℕ) (hA : A ∈ subsets 4) :
    realizeCell S 4 4 s (shuffleCell 4 A) (original_shuffle_valid A hA) true =
      S.map (shuffleRight A hA).op
        (S.map (cutBack A.length (original_shuffle_length A hA)).op s) := by
  unfold realizeCell
  rw [shuffle_right_factor,op_comp,S.map_comp]
  rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
