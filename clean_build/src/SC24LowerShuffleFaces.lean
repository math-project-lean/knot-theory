import SC24SimplexNaturality
import SC24LowerWedgeBase
import SC24CellNaturality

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
variable (l : LowerSplit)

theorem lower_shuffle_valid (A : List ℕ) (hA : A ∈ subsets l.degree) :
    Valid l.degree l.degree (shuffleCell l.degree A) := by
  have h : ∀ B ∈ subsets l.degree, Valid l.degree l.degree (shuffleCell l.degree B) := by cases l <;> decide
  exact h A hA

theorem lower_shuffle_length (A : List ℕ) (hA : A ∈ subsets l.degree) : A.length ≤ l.degree := by
  have h : ∀ B ∈ subsets l.degree, B.length ≤ l.degree := by cases l <;> decide
  exact h A hA

theorem lower_shuffle_horizontal_le (A : List ℕ) (hA : A ∈ subsets l.degree)
    (i : Fin (l.degree+1)) : horizontalBefore A i.val ≤ A.length ∧ horizontalBefore A i.val ≤ i.val := by
  have h : ∀ B ∈ subsets l.degree, ∀ j : Fin (l.degree+1),
      horizontalBefore B j.val ≤ B.length ∧ horizontalBefore B j.val ≤ j.val := by cases l <;> decide
  exact h A hA i

def lowerCutFront (r : ℕ) (hr : r ≤ l.degree) : ⦋r⦌ ⟶ ⦋l.degree⦌ :=
  SimplexCategory.mkHom
    { toFun := fun i => ⟨i.val, by omega⟩
      monotone' := fun _ _ h => h }

def lowerCutBack (r : ℕ) (hr : r ≤ l.degree) : ⦋l.degree-r⦌ ⟶ ⦋l.degree⦌ :=
  SimplexCategory.mkHom
    { toFun := fun i => ⟨r+i.val, by omega⟩
      monotone' := fun _ _ h => Nat.add_le_add_left h r }

def lowerShuffleLeftRaw (A : List ℕ) (hA : A ∈ subsets l.degree) : ⦋l.degree⦌ ⟶ ⦋A.length⦌ :=
  SimplexCategory.mkHom
    { toFun := fun i => ⟨horizontalBefore A i.val,
        Nat.lt_succ_of_le (lower_shuffle_horizontal_le l A hA i).1⟩
      monotone' := by
        have h : ∀ B ∈ subsets l.degree, ∀ i j : Fin (l.degree+1), i ≤ j →
            horizontalBefore B i.val ≤ horizontalBefore B j.val := by cases l <;> decide
        exact h A hA }

def lowerShuffleRightRaw (A : List ℕ) (hA : A ∈ subsets l.degree) : ⦋l.degree⦌ ⟶ ⦋l.degree-A.length⦌ :=
  SimplexCategory.mkHom
    { toFun := fun i => ⟨i.val-horizontalBefore A i.val, by
        have h : ∀ B ∈ subsets l.degree, ∀ j : Fin (l.degree+1),
          j.val-horizontalBefore B j.val ≤ l.degree-B.length := by cases l <;> decide
        exact Nat.lt_succ_of_le (h A hA i)⟩
      monotone' := by
        have h : ∀ B ∈ subsets l.degree, ∀ i j : Fin (l.degree+1), i ≤ j →
            i.val-horizontalBefore B i.val ≤ j.val-horizontalBefore B j.val := by cases l <;> decide
        exact h A hA }

theorem lower_shuffle_left_factor (A : List ℕ) (hA : A ∈ subsets l.degree) :
    cellMap l.degree l.degree (shuffleCell l.degree A) (lower_shuffle_valid l A hA) false =
      lowerShuffleLeftRaw l A hA ≫ lowerCutFront l A.length (lower_shuffle_length l A hA) := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  apply Fin.ext
  simp [cellMap,shuffleCell,coord,lowerShuffleLeftRaw,lowerCutFront]

theorem lower_shuffle_right_factor (A : List ℕ) (hA : A ∈ subsets l.degree) :
    cellMap l.degree l.degree (shuffleCell l.degree A) (lower_shuffle_valid l A hA) true =
      lowerShuffleRightRaw l A hA ≫ lowerCutBack l A.length (lower_shuffle_length l A hA) := by
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  funext i
  apply Fin.ext
  simp only [cellMap,shuffleCell,coord,List.getElem_map,List.getElem_range,ite_true]
  change A.length+i.val-horizontalBefore A i.val = A.length+(i.val-horizontalBefore A i.val)
  have h := (lower_shuffle_horizontal_le l A hA i).2
  omega

theorem realize_lower_shuffle_left (S : SSet.{0}) (s : S _⦋l.degree⦌)
    (A : List ℕ) (hA : A ∈ subsets l.degree) :
    realizeCell S l.degree l.degree s (shuffleCell l.degree A) (lower_shuffle_valid l A hA) false =
      S.map (lowerShuffleLeftRaw l A hA).op
        (S.map (lowerCutFront l A.length (lower_shuffle_length l A hA)).op s) := by
  unfold realizeCell
  rw [lower_shuffle_left_factor l,op_comp,S.map_comp]
  rfl

theorem realize_lower_shuffle_right (S : SSet.{0}) (s : S _⦋l.degree⦌)
    (A : List ℕ) (hA : A ∈ subsets l.degree) :
    realizeCell S l.degree l.degree s (shuffleCell l.degree A) (lower_shuffle_valid l A hA) true =
      S.map (lowerShuffleRightRaw l A hA).op
        (S.map (lowerCutBack l A.length (lower_shuffle_length l A hA)).op s) := by
  unfold realizeCell
  rw [lower_shuffle_right_factor l,op_comp,S.map_comp]
  rfl

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC24
