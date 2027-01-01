import TE03PureAWBoundaryCommon
import Mathlib.Data.Fintype.Powerset

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped Simplicial BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass

/-- A word of length p+q, represented by exactly the p positions of its X steps.
The complement lists the Y steps. Positions are zero-based. -/
abbrev ShuffleWord (p q : ℕ) :=
  { s : Finset (Fin (p+q)) // s.card = p }

def shuffleYPositions {p q : ℕ} (w : ShuffleWord p q) : Finset (Fin (p+q)) :=
  Finset.univ \ w.val

theorem shuffleYPositions_card {p q : ℕ} (w : ShuffleWord p q) :
    (shuffleYPositions w).card = q := by
  have h := Finset.card_sdiff_add_card_eq_card
    (show w.val ⊆ (Finset.univ : Finset (Fin (p+q))) from Finset.subset_univ _)
  change (shuffleYPositions w).card + w.val.card =
    (Finset.univ : Finset (Fin (p+q))).card at h
  rw [w.property] at h
  simp only [Finset.card_univ, Fintype.card_fin] at h
  omega

/-- Number of steps of the chosen kind among the first k steps. -/
def shufflePrefixCount {n : ℕ} (s : Finset (Fin n)) (k : ℕ) : ℕ :=
  (s.filter (fun i => i.val < k)).card

private theorem shufflePrefixCount_le {n : ℕ} (s : Finset (Fin n)) (k : ℕ) :
    shufflePrefixCount s k ≤ s.card :=
  Finset.card_le_card (Finset.filter_subset _ _)

private theorem shufflePrefixCount_mono {n : ℕ} (s : Finset (Fin n)) :
    Monotone (shufflePrefixCount s) := by
  intro a b hab
  apply Finset.card_le_card
  intro i hi
  rcases Finset.mem_filter.mp hi with ⟨his, hia⟩
  exact Finset.mem_filter.mpr ⟨his, lt_of_lt_of_le hia hab⟩

/-- The first ordinal map of the staircase, selecting the X-prefix vertex. -/
def shuffleLeft {p q : ℕ} (w : ShuffleWord p q) : ⦋p+q⦌ ⟶ ⦋p⦌ :=
  SimplexCategory.mkHom
    ⟨fun j => ⟨shufflePrefixCount w.val j.val, by
        have h := shufflePrefixCount_le w.val j.val
        rw [w.property] at h
        omega⟩,
      fun i j hij => shufflePrefixCount_mono w.val
        (show i.val ≤ j.val from hij)⟩

/-- The second ordinal map of the staircase, selecting the Y-prefix vertex. -/
def shuffleRight {p q : ℕ} (w : ShuffleWord p q) : ⦋p+q⦌ ⟶ ⦋q⦌ :=
  SimplexCategory.mkHom
    ⟨fun j => ⟨shufflePrefixCount (shuffleYPositions w) j.val, by
        have h := shufflePrefixCount_le (shuffleYPositions w) j.val
        rw [shuffleYPositions_card] at h
        omega⟩,
      fun i j hij => shufflePrefixCount_mono (shuffleYPositions w)
        (show i.val ≤ j.val from hij)⟩

/-- The precise Y-before-X inversion count. Each X step contributes the
number of Y steps strictly before it. -/
def shuffleInversions {p q : ℕ} (w : ShuffleWord p q) : ℕ :=
  ∑ i ∈ w.val, shufflePrefixCount (shuffleYPositions w) i.val

def shuffleSign {p q : ℕ} (w : ShuffleWord p q) : ℤ :=
  (-1:ℤ) ^ shuffleInversions w

/-- Pair two actual singular simplices on the same topological simplex
into a genuine singular simplex in the literal TopCat product. -/
def pairOriginalSimplex (X Y : TopCat.{0}) {n : ℕ}
    (a : originalSimplex X n) (b : originalSimplex Y n) :
    originalSimplex (actualProduct X Y) n :=
  (TopCat.toSSetObjEquiv (actualProduct X Y) (Opposite.op ⦋n⦌)).symm
    ((TopCat.toSSetObjEquiv X (Opposite.op ⦋n⦌) a).prodMk
      (TopCat.toSSetObjEquiv Y (Opposite.op ⦋n⦌) b))

theorem pairOriginalSimplex_coordinates (X Y : TopCat.{0}) {n : ℕ}
    (a : originalSimplex X n) (b : originalSimplex Y n) :
    TopCat.toSSetObjEquiv (actualProduct X Y) (Opposite.op ⦋n⦌)
        (pairOriginalSimplex X Y a b) =
      (TopCat.toSSetObjEquiv X (Opposite.op ⦋n⦌) a).prodMk
        (TopCat.toSSetObjEquiv Y (Opposite.op ⦋n⦌) b) := by
  rw [pairOriginalSimplex, Equiv.apply_symm_apply]

/-- The individual staircase term after the two actual affine restrictions. -/
def shuffleSimplex (X Y : TopCat.{0}) {p q : ℕ}
    (a : originalSimplex X p) (b : originalSimplex Y q) (w : ShuffleWord p q) :
    originalSimplex (actualProduct X Y) (p+q) :=
  pairOriginalSimplex X Y
    (selectedSimplex X a (shuffleLeft w))
    (selectedSimplex Y b (shuffleRight w))

/-- The finite signed shuffle on the unit basis pair in the original,
unnormalized rational chains. All words and all resulting simplices count. -/
def shuffleAtUnits (X Y : TopCat.{0}) {p q : ℕ}
    (a : originalSimplex X p) (b : originalSimplex Y q) :
    (chainComplexQ (actualProduct X Y)).X (p+q) := by
  classical
  exact ∑ w : ShuffleWord p q,
    shuffleSign w • originalUnit (actualProduct X Y) (shuffleSimplex X Y a b w)

#print axioms shuffleLeft
#print axioms shuffleRight
#print axioms pairOriginalSimplex_coordinates
#print axioms shuffleAtUnits
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
