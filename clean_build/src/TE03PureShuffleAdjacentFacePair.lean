import TE03PureShufflePairSelect
import TE03PureShuffleAdjacentSign

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open CategoryTheory
open scoped Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
open KnotHolonomy.Topology.SingularLoopClass

/-- A selector which omits the one changed staircase vertex cannot
distinguish the two adjacent-swapped first-factor ordinal maps. -/
theorem adjacentShuffleLeft_eq {p q r : ℕ}
    (i j : Fin (p+q)) (w : ShuffleWord p q) (adj : j.val = i.val+1)
    (f : ⦋r⦌ ⟶ ⦋p+q⦌) (hf : ∀ t, (f.toOrderHom t).val ≠ i.val+1) :
    f ≫ shuffleLeft (shuffleSwap i j w) = f ≫ shuffleLeft w := by
  apply SimplexCategory.Hom.ext
  ext t
  change shufflePrefixCount (shuffleSwap i j w).val (f.toOrderHom t).val =
    shufflePrefixCount w.val (f.toOrderHom t).val
  exact shuffleSwap_prefix_x_eq i j w adj (f.toOrderHom t).val (hf t)

theorem adjacentShuffleRight_eq {p q r : ℕ}
    (i j : Fin (p+q)) (w : ShuffleWord p q) (adj : j.val = i.val+1)
    (f : ⦋r⦌ ⟶ ⦋p+q⦌) (hf : ∀ t, (f.toOrderHom t).val ≠ i.val+1) :
    f ≫ shuffleRight (shuffleSwap i j w) = f ≫ shuffleRight w := by
  apply SimplexCategory.Hom.ext
  ext t
  change shufflePrefixCount (shuffleYPositions (shuffleSwap i j w)) (f.toOrderHom t).val =
    shufflePrefixCount (shuffleYPositions w) (f.toOrderHom t).val
  exact shuffleSwap_prefix_y_eq i j w adj (f.toOrderHom t).val (hf t)

/-- The two retained vertex paths determine one identical original
singular simplex on the literal product, not just homologous classes. -/
theorem adjacentShuffle_selected_eq (X Y : TopCat.{0}) {p q r : ℕ}
    (a : originalSimplex X p) (b : originalSimplex Y q)
    (i j : Fin (p+q)) (w : ShuffleWord p q) (adj : j.val = i.val+1)
    (f : ⦋r⦌ ⟶ ⦋p+q⦌) (hf : ∀ t, (f.toOrderHom t).val ≠ i.val+1) :
    selectedSimplex (actualProduct X Y) (shuffleSimplex X Y a b (shuffleSwap i j w)) f =
      selectedSimplex (actualProduct X Y) (shuffleSimplex X Y a b w) f := by
  rw [shuffleSimplex_select, shuffleSimplex_select,
    adjacentShuffleLeft_eq i j w adj f hf, adjacentShuffleRight_eq i j w adj f hf]

/-- An unlike-step pair cancels as original chains, before any
normalization, and with the same external face coefficient. -/
theorem adjacentShuffle_selected_terms_cancel (X Y : TopCat.{0}) {p q r : ℕ}
    (a : originalSimplex X p) (b : originalSimplex Y q)
    (i j : Fin (p+q)) (w : ShuffleWord p q) (adj : j.val = i.val+1)
    (hu : (i ∈ w.val ∧ j ∉ w.val) ∨ (i ∉ w.val ∧ j ∈ w.val))
    (f : ⦋r⦌ ⟶ ⦋p+q⦌) (hf : ∀ t, (f.toOrderHom t).val ≠ i.val+1)
    (c : ℤ) :
    shuffleSign (shuffleSwap i j w) • (c • originalUnit (actualProduct X Y)
        (selectedSimplex (actualProduct X Y) (shuffleSimplex X Y a b (shuffleSwap i j w)) f)) +
      shuffleSign w • (c • originalUnit (actualProduct X Y)
        (selectedSimplex (actualProduct X Y) (shuffleSimplex X Y a b w) f)) = 0 := by
  rw [shuffleSign_adjacent_unlike i j w adj hu, adjacentShuffle_selected_eq X Y a b i j w adj f hf,
    neg_smul, neg_add_cancel]

end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
