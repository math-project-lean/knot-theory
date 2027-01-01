import TE03PureShuffleFactorLabelEquiv
import TE03PureShuffleRawFactorTerms
import Mathlib.Data.Fintype.BigOperators

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped BigOperators Simplicial

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW

/-- The actual X class of raw ordinary boundary terms is precisely the
alternating sum of the literal X factor faces followed by shuffling. -/
theorem shuffleXFactorBoundarySubsum (X Y : TopCat.{0}) {p q : ℕ}
    (a : originalSimplex X (p + 1)) (b : originalSimplex Y q) :
    (∑ u : ShuffleXBoundaryLabel (shuffleXBoundaryGrade p q),
        shuffleRawBoundaryTerm X Y (shuffleXBoundaryGrade p q) a b u.val) =
      ∑ i : Fin (p + 2), (-1 : ℤ)^i.val •
        shuffleAtUnits X Y (selectedSimplex X a (SimplexCategory.δ i)) b := by
  calc
    _ = ∑ v : ShuffleWord p q × Fin (p + 2), shuffleXFactorTerm X Y a b v := by
      apply Fintype.sum_equiv (shuffleXBoundaryFaceEquiv p q)
      intro u
      change shuffleRawBoundaryTerm X Y (shuffleXBoundaryGrade p q) a b u.val =
        shuffleXFactorTerm X Y a b (shuffleXRawFactorLabel u)
      exact shuffleXRawFactorTerm_reindex X Y a b u
    _ = ∑ w : ShuffleWord p q, ∑ i : Fin (p + 2), shuffleXFactorTerm X Y a b (w, i) :=
      Fintype.sum_prod_type (shuffleXFactorTerm X Y a b)
    _ = ∑ i : Fin (p + 2), ∑ w : ShuffleWord p q, shuffleXFactorTerm X Y a b (w, i) := by
      apply Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [shuffleXFactorTerm, shuffleAtUnits, Finset.smul_sum]

/-- The actual Y class is the literal alternating Y factor-face sum
with the genuine outer Koszul sign determined by the X degree. -/
theorem shuffleYFactorBoundarySubsum (X Y : TopCat.{0}) {p q : ℕ}
    (a : originalSimplex X p) (b : originalSimplex Y (q + 1)) :
    (∑ u : ShuffleYBoundaryLabel (shuffleYBoundaryGrade p q),
        shuffleRawBoundaryTerm X Y (shuffleYBoundaryGrade p q) a b u.val) =
      (-1 : ℤ)^p • (∑ i : Fin (q + 2), (-1 : ℤ)^i.val •
        shuffleAtUnits X Y a (selectedSimplex Y b (SimplexCategory.δ i))) := by
  calc
    _ = ∑ v : ShuffleWord p q × Fin (q + 2), shuffleYFactorTerm X Y a b v := by
      apply Fintype.sum_equiv (shuffleYBoundaryFaceEquiv p q)
      intro u
      change shuffleRawBoundaryTerm X Y (shuffleYBoundaryGrade p q) a b u.val =
        shuffleYFactorTerm X Y a b (shuffleYRawFactorLabel u)
      exact shuffleYRawFactorTerm_reindex X Y a b u
    _ = ∑ w : ShuffleWord p q, ∑ i : Fin (q + 2), shuffleYFactorTerm X Y a b (w, i) :=
      Fintype.sum_prod_type (shuffleYFactorTerm X Y a b)
    _ = ∑ i : Fin (q + 2), ∑ w : ShuffleWord p q, shuffleYFactorTerm X Y a b (w, i) := by
      apply Finset.sum_comm
    _ = ∑ i : Fin (q + 2), (-1 : ℤ)^p • ((-1 : ℤ)^i.val •
          shuffleAtUnits X Y a (selectedSimplex Y b (SimplexCategory.δ i))) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [shuffleYFactorTerm, shuffleAtUnits, Finset.smul_sum]
    _ = _ := by
      symm
      apply Finset.smul_sum

#print axioms shuffleXFactorBoundarySubsum
#print axioms shuffleYFactorBoundarySubsum
end KnotHolonomy.ContractRevision20261117.SourceForward0306.TE03.PureAW
