import PD081057LocalGradedRepresentative
import PD081057ShortCycleLift
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set CategoryTheory
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
open DG01 DG01.RationalCap PD03Reentry1024

theorem actual_local_cycle_representative (Y : TopCat.{0}) (K U : Set Y) (p q : ℕ)
    (a : (relQ (subsetPair Y Kᶜ)).X p ⟶ coeff)
    (ha : (relQ (subsetPair Y Kᶜ)).d (p+1) p ≫ a = 0)
    (z : (actualLocalSmallChains Y K U).cycles (p+q)) :
    ∃ w : (awQChains (subsetPair Y U).left).cycles q,
      actualLocalCapMap Y K U p q a ((actualLocalSmallChains Y K U).iCycles (p+q) z) =
        (awQChains (subsetPair Y U).left).iCycles q w ∧
      actualLocalGradedCap Y K U p a ha q
        ((actualLocalSmallChains Y K U).homologyπ (p+q) z) =
          (awQChains (subsetPair Y U).left).homologyπ q w := by
  let C := actualLocalSmallChains Y K U
  let D := awQChains (subsetPair Y U).left
  let L := fun q => actualLocalCapMap Y K U p q a
  have hL := fun q => actual_local_closed_boundary Y K U p q a ha
  have prev (n : ℕ) : (ComplexShape.down ℕ).prev n = n+1 :=
    (ComplexShape.down ℕ).prev_eq' (by simp)
  have next (n : ℕ) : (ComplexShape.down ℕ).next n = n-1 := by
    cases n with
    | zero => exact (ComplexShape.down ℕ).next_eq_self' 0 (by intro k; simp)
    | succ n => exact (ComplexShape.down ℕ).next_eq' (by simp)
  cases q with
  | zero =>
    obtain ⟨w,hw⟩ := actual_short_cycle_lift C D (p+1) p (p-1) 1 0 0
      (prev p) (next p) (prev 0) (next 0) (gradedZeroShortMap C D p L hL) z
    exact ⟨w,hw,actual_local_graded_representative Y K U p 0 a ha z w hw⟩
  | succ q =>
    obtain ⟨w,hw⟩ := actual_short_cycle_lift C D (p+(q+1)+1) (p+(q+1)) (p+q)
      (q+2) (q+1) q (prev _) (by simpa using next (p+(q+1)))
      (prev _) (by simp) (gradedPositiveShortMap C D p L hL q) z
    exact ⟨w,hw,actual_local_graded_representative Y K U p (q+1) a ha z w hw⟩
end KnotHolonomy.ContractRevision20261117.SourceForward0306.PD08Reentry1057
