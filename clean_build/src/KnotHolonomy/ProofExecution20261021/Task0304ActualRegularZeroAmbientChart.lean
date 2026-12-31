import KnotHolonomy.ProofExecution20261021.Task0304ActualRegularLevelThreeManifold
import Batteries.Tactic.OpenPrivate

open Set Function
open KnotHolonomy.Unknotting
open scoped ContDiff

noncomputable section

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualRegularZeroAmbientChart

open private actual_zero_chart from
  KnotHolonomy.ProofExecution20261021.Task0304ActualRegularLevelThreeManifold

/-- Pointwise ambient-forward chart on the same literal regular zero carrier. -/
theorem actual_regular_zero_ambient_chart :
  ∀ (f : SphereChart.E4 → ℝ) (U : Set SphereChart.E4) (hU : IsOpen U)
  (hf : ContDiffOn ℝ ∞ f U)
  (hdf : ∀ x ∈ U, f x = 0 → fderiv ℝ f x ≠ 0)
  (p : {x : SphereChart.E4 // x ∈ U ∧ f x = 0}),
  ∃ e : OpenPartialHomeomorph {x : SphereChart.E4 // x ∈ U ∧ f x = 0}
      (EuclideanSpace ℝ (Fin 3)),
    p ∈ e.source ∧ e p = 0 ∧
    ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 3) => (e.symm z).val) e.target ∧
    (∀ z ∈ e.target, Injective (fderiv ℝ
      (fun y : EuclideanSpace ℝ (Fin 3) => (e.symm y).val) z)) ∧
    ∃ k : SphereChart.E4 → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ k ∧
      (∀ x ∈ e.source, e x = k x.val) := by
  intro f U hU hf hdf p
  exact actual_zero_chart f U hU hf hdf p

end KnotHolonomy.ProofExecution20261021.Task0304ActualRegularZeroAmbientChart
