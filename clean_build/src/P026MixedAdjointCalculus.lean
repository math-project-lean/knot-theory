import P026MixedOperatorCalculus

noncomputable section
set_option autoImplicit false
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedOperatorCalculus
universe u v
variable {X : Type u} {H : Type v}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

theorem adjoint_contDiffOn {U : Set X} {A : X → H →L[ℝ] H}
    (hA : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (fun x => ContinuousLinearMap.adjoint (A x)) U :=
  (Window812.gg31RealAdjoint (H := H)).contDiff.comp_contDiffOn hA

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedOperatorCalculus
