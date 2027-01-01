import P026MixedAdjointCalculus

noncomputable section
set_option autoImplicit false
open scoped ContDiff
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedOperatorCalculus
universe u v w
variable {V : Type u} {W : Type v} {X : Type w}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

def realAdjointMap : (V →L[ℝ] W) →L[ℝ] (W →L[ℝ] V) where
  toFun := fun A => ContinuousLinearMap.adjoint A
  map_add' := by intro A B; exact map_add ContinuousLinearMap.adjoint A B
  map_smul' := by intro r A; simp
  cont := ContinuousLinearMap.adjoint.continuous

theorem adjoint_contDiffOn_general {U : Set X} {A : X → V →L[ℝ] W}
    (hA : ContDiffOn ℝ ∞ A U) :
    ContDiffOn ℝ ∞ (fun x => ContinuousLinearMap.adjoint (A x)) U :=
  (realAdjointMap (V := V) (W := W)).contDiff.comp_contDiffOn hA

#print axioms adjoint_contDiffOn_general
end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026MixedOperatorCalculus
