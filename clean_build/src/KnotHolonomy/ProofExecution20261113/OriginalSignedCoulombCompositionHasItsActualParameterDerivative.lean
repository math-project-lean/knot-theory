import KnotHolonomy.ProofExecution20261113.OriginalUnitBallGaugeResidualHasItsActualSignedRows
import KnotHolonomy.ProofExecution20261113.OriginalCoulombParameterFamilyHasItsActualLocalZero

noncomputable section
open Set Filter
open scoped _root_.Topology ContDiff
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 180000

namespace KnotHolonomy.ProofExecution20261113.OriginalSignedCoulombCompositionHasItsActualParameterDerivative

universe u v w z

def ExpectedActualPointwiseOperatorContinuityGivesTheSameOperatorTopology : Prop :=
  ∀ (P : Type u) [TopologicalSpace P]
    (X : Type v) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y : Type w) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (R : P → X →L[ℝ] Y),
    (∀ p : P, ∀ ε > (0 : ℝ), ∃ U ∈ 𝓝 p, ∀ q ∈ U, ∀ x : X,
      ‖R q x - R p x‖ ≤ ε * ‖x‖) → Continuous R

def ExpectedActualResidualCompositionHasItsPartialDerivativeAndLocalZero : Prop :=
  ∀ (P : Type u) [TopologicalSpace P]
    (W : Type v) [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (X : Type w) [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Y : Type z) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (R : P → X →L[ℝ] Y) (a : P → X) (T : X × W → X),
    (∀ p : P, ∀ ε > (0 : ℝ), ∃ U ∈ 𝓝 p, ∀ q ∈ U, ∀ x : X,
      ‖R q x - R p x‖ ≤ ε * ‖x‖) →
    Continuous a → ContDiff ℝ ∞ T →
    let F := fun p ξ => R p (T (a p, ξ))
    let D := fun p ξ =>
      (R p).comp ((fderiv ℝ T (a p, ξ)).comp (ContinuousLinearMap.inr ℝ X W))
    Continuous (fun p : P × W => F p.1 p.2) ∧
    Continuous (fun p : P × W => D p.1 p.2) ∧
    (∀ p ξ, HasFDerivAt (F p) (D p ξ) ξ) ∧
    ∀ (t : P) (K : Y →L[ℝ] W) (ε : ℝ),
      F t 0 = 0 →
      (D t 0).comp K = ContinuousLinearMap.id ℝ Y →
      K.comp (D t 0) = ContinuousLinearMap.id ℝ W →
      0 < ε →
      ∃ (U : Set P) (r : ℝ), IsOpen U ∧ t ∈ U ∧ 0 < r ∧ r < ε ∧
        ∃ s : U → W, Continuous s ∧
          (∀ p : U, (p : P) = t → s p = 0) ∧ (∀ p : U, ‖s p‖ ≤ r) ∧
          (∀ p : U, F p (s p) = 0) ∧
          (∀ (p : U) ξ, ‖ξ‖ ≤ r → F p ξ = 0 → ξ = s p) ∧
          ∀ p : U, ‖s p‖ ≤ 2 * ‖K (F p 0)‖


theorem the_same_pointwise_operator_estimate_gives_its_operator_continuity :
    ExpectedActualPointwiseOperatorContinuityGivesTheSameOperatorTopology.{u, v, w} := by
  intro P _ X _ _ Y _ _ R hR
  apply continuous_iff_continuousAt.mpr
  intro p
  apply Metric.continuousAt_iff'.mpr
  intro ε hε
  obtain ⟨U, hU, hbound⟩ := hR p (ε / 2) (half_pos hε)
  filter_upwards [hU] with q hq
  rw [dist_eq_norm]
  have hnorm : ‖R q - R p‖ ≤ ε / 2 :=
    (R q - R p).opNorm_le_bound (half_pos hε).le (hbound q hq)
  exact hnorm.trans_lt (half_lt_self hε)

theorem the_same_signed_residual_composition_has_its_parameter_derivative_and_local_zero :
    ExpectedActualResidualCompositionHasItsPartialDerivativeAndLocalZero.{u, v, w, z} := by
  intro P _ W _ _ _ X _ _ Y _ _ R a T hR ha hT F D
  have hOp : Continuous R :=
    the_same_pointwise_operator_estimate_gives_its_operator_continuity P X Y R hR
  have hRPair : Continuous (fun p : P × W => R p.1) :=
    hOp.comp continuous_fst
  have haPair : Continuous (fun p : P × W => (a p.1, p.2)) :=
    (ha.comp continuous_fst).prodMk continuous_snd
  have hF : Continuous (fun p : P × W => F p.1 p.2) :=
    hRPair.clm_apply (hT.continuous.comp haPair)
  have hDerivativeT : Continuous (fderiv ℝ T) :=
    hT.continuous_fderiv (by simp)
  have hInr : Continuous (fun _ : P × W => ContinuousLinearMap.inr ℝ X W) :=
    continuous_const
  have hD : Continuous (fun p : P × W => D p.1 p.2) :=
    hRPair.clm_comp ((hDerivativeT.comp haPair).clm_comp hInr)
  have hDerivative : ∀ p ξ, HasFDerivAt (F p) (D p ξ) ξ := by
    intro p ξ
    have hSlice : HasFDerivAt (fun η : W => (a p, η))
        (ContinuousLinearMap.inr ℝ X W) ξ := by
      simpa only [ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] using
        ((ContinuousLinearMap.inr ℝ X W).hasFDerivAt (x := ξ)).const_add (a p, 0)
    have hTAt : HasFDerivAt T (fderiv ℝ T (a p, ξ)) (a p, ξ) :=
      (hT.differentiable (by simp) (a p, ξ)).hasFDerivAt
    exact (R p).hasFDerivAt.comp ξ (hTAt.comp ξ hSlice)
  refine ⟨hF, hD, hDerivative, ?_⟩
  intro t K ε hZero hRight hLeft hε
  simpa only [sub_zero] using
    OriginalCoulombParameterFamilyHasItsActualLocalZero.the_same_actual_parameter_family_has_its_local_zero_with_the_same_inverse
      P W Y F D hF hD hDerivative t 0 K ε hZero hRight hLeft hε

#print axioms the_same_pointwise_operator_estimate_gives_its_operator_continuity
#print axioms the_same_signed_residual_composition_has_its_parameter_derivative_and_local_zero

end KnotHolonomy.ProofExecution20261113.OriginalSignedCoulombCompositionHasItsActualParameterDerivative
