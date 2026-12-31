import KnotHolonomy.ProofExecution20261113.OriginalMetricNormalZeroGraphHasItsActualCriticalValues

noncomputable section

open Set MeasureTheory Matrix
open scoped _root_.Topology ContDiff ENNReal BigOperators
set_option autoImplicit false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalBallMetricChoicesShareTheirActualFirstRows

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V Ball ClosedBall Sphere μ MetricField)

def normalFromGram (g : MetricField) (θ : Sphere) : Fin 4 → ℝ :=
  let x : E4 := θ
  let u := fun i : Fin 4 => x i
  (Real.sqrt (dotProduct u (((g x)⁻¹).mulVec u)))⁻¹ • ((g x)⁻¹).mulVec u

def physicalCoefficientRows (g : MetricField) (ρ : E4 → ℝ) (G : MetricField)
    (n : Sphere → Fin 4 → ℝ) : Prop :=
  ContDiff ℝ ∞ ρ ∧ (∀ i j, ContDiff ℝ ∞ (fun x => G x i j)) ∧
  (∀ x ∈ ClosedBall, 0 < ρ x ∧ ρ x = Real.sqrt (g x).det ∧ G x = ρ x • (g x)⁻¹) ∧
  ∀ θ : Sphere, n θ = normalFromGram g θ

def physicalDelta (ρ : E4 → ℝ) (G : MetricField) (a : Fin 4 → E4 → V)
    (J : Fin 4 → Fin 4 → E4 → V) (x : E4) : V :=
  -(ρ x)⁻¹ • (∑ i : Fin 4, ∑ j : Fin 4, (
    fderiv ℝ (fun z => G z i j) x (S4StereographicMetric.basis i) • a j x +
    G x i j • J i j x))

def ExpectedActualFirstDerivativesAgreeOnClosedBall : Prop :=
  ∀ (f h : E4 → ℝ), ContDiff ℝ ∞ f → ContDiff ℝ ∞ h →
    EqOn f h ClosedBall → EqOn (fderiv ℝ f) (fderiv ℝ h) ClosedBall

def ExpectedActualMetricChoicesShareFirstRowsAndDelta : Prop :=
  ∀ (g : MetricField) (ρ₂ ρ₃ : E4 → ℝ) (G₂ G₃ : MetricField)
    (n₂ n₃ : Sphere → Fin 4 → ℝ),
    physicalCoefficientRows g ρ₂ G₂ n₂ → physicalCoefficientRows g ρ₃ G₃ n₃ →
    EqOn ρ₂ ρ₃ ClosedBall ∧ EqOn G₂ G₃ ClosedBall ∧ n₂ = n₃ ∧
    (∀ i j : Fin 4, EqOn (fderiv ℝ (fun x => G₂ x i j))
      (fderiv ℝ (fun x => G₃ x i j)) ClosedBall) ∧
    ∀ (a₂ a₃ : Fin 4 → E4 → V) (J₂ J₃ : Fin 4 → Fin 4 → E4 → V),
      (∀ j, a₂ j =ᵐ[μ] a₃ j) → (∀ i j, J₂ i j =ᵐ[μ] J₃ i j) →
      physicalDelta ρ₂ G₂ a₂ J₂ =ᵐ[μ] physicalDelta ρ₃ G₃ a₃ J₃

set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

theorem the_same_actual_smooth_rows_have_equal_first_derivatives_on_closed_ball :
    ExpectedActualFirstDerivativesAgreeOnClosedBall := by
  intro f h hf hh hAgree
  have hOpen : EqOn (fderiv ℝ f) (fderiv ℝ h) Ball := by
    intro x hx
    have hGerm : f =ᶠ[𝓝 x] h :=
      Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds hx) fun _ hy =>
        hAgree (Metric.ball_subset_closedBall hy)
    exact hGerm.fderiv_eq
  have hClosure : closure Ball = ClosedBall :=
    closure_ball (0 : E4) (by norm_num : (1 : ℝ) ≠ 0)
  rw [← hClosure]
  exact hOpen.closure (hf.continuous_fderiv (by simp)) (hh.continuous_fderiv (by simp))

theorem the_same_actual_ball_metric_choices_share_their_first_rows_and_delta :
    ExpectedActualMetricChoicesShareFirstRowsAndDelta := by
  intro g ρ₂ ρ₃ G₂ G₃ n₂ n₃ h₂ h₃
  obtain ⟨_, hSmooth₂, hGram₂, hNormal₂⟩ := h₂
  obtain ⟨_, hSmooth₃, hGram₃, hNormal₃⟩ := h₃
  have hρ : EqOn ρ₂ ρ₃ ClosedBall := by
    intro x hx
    exact (hGram₂ x hx).2.1.trans (hGram₃ x hx).2.1.symm
  have hG : EqOn G₂ G₃ ClosedBall := by
    intro x hx
    rw [(hGram₂ x hx).2.2, (hGram₃ x hx).2.2, hρ hx]
  have hn : n₂ = n₃ := funext fun θ => (hNormal₂ θ).trans (hNormal₃ θ).symm
  have hDG (i j : Fin 4) :
      EqOn (fderiv ℝ (fun x => G₂ x i j)) (fderiv ℝ (fun x => G₃ x i j)) ClosedBall :=
    the_same_actual_smooth_rows_have_equal_first_derivatives_on_closed_ball
      _ _ (hSmooth₂ i j) (hSmooth₃ i j)
      (fun _ hx => congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A i j) (hG hx))
  refine ⟨hρ, hG, hn, hDG, ?_⟩
  intro a₂ a₃ J₂ J₃ ha hJ
  have hBall : ∀ᵐ x ∂μ, x ∈ ClosedBall := by
    change ∀ᵐ x ∂(volume : Measure E4).restrict Ball, x ∈ ClosedBall
    exact (ae_restrict_mem Metric.isOpen_ball.measurableSet).mono fun _ hx =>
      Metric.ball_subset_closedBall hx
  have hA : ∀ᵐ x ∂μ, ∀ j : Fin 4, a₂ j x = a₃ j x :=
    Filter.eventually_all.mpr ha
  have hJet : ∀ᵐ x ∂μ, ∀ i j : Fin 4, J₂ i j x = J₃ i j x :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr (hJ i)
  filter_upwards [hBall, hA, hJet] with x hx hAx hJx
  unfold physicalDelta
  rw [hρ hx]
  apply congrArg (fun v : V => -(ρ₃ x)⁻¹ • v)
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hDG i j hx, hG hx, hAx j, hJx i j]

#print axioms the_same_actual_smooth_rows_have_equal_first_derivatives_on_closed_ball
#print axioms the_same_actual_ball_metric_choices_share_their_first_rows_and_delta

end KnotHolonomy.ProofExecution20261113.OriginalBallMetricChoicesShareTheirActualFirstRows
