import KnotHolonomy.ProofExecution20261113.OriginalMovingPlateauRetainsItsActualStrongCurvatureMass

noncomputable section
open Set Filter MeasureTheory
open scoped _root_.Topology ENNReal
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.OriginalSampledCoreMassKeepsItsActualPositiveLimit

open OriginalMetricNormalZeroGraphHasItsActualP2Estimate (E4 V)
open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (coordinateTwoSquare)

def ExpectedActualMovingProtectedSetsTransportTheirL1EnergyLimit : Prop :=
  ∀ (K : Set E4) (P : ℕ → Set E4) (PLim : Set E4)
    (f : ℕ → E4 → ℝ) (ℓ : E4 → ℝ),
    let ν : Measure E4 := volume.restrict K
    (∀ n, MeasurableSet (P n) ∧ P n ⊆ K) → MeasurableSet PLim → PLim ⊆ K →
    (∀ᵐ x ∂ν, ∀ᶠ n in atTop, x ∈ P n ↔ x ∈ PLim) →
    (∀ n, Integrable (f n) ν) → Integrable ℓ ν →
    Tendsto (fun n => ∫ x, ‖f n x - ℓ x‖ ∂ν) atTop (𝓝 0) →
    Tendsto (fun n => ∫ x in P n, f n x) atTop (𝓝 (∫ x in PLim, ℓ x))

def ExpectedActualSampledBallMassKeepsItsPositiveNativeLimit : Prop :=
  ∀ (K : Set E4) (u : ℕ → E4) (uLim : E4) (r β : ℝ)
    (f : ℕ → E4 → ℝ) (F : E4 → Fin 4 → Fin 4 → V),
    let ν : Measure E4 := volume.restrict K
    let P := fun n => Metric.closedBall (u n) r
    let PLim := Metric.closedBall uLim r
    let ℓ := fun x => coordinateTwoSquare (F x)
    0 < β → Tendsto u atTop (𝓝 uLim) →
    (∀ n, P n ⊆ K) → PLim ⊆ K →
    (∀ n, Integrable (f n) ν) → Integrable ℓ ν →
    Tendsto (fun n => ∫ x, ‖f n x - ℓ x‖ ∂ν) atTop (𝓝 0) →
    Tendsto (fun n => ∫ x in P n, f n x) atTop (𝓝 β) →
    (∫ x in PLim, ℓ x) = β ∧
    ¬ (∀ᵐ x ∂((volume : Measure E4).restrict PLim), ∀ i j, F x i j = 0)

def ExpectedActualSampledBallLowerMassKeepsItsNonflatNativeLimit : Prop :=
  ∀ (K : Set E4) (u : ℕ → E4) (uLim : E4) (r β : ℝ)
    (f : ℕ → E4 → ℝ) (F : E4 → Fin 4 → Fin 4 → V),
    let ν : Measure E4 := volume.restrict K
    let P := fun n => Metric.closedBall (u n) r
    let PLim := Metric.closedBall uLim r
    let ℓ := fun x => coordinateTwoSquare (F x)
    0 < β → Tendsto u atTop (𝓝 uLim) →
    (∀ n, P n ⊆ K) → PLim ⊆ K →
    (∀ n, Integrable (f n) ν) → Integrable ℓ ν →
    Tendsto (fun n => ∫ x, ‖f n x - ℓ x‖ ∂ν) atTop (𝓝 0) →
    (∀ᶠ n in atTop, β ≤ ∫ x in P n, f n x) →
    β ≤ (∫ x in PLim, ℓ x) ∧
    ¬ (∀ᵐ x ∂((volume : Measure E4).restrict PLim), ∀ i j, F x i j = 0)

set_option Elab.async false
set_option maxRecDepth 4096

open OriginalMovingPlateauRetainsItsActualStrongCurvatureMass
  (the_actual_moving_closed_ball_eventually_agrees_off_its_boundary)
open private moving_set_integral_tendsto from
  KnotHolonomy.ProofExecution20261113.OriginalMovingPlateauRetainsItsActualStrongCurvatureMass

theorem the_actual_moving_protected_sets_transport_their_l1_energy_limit :
    ExpectedActualMovingProtectedSetsTransportTheirL1EnergyLimit := by
  intro K P PLim f ℓ ν hP hPLim hLimSub hAgree hf hℓ hAbs
  have hMoving := moving_set_integral_tendsto P PLim (fun n => (hP n).1) hPLim ℓ hℓ hAgree
  have hMovingError : Tendsto
      (fun n => ‖(∫ x in P n, f n x ∂ν) - (∫ x in P n, ℓ x ∂ν)‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hAbs
      (fun n => norm_nonneg _) fun n => ?_
    rw [← integral_sub (hf n).restrict hℓ.restrict]
    calc
      _ ≤ ∫ x in P n, ‖f n x - ℓ x‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ x, ‖f n x - ℓ x‖ ∂ν :=
        integral_mono_measure Measure.restrict_le_self
          (Eventually.of_forall fun _ => norm_nonneg _) ((hf n).sub hℓ).norm
  have hSigned : Tendsto (fun n => (∫ x in P n, f n x ∂ν) - (∫ x in P n, ℓ x ∂ν))
      atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa only [sub_zero] using hMovingError)
  have hCombined := hSigned.add hMoving
  rw [zero_add, Measure.restrict_restrict_of_subset hLimSub] at hCombined
  refine hCombined.congr' (Eventually.of_forall fun n => ?_)
  rw [sub_add_cancel, Measure.restrict_restrict_of_subset (hP n).2]

private theorem sampled_ball_integral_tendsto
    (K : Set E4) (u : ℕ → E4) (uLim : E4) (r : ℝ)
    (f : ℕ → E4 → ℝ) (ℓ : E4 → ℝ)
    (hu : Tendsto u atTop (𝓝 uLim))
    (hP : ∀ n, Metric.closedBall (u n) r ⊆ K) (hPLim : Metric.closedBall uLim r ⊆ K)
    (hf : ∀ n, Integrable (f n) (volume.restrict K))
    (hℓ : Integrable ℓ (volume.restrict K))
    (hAbs : Tendsto (fun n => ∫ x, ‖f n x - ℓ x‖ ∂(volume.restrict K)) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in Metric.closedBall (u n) r, f n x)
      atTop (𝓝 (∫ x in Metric.closedBall uLim r, ℓ x)) :=
  the_actual_moving_protected_sets_transport_their_l1_energy_limit
    K (fun n => Metric.closedBall (u n) r) (Metric.closedBall uLim r) f ℓ
    (fun n => ⟨Metric.isClosed_closedBall.measurableSet, hP n⟩)
    Metric.isClosed_closedBall.measurableSet hPLim
    (the_actual_moving_closed_ball_eventually_agrees_off_its_boundary u uLim r K hu)
    hf hℓ hAbs

private theorem sampled_mass_pos_implies_nonflat
    (S : Set E4) (F : E4 → Fin 4 → Fin 4 → V)
    (hMass : 0 < ∫ x in S, coordinateTwoSquare (F x)) :
    ¬ (∀ᵐ x ∂((volume : Measure E4).restrict S), ∀ i j, F x i j = 0) := by
  intro hZero
  have hZeroMass : (∫ x in S, coordinateTwoSquare (F x)) = 0 := by
    calc
      _ = ∫ _ : E4 in S, (0 : ℝ) := by
        apply integral_congr_ae
        filter_upwards [hZero] with x hx
        simp only [coordinateTwoSquare, hx, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
          Finset.sum_const_zero, mul_zero]
      _ = 0 := integral_zero E4 ℝ
  exact hMass.ne' hZeroMass

theorem the_same_actual_sampled_ball_mass_keeps_its_positive_native_limit :
    ExpectedActualSampledBallMassKeepsItsPositiveNativeLimit := by
  intro K u uLim r β f F ν P PLim ℓ hβ hu hP hPLim hf hℓ hAbs hMass
  have hLimit := sampled_ball_integral_tendsto K u uLim r f ℓ hu hP hPLim hf hℓ hAbs
  have hEq : (∫ x in PLim, ℓ x) = β := tendsto_nhds_unique hLimit hMass
  exact ⟨hEq, sampled_mass_pos_implies_nonflat PLim F (hEq.symm ▸ hβ)⟩

theorem the_same_actual_sampled_ball_lower_mass_keeps_its_nonflat_native_limit :
    ExpectedActualSampledBallLowerMassKeepsItsNonflatNativeLimit := by
  intro K u uLim r β f F ν P PLim ℓ hβ hu hP hPLim hf hℓ hAbs hMass
  have hLimit := sampled_ball_integral_tendsto K u uLim r f ℓ hu hP hPLim hf hℓ hAbs
  have hLower : β ≤ (∫ x in PLim, ℓ x) := ge_of_tendsto hLimit hMass
  exact ⟨hLower, sampled_mass_pos_implies_nonflat PLim F (hβ.trans_le hLower)⟩

end KnotHolonomy.ProofExecution20261113.OriginalSampledCoreMassKeepsItsActualPositiveLimit
