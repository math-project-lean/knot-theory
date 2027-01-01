import OriginalLowFrequencyProfile
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
open MeasureTheory
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeFiniteFourier NativeCompactMultipliers NativeWeakJetFaithfulness
open KnotHolonomy.ContractRevision20261125.P004.P033OriginalP004HighFrequencyCutoff
open P038.SignedFourier P038.ReconstructedNegativeFourier
namespace P038.OriginalLowFrequencyPhysical
variable {H₁ H₀ : Type*} [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
  [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]

/-- The old negative-one gain followed by an actual bounded order-zero
reconstruction. No localized-image or support-preservation claim is used. -/
theorem negativeOne_output (d r : ℕ) (R : ℝ) (hR : 0 < R)
    (R₁ : SchwartzGraphCompletion d r 1 →L[ℝ] H₁)
    (R₀ : SchwartzGraphCompletion d r 0 →L[ℝ] H₀) (T : StrongDual ℝ H₁) :
    ∃ v : SchwartzGraphCompletion d r 0,
      ‖R₀ v‖ ≤ (‖R₀‖ * (inverseBound 0 * Real.sqrt (1+(2*R)^2) * forwardBound (-1)) * ‖R₁‖) * ‖T‖ ∧
      (fun ξ => realCoefficientFourier d r (completedWeakSlot d r 0 (zeroJetIndex d 0) v) ξ) =ᵐ[volume]
        (fun ξ => (1-originalP004HighFrequencyCutoff d R ξ) •
          field d r (Int.negSucc 0) (fromReconstruction R₁ T) ξ) := by
  obtain ⟨v,hv,he⟩ := P038.OriginalLowFrequencyProfile.reconstructed_negativeOne_zero d r R hR R₁ T
  refine ⟨v,?_,he⟩
  let C := inverseBound 0 * Real.sqrt (1+(2*R)^2) * forwardBound (-1)
  have hC : 0 ≤ C := mul_nonneg
    (mul_nonneg (inverseBound_nonneg 0) (Real.sqrt_nonneg _)) (forwardBound_nonneg (-1))
  have hT : ‖fromReconstruction R₁ T‖ ≤ ‖R₁‖ * ‖T‖ :=
    (ContinuousLinearMap.opNorm_comp_le T R₁).trans_eq (mul_comm _ _)
  calc
    ‖R₀ v‖ ≤ ‖R₀‖ * ‖v‖ := R₀.le_opNorm v
    _ ≤ ‖R₀‖ * (C * ‖fromReconstruction R₁ T‖) :=
      mul_le_mul_of_nonneg_left hv (norm_nonneg _)
    _ ≤ ‖R₀‖ * (C * (‖R₁‖ * ‖T‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT hC) (norm_nonneg _)
    _ = _ := by dsimp [C]; ring
end P038.OriginalLowFrequencyPhysical
