import SignedFourier
import ReconstructedNegativeFourier

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped Topology
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeFiniteFourier NativeCompactMultipliers NativeWeakJetFaithfulness
open KnotHolonomy.ContractRevision20261125.P004.P033OriginalP004HighFrequencyCutoff
open P038.SignedFourier P038.ReconstructedNegativeFourier
namespace P038.OriginalLowFrequencyProfile

/-- The old P004 cutoff is retained literally, with its exact outer radius 2R. -/
theorem signed_gain (d r : ℕ) (R : ℝ) (hR : 0 < R) (s : ℤ) (u : Chart d r s) :
    ∃ v : Chart d r (s+1),
      ‖v‖ ≤ (inverseBound (s+1) * Real.sqrt (1+(2*R)^2) * forwardBound s) * ‖u‖ ∧
      field d r (s+1) v =ᵐ[volume]
        (fun ξ => (1-originalP004HighFrequencyCutoff d R ξ) • field d r s u ξ) := by
  obtain ⟨hsm,hev,hrange,hinner,houter,hsupport,hcompact⟩ :=
    originalP004HighFrequencyCutoff_profile d R hR
  have hmag (ξ : NativeE d) : |1-originalP004HighFrequencyCutoff d R ξ| ≤ (1:ℝ) := by
    rw [abs_of_nonneg (sub_nonneg.mpr (hrange ξ).2)]
    exact sub_le_self _ (hrange ξ).1
  simpa only [one_mul] using original_lowFrequency_signed_gain d r
    (originalP004HighFrequencyCutoff d R) (2*R) 1 (by positivity) zero_le_one
    hsm.continuous.measurable hev (fun ξ hξ => houter ξ hξ.le) hmag s u

/-- On negative input the old 0→1 call receives the actual E11 reconstructed
weighted representative. The input functional is never assumed to be L2. -/
theorem reconstructed_negative_gain
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (d r m : ℕ) (R : ℝ) (hR : 0 < R)
    (reconstruct : SchwartzGraphCompletion d r (m+1) →L[ℝ] H) (T : StrongDual ℝ H) :
    ∃ v : Chart d r (Int.negSucc m + 1),
      ‖v‖ ≤ (inverseBound (Int.negSucc m+1) * Real.sqrt (1+(2*R)^2) *
        forwardBound (Int.negSucc m)) * ‖fromReconstruction reconstruct T‖ ∧
      field d r (Int.negSucc m+1) v =ᵐ[volume]
        (fun ξ => (1-originalP004HighFrequencyCutoff d R ξ) •
          field d r (Int.negSucc m) (fromReconstruction reconstruct T) ξ) :=
  signed_gain d r R hR (Int.negSucc m) (fromReconstruction reconstruct T)

/-- The actual negative-one endpoint returns the literal unweighted E08 Fourier
transform of order-zero data, for the very same reconstructed distribution. -/
theorem reconstructed_negativeOne_zero
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (d r : ℕ) (R : ℝ) (hR : 0 < R)
    (reconstruct : SchwartzGraphCompletion d r 1 →L[ℝ] H) (T : StrongDual ℝ H) :
    ∃ v : SchwartzGraphCompletion d r 0,
      ‖v‖ ≤ (inverseBound 0 * Real.sqrt (1+(2*R)^2) * forwardBound (-1)) *
        ‖fromReconstruction reconstruct T‖ ∧
      (fun ξ => realCoefficientFourier d r (completedWeakSlot d r 0 (zeroJetIndex d 0) v) ξ) =ᵐ[volume]
        (fun ξ => (1-originalP004HighFrequencyCutoff d R ξ) •
          field d r (Int.negSucc 0) (fromReconstruction reconstruct T) ξ) := by
  obtain ⟨v,hv,he⟩ := reconstructed_negative_gain d r 0 R hR reconstruct T
  refine ⟨v,hv,?_⟩
  exact (nonnegative_field_original d r 0 v).symm.trans he

end P038.OriginalLowFrequencyProfile
