import RellichOriginalSlotCompact

/-! Quantitative E29 approximation on the same original ordered weak slots.
The low-frequency maps are the original compact Fourier kernel operators;
the remaining operator norm is bounded by (1+R²)^(-1/2). -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open Set Function MeasureTheory
open scoped Topology ENNReal BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeWeakJetFaithfulness NativeCompactMultipliers
open KnotHolonomy.ContractRevision20261020.NativeRellich
namespace P038.RellichOriginalWeightedSlot

def finiteJetApproximation (d r m : ℕ) (K : Set (NativeE d)) (hK : IsCompact K) (N : ℕ) :
    SchwartzGraphCompletion d r (m+1) →L[ℝ]
      ((JetIndex d m × Fin r) → Lp ℂ 2 (nativeCompactSubsetVolume K)) :=
  ContinuousLinearMap.pi fun p =>
    (nativeLocalizedBesselApproximation K hK N).comp (weightedSlotCLM p.1 p.2)

theorem finiteJetApproximation_isCompact (d r m : ℕ) (K : Set (NativeE d)) (hK : IsCompact K) (N : ℕ) :
    IsCompactOperator (finiteJetApproximation d r m K hK N) :=
  RellichCompactTransport.compact_pi _ _ (fun p =>
    (nativeLocalizedBesselApproximation_isCompact K hK N).comp_clm (weightedSlotCLM p.1 p.2))

/-- Uniform tail estimate in the actual original H^(m+1) norm. -/
theorem finiteJetApproximation_error (d r m : ℕ) (K : Set (NativeE d)) (hK : IsCompact K) (N : ℕ) :
    ‖finiteJetApproximation d r m K hK N - restrictedFiniteJet d r m K hK‖ ≤
      (1 + nativeRellichRadius N ^ 2) ^ (-1/2 : ℝ) * slotFactorConstant d m := by
  have hTail : 0 ≤ nativeRellichTailBound N := by
    unfold nativeRellichTailBound
    positivity
  have hC : 0 ≤ slotFactorConstant d m := Real.sqrt_nonneg _
  change _ ≤ nativeRellichTailBound N * slotFactorConstant d m
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hTail hC)
  intro u
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg hTail hC) (norm_nonneg _))).2
  intro p
  change ‖nativeLocalizedBesselApproximation K hK N (weightedSlotCLM p.1 p.2 u) -
    restrictedSlot K hK p.1 p.2 u‖ ≤ _
  rw [← localizedSynthesis_original_slot K hK p.1 p.2 u]
  have h := (nativeLocalizedBesselApproximation K hK N - nativeLocalizedBesselSynthesis K hK).le_opNorm
    (weightedSlotCLM p.1 p.2 u)
  calc
    _ ≤ ‖nativeLocalizedBesselApproximation K hK N - nativeLocalizedBesselSynthesis K hK‖ *
      ‖weightedSlotCLM p.1 p.2 u‖ := h
    _ ≤ nativeRellichTailBound N * (slotFactorConstant d m * ‖u‖) :=
      mul_le_mul (nativeLocalizedBesselApproximation_error K hK N)
        (weightedSlot_bound p.1 p.2 u) (norm_nonneg _) hTail
    _ = _ := (mul_assoc _ _ _).symm

#print axioms finiteJetApproximation_isCompact
#print axioms finiteJetApproximation_error
end P038.RellichOriginalWeightedSlot
