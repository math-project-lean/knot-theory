import KnotHolonomy.ContractRevision20261117.SourceForward0306.Analytic.E06FubiniReadback
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
open scoped Topology ENNReal BigOperators ContDiff
open MeasureTheory Filter
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306
namespace NativeEuclideanL2
open NativeMollifiers NativeMollifierApproximation NativeCompactTestStages

theorem translated_pair_readout (d r : ℕ) (y : NativeE d) (u : ChartL2 d r)
    (φ : compactTests d r) :
    weakTestPair d r (translate d r (-y) u) φ =
      ∫ x : NativeE d, inner ℝ (u (x-y)) (φ.val x) := by
  apply integral_congr_ae
  filter_upwards [translate_readout d r (-y) u] with x hx
  change inner ℝ ((translate d r (-y) u) x) (φ.val x) = _
  rw [hx]
  rfl

theorem smoothPairing_stage (d r : ℕ) (K : Set (NativeE d)) (hK : IsCompact K)
    (ε : ℝ) (hε : 0 < ε) (u : ChartL2 d r) (φ : testStage d r K) :
    (∫ x : NativeE d, inner ℝ (smoothTest d r ε hε u x) (φ.val x)) =
      weakTestPair d r (l2Mollify d r ε hε u) (stageInclusion hK φ) := by
  have hleft : ∀ x : NativeE d,
      inner ℝ (smoothTest d r ε hε u x) (φ.val x) =
        ∫ y : NativeE d, inner ℝ (mollifier d ε hε y • interactionCutoff d r K ε u (x-y)) (φ.val x) := by
    intro x
    by_cases hx : x ∈ K
    · rw [← interactionCutoff_smoothTest d r K ε hε u x hx]
      have hi := (mollifier_compact d ε hε).convolutionExists_left (μ := volume)
        (ContinuousLinearMap.lsmul ℝ ℝ) (mollifier_smooth d ε hε).continuous
        (interactionCutoff_integrable d r K hK ε u).locallyIntegrable x
      have hi' : Integrable (fun y : NativeE d => mollifier d ε hε y • interactionCutoff d r K ε u (x-y)) volume := hi
      change inner ℝ (∫ y : NativeE d, mollifier d ε hε y • interactionCutoff d r K ε u (x-y)) (φ.val x) = _
      rw [real_inner_comm,← integral_inner (𝕜 := ℝ) hi' (φ.val x)]
      apply integral_congr_ae
      filter_upwards [] with y
      exact real_inner_comm _ _
    · rw [φ.property.2 x hx]
      simp only [inner_zero_right,integral_zero]
  calc
    _ = ∫ x : NativeE d, ∫ y : NativeE d,
        inner ℝ (mollifier d ε hε y • interactionCutoff d r K ε u (x-y)) (φ.val x) :=
      integral_congr_ae (Filter.Eventually.of_forall hleft)
    _ = ∫ y : NativeE d, ∫ x : NativeE d,
        inner ℝ (mollifier d ε hε y • interactionCutoff d r K ε u (x-y)) (φ.val x) :=
      pairedCutoff_fubini d r K hK ε hε u φ
    _ = ∫ y : NativeE d, mollifier d ε hε y *
        weakTestPair d r (translate d r (-y) u) (stageInclusion hK φ) := by
      apply integral_congr_ae
      filter_upwards [] with y
      rw [translated_pair_readout,← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with x
      by_cases hx : x ∈ K
      · rw [interactionCutoff_integrand d r K ε hε u x y hx]
        change inner ℝ (mollifier d ε hε y • u (x-y)) (φ.val x) =
          mollifier d ε hε y * inner ℝ (u (x-y)) (φ.val x)
        calc
          _ = inner ℝ (φ.val x) (mollifier d ε hε y • u (x-y)) := real_inner_comm _ _
          _ = mollifier d ε hε y * inner ℝ (φ.val x) (u (x-y)) := inner_smul_right _ _ _
          _ = _ := congrArg (fun z : ℝ => mollifier d ε hε y * z) (real_inner_comm _ _)
      · change inner ℝ _ (φ.val x) = mollifier d ε hε y * inner ℝ _ (φ.val x)
        rw [φ.property.2 x hx]
        simp only [inner_zero_right,mul_zero]
    _ = _ := (weakTestPair_l2Mollify d r ε hε u (stageInclusion hK φ)).symm

theorem smoothPairing_compact (d r : ℕ) (ε : ℝ) (hε : 0 < ε)
    (u : ChartL2 d r) (φ : compactTests d r) :
    (∫ x : NativeE d, inner ℝ (smoothTest d r ε hε u x) (φ.val x)) =
      weakTestPair d r (l2Mollify d r ε hε u) φ := by
  obtain ⟨K,hK,hφ⟩ := φ.property.2
  exact smoothPairing_stage d r K hK ε hε u ⟨φ.val,φ.property.1,hφ⟩

#print axioms smoothPairing_stage
#print axioms smoothPairing_compact
end NativeEuclideanL2
end KnotHolonomy.ContractRevision20261117.SourceForward0306
