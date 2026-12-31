import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology BigOperators ENNReal InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 1000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationOutputMeasurability

/-- An output in the range of the prescribed finite isometric frame is
measurable once the same frame columns and their scalar pairings with that
output are measurable. No coordinates on the source tangent bundle are used. -/
theorem aestronglyMeasurable_of_same_frame_columns_and_pairings
    {P F E ι : Type*} [MeasurableSpace P] [Fintype ι]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure P) (b : OrthonormalBasis ι ℝ F)
    (frame : P → F →ₗᵢ[ℝ] E) (row : P → E)
    (hColumns : ∀ i, AEStronglyMeasurable (fun q => frame q (b i)) μ)
    (hPairings : ∀ i, AEStronglyMeasurable
      (fun q => inner ℝ (frame q (b i)) (row q)) μ)
    (hRange : ∀ᵐ q ∂μ, row q ∈ Set.range (frame q)) :
    AEStronglyMeasurable row μ := by
  have hReconstruct (q : P) (hq : row q ∈ Set.range (frame q)) :
      row q = ∑ i, inner ℝ (frame q (b i)) (row q) • frame q (b i) := by
    obtain ⟨v, hv⟩ := hq
    rw [← hv]
    calc
      frame q v = frame q (∑ i, inner ℝ (b i) v • b i) :=
        congrArg (frame q) (b.sum_repr' v).symm
      _ = ∑ i, inner ℝ (frame q (b i)) (frame q v) • frame q (b i) := by
        simp only [map_sum, map_smul, LinearIsometry.inner_map_map]
  have hSum : AEStronglyMeasurable
      (fun q => ∑ i, inner ℝ (frame q (b i)) (row q) • frame q (b i)) μ :=
    Finset.univ.aestronglyMeasurable_fun_sum
      (fun i _ => (hPairings i).smul (hColumns i))
  exact hSum.congr (hRange.mono (fun q hq => (hReconstruct q hq).symm))

/-- The original norm estimate and the measured target frame together supply
the full vector-valued MemLp assertion, including its measurability component. -/
theorem memLp_of_same_frame_columns_pairings_and_norm
    {P F E ι : Type*} [MeasurableSpace P] [Fintype ι]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure P) (b : OrthonormalBasis ι ℝ F)
    (frame : P → F →ₗᵢ[ℝ] E) (row : P → E)
    (hColumns : ∀ i, AEStronglyMeasurable (fun q => frame q (b i)) μ)
    (hPairings : ∀ i, AEStronglyMeasurable
      (fun q => inner ℝ (frame q (b i)) (row q)) μ)
    (hRange : ∀ᵐ q ∂μ, row q ∈ Set.range (frame q))
    (p : ℝ≥0∞) (hNorm : MemLp (fun q => ‖row q‖) p μ) :
    MemLp row p μ := by
  exact (memLp_norm_iff
    (aestronglyMeasurable_of_same_frame_columns_and_pairings
      μ b frame row hColumns hPairings hRange)).mp hNorm

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationOutputMeasurability
