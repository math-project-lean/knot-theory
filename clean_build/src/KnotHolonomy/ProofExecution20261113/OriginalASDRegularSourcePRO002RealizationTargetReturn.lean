import KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationOutputMeasurability
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner

noncomputable section
open Set Filter Function MeasureTheory
open scoped Topology BigOperators ENNReal InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationTargetReturn

/-- Return an L2 row in the prescribed frame range through that same frame.
The coefficient vector has exactly the original row's L2 norm. -/
theorem same_frame_has_an_exact_L2_preimage
    {P F E ι : Type*} [MeasurableSpace P] [Fintype ι]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure P) (b : OrthonormalBasis ι ℝ F)
    (frame : P → F →ₗᵢ[ℝ] E) (row : P → E)
    (hColumns : ∀ i, AEStronglyMeasurable (fun q => frame q (b i)) μ)
    (hRow : MemLp row 2 μ)
    (hRange : ∀ᵐ q ∂μ, row q ∈ Set.range (frame q)) :
    ∃ f : Lp F 2 μ,
      (fun q => frame q (f q)) =ᵐ[μ] row ∧
      ‖f‖ = ‖hRow.toLp row‖ := by
  let inverseRow : P → F :=
    fun q => ∑ i, inner ℝ (frame q (b i)) (row q) • b i
  have hInverseMeas : AEStronglyMeasurable inverseRow μ :=
    Finset.univ.aestronglyMeasurable_fun_sum (fun i _ =>
      ((hColumns i).inner hRow.aestronglyMeasurable).smul aestronglyMeasurable_const)
  have hInverse (q : P) (v : F) :
      (∑ i, inner ℝ (frame q (b i)) (frame q v) • b i) = v := by
    simpa only [LinearIsometry.inner_map_map] using b.sum_repr' v
  have hNorm : (fun q => ‖inverseRow q‖) =ᵐ[μ] fun q => ‖row q‖ := by
    filter_upwards [hRange] with q hq
    obtain ⟨v, hv⟩ := hq
    dsimp only [inverseRow]
    rw [← hv, hInverse, (frame q).norm_map]
  have hInverseMem : MemLp inverseRow 2 μ :=
    hRow.congr_norm hInverseMeas hNorm.symm
  let f := hInverseMem.toLp inverseRow
  refine ⟨f, ?_, ?_⟩
  · have hRep : (fun q => f q) =ᵐ[μ] inverseRow := hInverseMem.coeFn_toLp
    filter_upwards [hRep, hRange] with q hq hRangeq
    obtain ⟨v, hv⟩ := hRangeq
    rw [hq]
    dsimp only [inverseRow]
    rw [← hv, hInverse]
  · change ‖hInverseMem.toLp inverseRow‖ = ‖hRow.toLp row‖
    rw [Lp.norm_toLp, Lp.norm_toLp,
      eLpNorm_congr_norm_ae hInverseMeas hRow.aestronglyMeasurable hNorm]

/-- A fixed target equivalence with the prescribed frame readout returns the
row into its very same closed target carrier. -/
theorem same_target_equivalence_returns_exact_L2_row
    {P F E ι Y : Type*} [MeasurableSpace P] [Fintype ι]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (μ : Measure P) (b : OrthonormalBasis ι ℝ F)
    (frame : P → F →ₗᵢ[ℝ] E) (row : P → E)
    (IY : Lp F 2 μ ≃L[ℝ] Y) (read : Y → P → E)
    (hRead : ∀ f : Lp F 2 μ, read (IY f) =ᵐ[μ] fun q => frame q (f q))
    (hColumns : ∀ i, AEStronglyMeasurable (fun q => frame q (b i)) μ)
    (hRow : MemLp row 2 μ)
    (hRange : ∀ᵐ q ∂μ, row q ∈ Set.range (frame q)) :
    ∃ y : Y, read y =ᵐ[μ] row ∧
      ‖y‖ ≤ ‖IY.toContinuousLinearMap‖ * ‖hRow.toLp row‖ := by
  obtain ⟨f, hf, hnorm⟩ := same_frame_has_an_exact_L2_preimage
    μ b frame row hColumns hRow hRange
  refine ⟨IY f, (hRead f).trans hf, ?_⟩
  calc
    ‖IY f‖ = ‖IY.toContinuousLinearMap f‖ := rfl
    _ ≤ ‖IY.toContinuousLinearMap‖ * ‖f‖ := IY.toContinuousLinearMap.le_opNorm f
    _ = _ := by rw [hnorm]

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002RealizationTargetReturn
