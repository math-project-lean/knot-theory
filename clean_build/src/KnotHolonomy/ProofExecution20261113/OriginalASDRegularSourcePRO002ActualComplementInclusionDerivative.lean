import KnotHolonomy.FullContracts20261013.ASDGeometry

noncomputable section
open Set Function TopologicalSpace
open scoped Manifold ContDiff Topology
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative

/-- For the actual induced open-subtype charts, the derivative of inclusion
is numerically the model identity. No auxiliary frame is selected. -/
theorem actual_open_subtype_inclusion_derivative
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] (U : Opens M) (q : U) :
    mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (Subtype.val : U → M) q = ContinuousLinearMap.id ℝ E := by
  have hd := (contMDiff_subtype_val (I := 𝓘(ℝ,E)) (n := ∞) (U := U)).mdifferentiableAt
    (x := q) (by simp)
  rw [hd.mfderiv_abuse]
  have he : writtenInExtChartAt 𝓘(ℝ,E) 𝓘(ℝ,E) q (Subtype.val : U → M) =ᶠ[
      𝓝 (extChartAt 𝓘(ℝ,E) q q)] (id : E → E) := by
    filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℝ,E)) q] with x hx
    exact (extChartAt 𝓘(ℝ,E) q).right_inv hx
  simpa only [ModelWithCorners.range_eq_univ, fderivWithin_univ, fderiv_id] using (he.fderiv_eq (𝕜 := ℝ))

variable {K : KnotHolonomy.Unknotting.KnotType.Representative}
  {d : KnotHolonomy.Dots.SharedGeometry.ImmersedDisk K}

theorem original_complement_inclusion_derivative_is_identity (G : Completion.Geometry d)
    (q : ASDGeometry.Complement G) :
    letI := G.ambientCharts
    mfderiv (𝓡 4) (𝓡 4) (Subtype.val : ASDGeometry.Complement G → Completion.Ambient d) q =
      ContinuousLinearMap.id ℝ (Model 4) := by
  letI := G.ambientCharts
  exact actual_open_subtype_inclusion_derivative G.complementOpen q

theorem original_complement_inclusion_inverse_is_identity (G : Completion.Geometry d)
    (q : ASDGeometry.Complement G) (v : Model 4) :
    ASDGeometry.inclusionDerivativeInverse G q v = v := by
  simp only [ASDGeometry.inclusionDerivativeInverse,
    original_complement_inclusion_derivative_is_identity]
  exact congrArg (fun L : Model 4 →L[ℝ] Model 4 => L v)
    (ContinuousLinearMap.inverse_id (R := ℝ) (M := Model 4))

end KnotHolonomy.ProofExecution20261113.OriginalASDRegularSourcePRO002ActualComplementInclusionDerivative
